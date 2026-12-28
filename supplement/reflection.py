"""A separate finite-interval and two-nonlinear-marginal diagnostic.

No use of compute.py, the one-sided tail extension or the projected Jacobian.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from pathlib import Path
import csv
import math
import numpy as np
from scipy.linalg import solve
from scipy.special import roots_legendre

here = Path(__file__).resolve().parent


def write(name, rows):
    with (here / name).open("w", encoding="utf8", newline="") as f:
        table = csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


def rule(length, panels, order):
    x, w = roots_legendre(order)
    edges = np.linspace(0, length, panels+1)
    width = length/panels
    return np.concatenate([a+width*(x+1)/2 for a in edges[:-1]]), np.tile(w, panels)*width/2


def finite(length, order):
    x, w = rule(length, length, order)
    G = np.exp(-(x[:, None]-x)**2)/np.sqrt(np.pi)
    a = np.ones_like(w)
    for step in range(150):
        conv = G @ (w*a)
        res = np.max(np.abs(a*conv-1))
        if res < 8.e-15:
            break
        a = np.sqrt(a/conv)
    else:
        raise ArithmeticError(("finite scaling", length, res))
    a0 = np.sqrt(np.pi)/(np.exp(-x**2) @ (w*a))
    return dict(length=length, order=order, at_zero_sq=a0*a0,
                C=w@np.log(a)/2, C1=(w*np.minimum(x, length-x))@np.log(a)/2,
                residual=res, steps=step)


def coupled(gap, w, h):
    # The two log scalings are unknowns. Fix the last column scaling at
    # zero and keep all rows. No entries are removed by a band cutoff.
    ref = np.outer(w,w)*np.exp(-gap/h**2)/(h*np.sqrt(np.pi))
    a, b = np.zeros_like(w), np.zeros_like(w)
    n = len(w)
    for step in range(25):
        M = ref*np.exp(a[:, None]+b)
        row, col = M.sum(1), M.sum(0)
        residual = max(np.max(abs(row/w-1)), np.max(abs(col/w-1)))
        if residual < 3.e-12:
            return w@(a+b), residual
        jac = np.block([[np.diag(row), M[:, :-1]], [M[:, :-1].T, np.diag(col[:-1])]])
        z = solve(jac, np.r_[w-row,(w-col)[:-1]], assume_a="pos")
        a += z[:n]
        b[:-1] += z[n:]
    raise ArithmeticError(("coupled Newton", h, n, residual))


def pair(h, order, C, C1):
    s, w = rule(1., round(1/h), order)
    x, y = s+s**2/2, 2*s-s**2/2
    d = s[:, None]-s
    # Exact evaluation of 2 * integral_t^s X'(u)(Y(u)-Y(t)) du.
    D = d**2*((1+s)*(2-s)+(1-s)*d-d**2/4)
    assert np.min(D-d**2) >= -1.e-14
    # Check separability against the original cost, before scaling.
    removed = (x[:, None]-y)**2-D
    assert np.max(abs(removed-removed[:, 0:1]-removed[0:1, :]+removed[0,0])) < 1.e-13
    vals, res = zip(*(coupled(g,w,h) for g in
                      ((x[:, None]-x)**2, D, (y[:, None]-y)**2)))
    xx, xy, yy = vals
    assert abs(xx-yy) < 1.e-11
    L = ((xx+yy)/2-xy)/h
    lead = 2*C*(1-1/np.sqrt(2))**2
    return dict(h=h, order=order, n=len(s), scaled=L, leading=lead,
                second=(lead-L)/h, B=5*C1/4-5/384,
                self_difference=abs(xx-yy), residual=max(res))


if __name__ == "__main__":
    rows = [finite(length, k) for length in [4,8,16,32] for k in [8,12]]
    last = rows[-1]
    assert abs(last["at_zero_sq"]-math.e) < 1.e-11
    assert abs(last["C"]-rows[-2]["C"]) < 1.e-10
    assert abs(last["C1"]-rows[-2]["C1"]) < 1.e-10
    write("finite.csv", rows)
    print(last, flush=True)
    pairs = [pair(h, k, last["C"], last["C1"])
             for h in [.1,.05,.025,.0125] for k in [6,10]]
    write("reflection.csv", pairs)
    for r in pairs[1::2]:
        print(r)
