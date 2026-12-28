"""Independent Nyström and transport checks. Run from any directory with python -B."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from pathlib import Path
import csv
import math
from fractions import Fraction as F
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import erfc, logsumexp
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import cg, LinearOperator
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
ROOTPI = np.sqrt(np.pi)


def write(name, rows):
    with (HERE / name).open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def gauss(length, panels, order):
    x, w = leggauss(order)
    dx = length / panels
    return (np.arange(panels)[:, None] * dx + dx * (x + 1) / 2).ravel(), np.tile(w * dx / 2, panels)


def halfline(R, order):
    # Set m=1 beyond R and integrate this tail analytically.
    s, w = gauss(R, R, order)
    K = np.exp(-(s[:, None]-s)**2) * w / ROOTPI
    tail = .5 * erfc(R - s)
    m = np.ones_like(s)
    for _ in range(12):
        k = K @ m + tail
        err = max(abs(k*m-1))
        if err < 2.e-14:
            break
        m += np.linalg.solve(K + np.diag(m**-2), 1/m - k)
        assert min(m) > 0
    else:
        raise ArithmeticError("profile Newton did not converge")
    def extension(z):
        return 1 / (np.exp(-(np.asarray(z)[..., None]-s)**2) @ (w*m) / ROOTPI + .5*erfc(R-z))
    return dict(R=R, order=order, C=w @ np.log(m), C1=(s*w) @ np.log(m),
                at_zero=extension(0.), residual=err), extension


def problem(case, s):
    # X(s)=s. Return Y, Y', and a primitive of Y.  The primitive lets
    # us subtract the separable OT cost before exponentiating.
    if case in ("uniform", "curve", "holdout"):
        b, c = {"uniform": (4., 0.), "curve": (4., -1.5), "holdout": (1., .5)}[case]
        return b*s+c*s*s, b+2*c*s, b*s*s/2+c*s**3/3
    a = {"positive": .75, "negative": .25}[case]
    t, d = 2*s-1, 1-a
    k = d+a*t*t
    def prim(z):
        return (z/(d*(d+a*z*z)) + np.arctan(z*np.sqrt(a/d))/(d*np.sqrt(a*d)))/4
    y = prim(t)-prim(-1.)
    # ∫_0^s u Y'(u)du = Y(s)/2 + (1-1/k(s))/(8a)
    return y, k**-2, (s-.5)*y - (1-1/k)/(8*a)


def theory(case, C, C1):
    # Independent check of the coefficient via the time integral of
    # interior Fisher information, without using the closed integrand.
    if case in ("uniform", "curve", "holdout"):
        b, c = {"uniform": (4., 0.), "curve": (4., -1.5), "holdout": (1., .5)}[case]
        def jets(s):
            return b+2*c*s, 2*c
    else:
        a = {"positive": F(3, 4), "negative": F(1, 4)}[case]
        exact = a*a/3*(-F(2, 3) + 8*a/5 - 16*a*a/35)
        a = float(a)
        def jets(s):
            k = 1 - 4*a*s*(1-s)
            return k**-2, 8*a*(1-2*s)/k**3
    def fisher(t):
        def integrand(s):
            yp, ypp = jets(s)
            return (t*ypp/(1-t+t*yp)**2)**2
        return quad(integrand, 0, 1, epsabs=1.e-12, epsrel=1.e-12)[0]
    bulk = (quad(fisher, 0, 1, epsabs=1.e-12, epsrel=1.e-12)[0] - fisher(1)/2)/16
    factor = boundary = 0.
    for end, sign in [(0., 1), (1., -1)]:
        yp, ypp = jets(end)
        factor += (1-yp**-.5)**2
        boundary -= C1 * sign * (1-1/yp) * ypp/yp**2
    if case in ("positive", "negative"):
        assert abs(bulk-float(exact)) < 1.e-12 and factor == boundary == 0.
    if case == "curve":
        assert abs(bulk + 3/2048) < 1.e-13 and abs(boundary-9*C1/64) < 1.e-13
    return C*factor, bulk+boundary


def kernel(s, y, prim, h, mode, cutoff):
    # Every Y' used here is >=1. Work in the band |s-t|<=cutoff*h.
    lo, hi = np.searchsorted(s, s-cutoff*h), np.searchsorted(s, s+cutoff*h, side="right")
    ptr = np.r_[0, (hi-lo).cumsum()]
    i = np.repeat(np.arange(len(s)), hi-lo)
    j = np.arange(len(i)) + (lo-ptr[:-1])[i]
    if mode == "xy":
        gap = 2*(prim[i]-prim[j]-(s[i]-s[j])*y[j])
    else:
        z = s if mode == "xx" else y
        gap = (z[i]-z[j])**2
    assert gap.min() > -1.e-13
    mask = gap <= (h*cutoff)**2
    i, j, gap = i[mask], j[mask], gap[mask]
    ref = np.exp(-gap/h**2)/(h*ROOTPI)
    return csr_matrix((ref,(i,j)),shape=(len(s),len(s))), i, j, gap


def projected(s, w, y, prim, h, mode, cutoff):
    # Eliminate all row multipliers, then solve only for columns. The
    # Jacobian is a weighted covariance (one gauge coordinate deleted).
    K, i, j, gap = kernel(s, y, prim, h, mode, cutoff)
    b = np.zeros_like(w)
    for step in range(20):
        r = w*np.exp(b)
        left = 1/(K@r)
        P = K.multiply(r[None, :]).multiply(left[:, None]).tocsr()
        col = P.T@w
        err = max(abs(col/w-1).max(), abs(P.sum(axis=1).A.ravel()-1).max())
        if err < 3.e-12:
            dual = w@(np.log(left)+b)
            mass = w[i]*left[i]*K.data*r[j]
            primal = mass @ (gap/h**2+np.log(mass/(w[i]*w[j]))+np.log(h*ROOTPI))
            assert abs(primal-dual) < 1.e-10
            return dual, err, abs(primal-dual), step
        # Apply the Schur complement without forming its dense band.
        # Pin entry 0. Precondition by inverse mass plus the inverse
        # of a weighted path Laplacian, evaluated via cumulative sums.
        def matvec(z):
            t = np.r_[0.,z]
            return (col*t-P.T@(w*(P@t)))[1:]
        ds = np.diff(s)
        slope = np.diff(y)/ds
        metric = {"xx":1., "xy":slope, "yy":slope**2}[mode]
        resistance = 2*ds*metric/h**2
        def prec(z):
            flux = np.cumsum(z[::-1])[::-1]
            return z/w[1:] + flux[0]/w[0] + np.cumsum(resistance*flux)
        shape = (len(w)-1,)*2
        # The exact gradient has sum zero. Remove only roundoff in this
        # identity before pinning, or it accumulates at the first tiny
        # quadrature weight. Convergence above tests the unmodified sums.
        rhs = w-col
        rhs -= w*(rhs.sum()/w.sum())
        update, info = cg(LinearOperator(shape,matvec,dtype=float), rhs[1:],
                          M=LinearOperator(shape,prec,dtype=float), rtol=2.e-9,
                          atol=0., maxiter=500)
        if info != 0:
            raise ArithmeticError(f"inner CG: {info}, {mode}, {h}, {step}")
        b[1:] += update
    raise ArithmeticError(f"column solve failed: {mode}, {h}, {err}")


def unstripped(s, w, y, h):
    # Direct physical cost, no transport potentials or formula for D;
    # alternating log-domain scaling of a dense, uncut positive matrix.
    def val(x, z):
        logk = -((x[:, None]-z)/h)**2
        lw = np.log(w)
        b = np.zeros_like(w)
        for it in range(25000):
            a = -logsumexp(logk + (lw+b)[None, :], axis=1)
            b = -logsumexp(logk + (lw+a)[:, None], axis=0)
            if it % 25 == 0 and max(abs(a+logsumexp(logk+(lw+b)[None, :], axis=1))) < 5.e-13:
                return h*h*(w@(a+b))
        raise ArithmeticError("unstripped solve failed")
    return val(s,y)-.5*(val(s,s)+val(y,y))-w@((s-y)**2)


def transport(case, h, panels, order, C, C1, cutoff=7.5, raw=False):
    s, w = gauss(1, panels, order)
    y, dy, primitive = problem(case, s)
    assert dy.min() >= 1 and np.all(np.diff(y) > 0)
    vals = [projected(s, w, y, primitive, h, mode, cutoff) for mode in ("xx","xy","yy")]
    xx, xy, yy = [v[0] for v in vals]
    diff = xy - .5*(xx+yy)
    leading, B = theory(case, C, C1)
    if raw:
        direct = unstripped(s,w,y,h)
        raw_error = abs(direct - diff*h*h)
        assert raw_error < 5.e-11
    return dict(case=case, h=h, panels=panels, order=order, n=len(s), cutoff=cutoff,
                scaled=-diff/h, leading=leading, second=(diff+h*leading)/h**2, B=B,
                residual=max(v[1] for v in vals), gap=max(v[2] for v in vals),
                steps=max(v[3] for v in vals), raw_diff=raw_error if raw else "")


def main():
    stats = []
    for R, order in [(6,6),(10,8),(14,10),(18,12)]:
        row, m = halfline(R, order)
        stats.append(row)
    write("profile_checks.csv",stats)
    C, C1 = row["C"], row["C1"]
    print("profile",row,flush=True)
    assert abs(row["at_zero"]**2-math.e)<1.e-11
    assert abs(C-stats[-2]["C"])<1.e-10 and abs(C1-stats[-2]["C1"])<1.e-10
    z = np.linspace(0, 5, 1001)
    write("profile.csv",[dict(s=x, logm=v) for x,v in zip(z,np.log(m(z)))])
    checks = [transport(case,.25,10,6,C,C1,cutoff=9,raw=True) for case in ("curve","positive")]
    checks.extend(transport("curve",.025,80,10,C,C1,cutoff=k) for k in (6,7.5,9))
    write("crosschecks.csv",checks)
    assert np.ptp([r["second"] for r in checks[-3:]]) < 1.e-8
    rows = []
    for case, speed in [("uniform",4),("curve",4),("holdout",2),("positive",16),("negative",2)]:
        for h in (.1,.05,.025,.0125):
            # In the steep matched example grade panels by the actual maximum.
            panels = math.ceil(speed/(2*h))
            for k in (6,10):
                r = transport(case,h,panels,k,C,C1)
                rows.append(r)
            print(case,h,r["n"],"scaled",r["scaled"],"second",r["second"],"target",r["B"],flush=True)
    write("transport.csv",rows)
    grid = [transport("curve",h,n,6,C,C1) for h in (.1,.05,.025,.0125) for n in (32,64,128,256)]
    write("mesh.csv",grid)
    for r in rows:
        if r["case"]=="uniform" and r["order"]==10:
            assert abs(r["scaled"]-C/2) < 2.e-8
    fine = {r['case']:r for r in rows if r["h"]==.0125 and r["order"]==10}
    for name in ("positive","negative"):
        assert fine[name]["second"]*fine[name]["B"]>0
    print("largest marginal residual, primal-dual gap, raw-cost discrepancy:",
          max(r["residual"] for r in rows+checks+grid),max(r["gap"] for r in rows+checks+grid),
          max(r["raw_diff"] for r in checks[:2]))


if __name__ == "__main__":
    main()
