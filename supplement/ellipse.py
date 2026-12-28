"""Uniform disk to the ellipse with semiaxes 2 and 1/2. Run with python -B."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import math
import numpy as np
from scipy.integrate import quad
from scipy.sparse import csr_matrix
from scipy.spatial import cKDTree
from scipy.special import ellipe
from compute import gauss, halfline, write


def perimeter(lam):
    return 4*lam*ellipe(1-lam**(-4))


def prediction():
    def factor(t):
        c, s = math.cos(t), math.sin(t)
        return 1 + math.hypot(c/2, 2*s) - 2*math.sqrt(c*c/2+2*s*s)
    a = 4/math.pi*quad(factor, 0, math.pi/2, epsabs=1.e-13, epsrel=1.e-13)[0]
    assert abs(a - (2*math.pi+perimeter(2)-2*perimeter(math.sqrt(2)))/math.pi) < 1.e-14
    profile = halfline(18, 12)[0]
    return a, profile["C"], profile["C1"]


def quadrant(panels, order, density):
    # Positive radii. Angular spacing controls arc length even on small rings.
    r, wr = gauss(1, panels, order)
    count = np.maximum(4, np.ceil(density*r).astype(int))
    idx = np.repeat(np.arange(len(r)), count)
    t = math.pi/2*(np.arange(len(idx)) + .5 - (count.cumsum()-count)[idx])/count[idx]
    xy = np.column_stack((np.cos(t), np.sin(t))) * r[idx, None]
    w = (2*wr*r/count)[idx]  # weights already include all four quadrants
    assert abs(w.sum()-1) < 1.e-14
    assert abs(w @ (xy[:, 0]**2+.25*xy[:, 1]**2) - 5/16) < 1.e-14
    return xy, w


def folded(xy, h, stretch, cutoff):
    # In scaled coordinates z, K = exp(-|z-z'|^2)/h^2 relative to disk
    # PROBABILITY. The closest of the four images has unchanged signs.
    z = xy * np.array([stretch, 1/stretch])/h
    tree = cKDTree(z)
    counts = tree.query_ball_point(z, cutoff, return_length=True)
    ptr = np.r_[0, counts.cumsum()].astype(np.int32)
    j = np.empty(ptr[-1], dtype=np.int32)
    data = np.empty(ptr[-1])
    for lo in range(0, len(z), 256):
        hi = min(lo+256, len(z))
        section = slice(ptr[lo], ptr[hi])
        lists = tree.query_ball_point(z[lo:hi], cutoff, return_sorted=True)
        j[section] = np.concatenate(lists)
        # Sum the four Gaussians by factoring the two coordinate sums.
        i = np.repeat(np.arange(lo, hi), counts[lo:hi])
        a, b = z[i, 0], z[j[section], 0]
        values = np.exp(-(a-b)**2) + np.exp(-(a+b)**2)
        a, b = z[i, 1], z[j[section], 1]
        values *= np.exp(-(a-b)**2) + np.exp(-(a+b)**2)
        data[section] = values/(4*h*h)
    return csr_matrix((data, j, ptr), shape=(len(z),)*2)


def solve(xy, w, h, stretch, cutoff):
    K = folded(xy, h, stretch, cutoff)
    a = np.ones_like(w)
    for step in range(100):
        row = a*(K @ (w*a))
        err = np.max(abs(row-1))
        if err < 2.e-13:
            col = a*(K.T @ (w*a))
            err = max(err, np.max(abs(col-1)))
            assert err < 5.e-13
            return 2*(w @ np.log(a)), err, step
        a /= np.sqrt(row)
    raise ArithmeticError("symmetric iteration failed")


def physical(xy, w, h):
    # Independent check on a tiny grid: all four quadrants, raw costs,
    # alternating scaling, no gap, reflection folding or distance cutoff.
    x = np.vstack([xy*[i, j] for i in (1, -1) for j in (1, -1)])
    y = x*[2., .5]
    p = np.tile(w/4, 4)
    def cost(a, b):
        K = np.exp(-np.sum(((a[:, None, :]-b[None, :, :])/h)**2, axis=2))
        u = np.ones_like(p)
        for _ in range(10000):
            v = 1/(K.T @ (p*u))
            u = 1/(K @ (p*v))
            if np.max(abs(v*(K.T @ (p*u))-1)) < 2.e-13:
                return h*h*(p @ (np.log(u)+np.log(v)))
        raise ArithmeticError("physical-cost check failed")
    return (5/16-cost(x,y)+.5*(cost(x,x)+cost(y,y)))/h**3


def experiment(h, order, spacing, cutoff, tiny=False):
    factor, C, C1 = prediction()
    leading = factor*C
    vals, sizes, steps, errors, curvature = [], [], [], [], []
    for stretch in [1, math.sqrt(2), 2]:
        panels = 1 if tiny else math.ceil(stretch/(2.5*h))
        density = 0 if tiny else (math.pi/2)*stretch/(spacing*h)
        xy, w = quadrant(panels, order, density)
        value, err, step = solve(xy, w, h, stretch, cutoff)
        vals.append(value)
        curvature.append((value-2*C*h*perimeter(stretch)/math.pi)/h**2)
        sizes.append(len(w))
        errors.append(err)
        steps.append(step)
    xx, xy_value, yy = vals
    scaled = (.5*(xx+yy)-xy_value)/h
    raw_diff = abs(scaled-physical(xy, w, h))*h**3 if tiny else ""
    if tiny:
        assert raw_diff < 1.e-11
    return dict(h=h, order=order, spacing=spacing, cutoff=cutoff,
                nxx=sizes[0], nxy=sizes[1], nyy=sizes[2],
                Fxx=xx, Fxy=xy_value, Fyy=yy, scaled=scaled, factor=factor,
                leading=leading, diff_h2=(scaled-leading)/h**2,
                curvature_xx=curvature[0], curvature_xy=curvature[1],
                curvature_yy=curvature[2], curvature_limit=.25-4*C1,
                residual=max(errors), steps=max(steps), raw_diff=raw_diff)


def main():
    rows = [experiment(.25, 3, 0, 9, tiny=True)]
    for h in [.2, .1, .05, .025]:
        for k, spacing in [(8, .75), (10, .65)]:
            row = experiment(h, k, spacing, 6)
            print(row, flush=True)
            rows.append(row)
    rows.append(experiment(.1, 10, .65, 8))
    assert abs(rows[-1]['scaled']-rows[4]['scaled']) < 1.e-10
    write("ellipse.csv", rows)


if __name__ == "__main__":
    main()
