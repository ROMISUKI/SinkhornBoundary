"""Double cancellation: compare half-line projection estimates to transport.
Both computations here are floating-point diagnostics only.
"""
from compute import np, math, gauss, projected, write
from scipy.linalg import solve

ROOT = (21-math.sqrt(231))/12


def estimate(length, order):
    # Finite interval with two ends, divided by two. K preserves constants
    # after balancing. Projection uses the weighted mean-zero gauge.
    s, w = gauss(length, length, order)
    r = s[:, None] - s
    G = np.exp(-r*r)/np.sqrt(np.pi)
    m = np.ones_like(w)
    for _ in range(150):
        v = G @ (m*w)
        if max(abs(m*v-1)) < 5.e-15:
            break
        m = np.sqrt(m/v)
    else:
        raise ArithmeticError("finite profile residual")
    P = m[:, None]*m*G*w
    H = r**3/3-r/2
    R = r**4/12-H**2/2
    C = w @ np.log(m)/2
    C2 = (w*np.minimum(s, length-s)**2) @ np.log(m)/2
    J2 = w @ ((P*r**2).sum(1)-.5)/2
    JR = w @ ((P*R).sum(1)-1/48)/2
    j = (P*r).sum(1)
    d = (P*H).sum(1)
    A = np.eye(len(s))
    plus = (w*j) @ solve(A+P, j)/2
    minus = (w*d) @ solve(A-P+w/w.sum(), d)/2
    K = -C2/2-(J2/2+plus)/16+(JR+minus)/4
    return dict(length=length, order=order, C2=C2, J2=J2, JR=JR,
                identity_error=abs(J2+C), Dplus=plus, Dminus=minus, K=K,
                coefficient=128*ROOT**2*K)


def direct(h, order, cutoff, prediction):
    # Same double-precision rule for all three plans, as in compute.py.
    panels = math.ceil((1-ROOT)**-2/(2*h))
    s, w = gauss(1, panels, order)
    a = ROOT
    t, d = 2*s-1, 1-a
    def primitive(z):
        return (z/(d*(d+a*z*z)) + np.arctan(z*np.sqrt(a/d))/(d*np.sqrt(a*d)))/4
    y = primitive(t)-primitive(-1.)
    F = (t/2)*y - (1-1/(d+a*t*t))/(8*a)
    vals = [projected(s, w, y, F, h, mode, cutoff) for mode in ("xx", "xy", "yy")]
    xx, xy, yy = [z[0] for z in vals]
    return dict(h=h, order=order, panels=panels, n=len(s), cutoff=cutoff,
                scaled=(xy-.5*(xx+yy))/h**3, prediction=prediction,
                residual=max(z[1] for z in vals), gap=max(z[2] for z in vals))


def main():
    moments = [estimate(L, k) for L, k in [(16, 10), (24, 12), (32, 14), (40, 16)]]
    write("projections.csv", moments)
    for row in moments:
        print(row, flush=True)
    pred = moments[-1]["coefficient"]
    assert abs(moments[-2]["coefficient"]-pred) < 1.e-8
    assert max(q["identity_error"] for q in moments) < 1.e-8
    rows = []
    for h in [.1, .05, .025, .0125, .00625, .003125]:
        for order in (8, 10):
            row = direct(h, order, 7.5, pred)
            rows.append(row)
            print(row, flush=True)
    write("double.csv", rows)


if __name__ == "__main__":
    main()
