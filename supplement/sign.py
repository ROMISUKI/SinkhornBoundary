"""Integer check of the strict fifth-order sign. See the paper's appendix.
Run with python -B sign.py. No floating-point quadrature is trusted.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
from certify import B, NOR, load_profile, moment_intervals, product, verify, require

# Rational nodes and weights for the *average* on [-1,1].
# Only the exact moment tests below are used, not properties of Legendre roots.
T = 10**32
half = [
    (98628380869681233884159726670405, 1755973016587593151591643806910),
    (92843488366357351733639113937787, 4007904357988010490281663853143),
    (82720131506976499318979474265039, 6075928534395159234470740453624),
    (68729290481168547014801980301933, 7860158357909676728480096931192),
    (51524863635815409196529071855119, 9276919873896890687085829506258),
    (31911236892788976043567182416848, 10259923186064780198296203283061),
    (10805494870734366206624465021983, 10763192673157889509793822165813)]
nodes = [(-x, w) for x, w in half] + half[::-1]
Q = 8*T
guard = 10**52
N = NOR*Q//B  # approximation of Q/sqrt(pi)


def grid(b):
    require(all(abs(u) < T and w > 0 for u, w in nodes))
    for j in range(28):
        moment = F(sum(w*u**j for u, w in nodes), T**(j+1))
        require(abs(moment - F(1-j%2, j+1)) < F(1, 10**29))
    result = []
    norm2 = F(0)
    for i, p in enumerate(b):
        require(sum(abs(x)*4**k for k, x in enumerate(p)) <= 3*B)
        d = [p[0]-B]+p[1:]
        if i >= 64:
            require(sum(map(abs, d))*10**15 < B)
        norm2 += sum(F(a, 4*(k+1)*B**2) for k, a in enumerate(product(d, d)) if k%2 == 0)
        for u, w in nodes:
            v = sum(x*u**k*T**(len(p)-1-k) for k, x in enumerate(p))
            result.append(((2*i+1)*T+u, w, (Q*v)//(B*T**(len(p)-1))))
    require(norm2 < F(78, 1000))
    return result


@lru_cache(None)
def exp_neg_square(x):
    """Q exp(-(x/Q)^2) with absolute error < 2 in integer units."""
    require(0 <= x <= 48*Q)
    num, den = x*x, Q*Q*65536
    a = guard
    for j in range(20, 0, -1):
        a = guard - (a*num)//(den*j)
    for _ in range(16):
        a = a*a//guard
    return a*Q//guard


def quadrature(rows):
    # Products below are exact integers. Group equal pairs using symmetry.
    # A = b(s)b(t)-1, d = (s-t)(1+2st)/6. The last integrand is
    # G(s-t) A^2 H^2 - 2 A H d e^(-s^2-t^2)/sqrt(pi) + d^2 G(s+t).
    j2 = jr = square = 0
    q2, q4 = Q**2, Q**4
    for i, (x, wx, vx) in enumerate(rows):
        ex = exp_neg_square(x)
        for y, wy, vy in rows[:i]:  # diagonals all vanish
            r = x-y
            rr = r*r
            a = vx*vy-q2
            h = r*(2*rr-3*q2)
            d = r*(q2+2*x*y)
            rpol = rr*(18*rr*q2-4*rr*rr-9*q4)
            g = exp_neg_square(r)
            common = wx*wy
            j2 += common*a*rr*g
            jr += common*a*rpol*g
            ah = a*h
            square += common*(ah*ah*g - 2*ah*d*ex*exp_neg_square(y)*Q
                              + d*d*exp_neg_square(x+y)*q4)
    # Multiply by two for symmetry and by 1/16 for panel areas.
    scale = F(N, 8*T*T*Q*Q)
    return (scale*F(j2, Q**4) - F(N, 2*Q),
            scale*F(jr, 72*Q**8) - F(N, 48*Q),
            scale*F(square, 36*Q**10))


def main():
    b = load_profile()
    err = verify(b)
    require(err < F(1, 10**18))
    require(list(moment_intervals(b, err))[2][0] > F(1097, 100000))
    # Error budget for each of the three integrals, detailed in the paper.
    require(24**2*3*10**6*(F(4, 4**28)+F(2, 10**29)) < F(1, 10**6))
    require((F(1, 25)**21/factorial(21)+F(40, guard))*2**16 < F(1, Q))
    j, r, z = quadrature(grid(b))
    radius = F(1, 10**5)
    require(j-radius > -F(176, 1000))
    require(r+radius < -F(8, 1000))
    require(z+radius < F(15, 1000))
    # See the independent scalar implication in BoundaryChecks.lean.
    upper = (-F(1097, 200000) + F(176, 32000) - F(1, 800)
             - F(8, 4000) + F(15, 8000)*F(20, 19)**2)
    require(upper < -F(1, 1000))
    lines = ["Certified strict enclosures (continuous integrals)"]
    for name, val in [("J2", j), ("JR", r), ("Ztest", z)]:
        low = (val-radius)*10**6
        high = (val+radius)*10**6
        lines.append(f"{name} in ({low//1-1}e-6, {high//1+2}e-6)")
    lines.append("Matched-trace coefficient K < -1/1000")
    report = "\n".join(lines)+"\n"
    print(report, end="")
    Path(__file__).with_name("sign.txt").write_text(report, encoding="ascii")


if __name__ == "__main__":
    main()
