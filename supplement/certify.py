"""Exact-integer certificate for the first three half-line log moments.

Run python -B certify.py for verification. Optionally regenerate the trial with
python -B certify.py --make. Only the Python standard library is required.
All estimates apply to the continuous integral equation.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm
from operator import mul
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PROFILE = HERE / "trial.txt"
B = 2**160
P, D, N = 96, 26, 30
# Panels [i/4,(i+1)/4] have local coordinate u = 8s - (2i+1).
# Ascending polynomial coefficients have denominator B unless stated otherwise.
L = lcm(*range(1, N+D+2))
H = 8*L*B**2                  # common denominator for approximations to Kb
E = F(1, 10**28)


def require(condition):
    if not condition:
        raise ArithmeticError("certificate check failed")


def atan_bounds(x):
    a = sum(F((-1)**j, (2*j+1)*x**(2*j+1)) for j in range(40))
    return a, a+F(1, 81*x**81)


def normalizer():
    # Machin's identity, alternating series, and two exact square comparisons.
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    low, high = 16*a-4*d, 16*b-4*c
    r = isqrt(B**2 // high)
    require(r*r*high <= B**2 <= (r+1)**2*low)
    return r


def exponential_base():
    # B exp(-1/64), rounded down.
    a = sum(F((-1)**j, factorial(j)*64**j) for j in range(20))
    r = (B*a)//1
    require(B*(a+F(1, factorial(20)*64**20)) <= r+1)
    return r


NOR, BASE = normalizer(), exponential_base()


@lru_cache(None)
def exp_square(k):
    # Error <= 2 k^2 / B by induction, actual value exp(-(k/8)^2).
    a = B
    for j in range(k*k):
        a = a*BASE//B
    return a


@lru_cache(None)
def gaussian(k):
    """G((k+u)/8), uniform error <= E on |u|<=2, |k|<=192."""
    require(abs(k) <= 192)
    g0 = exp_square(abs(k))*NOR//B
    # Exact coefficients are G(k/8) T_n/(32^n n!).
    t = [1, -k]
    for j in range(2, N+1):
        t.append(-k*t[-1] - 32*(j-1)*t[-2])
    den = [32**j*factorial(j) for j in range(N+1)]
    mass = sum(F(abs(x)*2**j, den[j]) for j, x in enumerate(t))
    arithmetic = ((2*k*k+2)*mass + 2**(N+1))/B
    # Cauchy's estimate on |u|=24: |G| <= e^9 <= 3^9.
    remainder = F(3**9*12, 11*12**(N+1))
    require(arithmetic+remainder <= E)
    return [g0*x//d for x, d in zip(t, den)]


def integral_power(n):
    """L times integral of u^n over [-1,1]."""
    return 0 if n % 2 else 2*(L//(n+1))


@lru_cache(None)
def matrix():
    # For panel offset j, row a, column c, tabulate L*B times
    # [u^a] integral_{-1}^1 G_poly((2j+u-v)/8) v^c dv.
    # Descending offsets allow contiguous source panels in apply_kernel.
    rows = [[] for a in range(N+1)]
    integrals = [integral_power(n) for n in range(N+D+1)]
    for j in range(P-1, -P, -1):
        g = gaussian(2*j)
        for a in range(N+1):
            r = [comb(a+b, b)*(-1)**b*g[a+b] for b in range(N+1-a)]
            rows[a].extend(sum(r[b]*integrals[b+c] for b in range(c%2, len(r), 2))
                           for c in range(D+1))
    # K1(s) = 1/2 + integral_0^s G(x) dx. Integrate panel by panel.
    left, constant = H//2, []
    for i in range(P):
        g = gaussian(2*i+1)
        v = [B*x*(L//(n+1)) for n, x in enumerate(g)]
        constant.append([left+sum((-1)**n*x for n, x in enumerate(v))] + v)
        left += sum(B*x*integral_power(n) for n, x in enumerate(g))
    return rows, constant


def apply_kernel(b, degree):
    """Polynomials for K b with denominator H. Full degree is N+1."""
    rows, constant = matrix()
    w = [x - (B if n == 0 else 0) for p in b for n, x in enumerate(p)]
    result = []
    for i in range(P):
        start = (P-1-i)*(D+1)
        stop = start + len(w)
        poly = constant[i][:degree+1]
        for a in range(min(degree, N)+1):
            poly[a] += sum(map(mul, w, rows[a][start:stop]))
        result.append(poly)
    return result


def generate():
    """Untrusted generator. Its convergence is not a proof obligation."""
    b = [[B]+[0]*D for _ in range(P)]
    for step in range(88):
        for p, k in zip(b, apply_kernel(b, D)):
            v = [B*H//k[0]]
            for n in range(1, D+1):
                v.append(-sum(k[j]*v[n-j] for j in range(1, n+1))//k[0])
            p[:] = [(x+y)//2 for x, y in zip(p, v)]
        if step % 10 == 9:
            print("Trial iteration", step+1, flush=True)
    PROFILE.write_text("".join(" ".join(map(str, p))+"\n" for p in b),
                       encoding="ascii")


def load_profile():
    return [list(map(int, row.split())) for row in
            PROFILE.read_text(encoding="ascii").splitlines()]


def product(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def bounds(b):
    """Return compact residual, tail residual and weighted L2 error."""
    require(len(b) == P and all(len(p) == D+1 for p in b))
    for p in b:
        spread = sum(map(abs, p[1:]))
        require(98*B <= 100*(p[0]-spread) and 100*(p[0]+spread) <= 165*B)
    # |b-1|<=1. Error in K1 is <=24E, in K(b-1) <=24E.
    err = 0
    for p, k in zip(b, apply_kernel(b, N+1)):
        r = product(p, k)
        r[0] -= B*H
        err = max(err, sum(map(abs, r)))
    rho = F(err, B*H) + 96*E
    # At s=24+x, |K b - 1| <= gamma exp(-x^2).
    def exp_upper(k):
        return F(exp_square(k)+2*k*k, B)
    gamma = exp_upper(192)/2
    for i, p in enumerate(b):
        w = abs(p[0]-B)+sum(map(abs, p[1:]))
        gamma += F(w, 4*B)*exp_upper(2*(P-i-1))
    # ||exp(s/8)(b-m)||_2 using the weighted positive-kernel estimate.
    weighted = 25*(210*rho+42*gamma)
    require(rho < F(1, 10**26) and gamma < F(42, 10**27))
    require(weighted < F(1, 10**22))
    require(20*(weighted+max(2*rho, gamma)) < F(21, 10**22))
    return rho, gamma, weighted


def verify(b):
    return bounds(b)[2]


def log_profile(b):
    """Polynomials for log b, with uniform error <= E on each panel."""
    polys = []
    for p in b:
        require(B//2 <= p[0] <= 2*B)
        require(2*sum(abs(x)*2**j for j, x in enumerate(p[1:], 1)) <= p[0])
        # log b(0) in local coordinates, via artanh with |z| <= 1/3.
        z = F(p[0]-B, p[0]+B)
        v = sum(2*z**j/j for j in range(1, 65, 2))
        ell = [B*v//1]
        # Coefficients a_n of u b'/b, rounded by polynomial division.
        a = [0]
        for n in range(1, 101):
            x = B*n*p[n] if n <= D else 0
            a.append((x-sum(p[j]*a[n-j] for j in range(1, min(n, D)+1)))//p[0])
            ell.append(a[n]//n)
        # Log constant tail <= 3/3^65. On |u|<=2, the nonconstant log
        # is bounded by log(2)<1, hence a Cauchy tail <=2^-100 at |u|<=1.
        # Each a_n/B errs by <=2/B by induction, each ell_n/B by <=3/B.
        require(F(3, 3**65)+F(1, 2**100)+F(301, B) <= E)
        polys.append(ell)
    return polys


def moment_intervals(b, weighted):
    ell = log_profile(b)
    scale = lcm(*range(1, 104))
    for j, norm in enumerate([2, 12, 157]):
        total = 0
        for i, p in enumerate(ell):
            # Integrate the polynomial ((2i+1+u)/8)^j * ell_i(u).
            q = p
            for _ in range(j):
                q = product(q, [2*i+1, 1])
            total += sum(q[n]*(2*scale//(n+1)) for n in range(0, len(q), 2))
        center = F(total, 8**(j+1)*B*scale)
        radius = 5*norm*weighted + 24**(j+1)*E/(j+1)
        yield center-radius, center+radius


def decimal(x, digits):
    sign = "-" if x < 0 else ""
    a, r = divmod(abs(x), 10**digits)
    return f"{sign}{a}.{r:0{digits}d}"


def report(b):
    rho, gamma, weighted = bounds(b)
    yield "0.98 <= b <= 1.65"
    uniform = 20*(weighted+max(2*rho, gamma))
    for name, x in [("rho", rho), ("gamma", gamma), ("weighted L2", weighted),
                    ("uniform error", uniform)]:
        yield f"{name} <= {-((-10**30*x)//1)}e-30"
    for j, (lo, hi) in enumerate(moment_intervals(b, weighted)):
        digits = 18
        left = decimal(10**digits*lo//1, digits)
        right = decimal(-((-10**digits*hi)//1), digits)
        yield f"C{j} in [{left}, {right}]"


if __name__ == "__main__":
    if sys.argv[1:] == ["--make"]:
        generate()
    elif sys.argv[1:]:
        raise SystemExit("usage: python -B certify.py [--make]")
    output = "\n".join(report(load_profile()))+"\n"
    print(output, end="")
    (HERE / "certified.txt").write_text(output, encoding="ascii")
