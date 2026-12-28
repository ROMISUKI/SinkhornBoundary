# Reproducing *Boundary terms in the Sinkhorn divergence*

Run from the directory containing `boundary.tex`. The calculations are local and read no external data. Tables and figures are regenerated in place. Tested with CPython 3.10.8, NumPy 2.2.6, SciPy 1.15.3, Matplotlib 3.10.9, and TeX Live 2026 on Windows. The optional Lean check is independent of the paper build.

```sh
python -B supplement/compute.py
python -B supplement/reflection.py
python -B supplement/double.py
python -B supplement/ellipse.py
python -B supplement/certify.py
python -B supplement/sign.py
python -B supplement/figures.py
latexmk -pdf -interaction=nonstopmode -halt-on-error boundary.tex
```

Use a normal, non-optimized Python interpreter so assertions are enabled. No random draws are used. `figures.py` uses a local temporary font cache and fixed PDF timestamps. Rebuilding just the paper requires the three supplied PDFs in `figures/` and `references.tex`. The figures alone can be rebuilt from the supplied CSVs. Small numerical differences across software builds are possible.

## What the tables measure

The cost is the squared distance with multiplier $\varepsilon=h^2$ on KL relative to the product of the marginals. Our kernel has variance $h^2/2$. The standard-normal profile of Schubr (Lemma 3.8) [1] is evaluated at $\sqrt{2}\,s$ here. The solver does not prescribe the value at zero.

| File | Interpretation |
|---|---|
| `profile_checks.csv` | Composite Gauss–Legendre quadrature on unit panels up to `R`, with $m=1$ **beyond** `R`. The tail mass is $\operatorname{erfc}(R-s)/2$. Newton solves for the interior points. `at_zero` is the reciprocal convolution at zero. |
| `profile.csv` | Samples of the resulting log profile with `R=18, order=12`. They are for plotting; the two moments are computed at Gauss nodes. |
| `transport.csv` | Five targets, four noise widths, two quadrature orders. Each group has the same panel count for orders 6 and 10. |
| `mesh.csv` | Fixed grids for the quadratic target `curve`, including a deliberately under-resolved case. |
| `crosschecks.csv` | Two 60-node checks at $h=0.25$ compare the gap solver (`cutoff=9`) with the untruncated original-cost solver. The three rows at $h=0.025$ vary the gap cutoff (6, 7.5, 9). An empty `raw_diff` means the dense original-cost check was not run there. |
| `finite.csv` | Separate symmetric iteration on a finite interval, without an artificial tail. `at_zero_sq` is the **square** of the endpoint scaling. |
| `reflection.csv` | A pair of reflected nonlinear quantiles, solved without eliminating row variables. Reflection refers to the input laws, not to a change of kernel. |

In `compute.py` the source quantile is $s$. `uniform`, `curve` and `holdout` use $4s$, $4s-3s^2/2$ and $s+s^2/2$. `negative` and `positive` use the two values $a=1/4,3/4$ in the sign example, with $Y(0)=0$. The names refer to the sign of $S-W_2^2$. The extra quadratic target was not part of the initial pilot. For the five targets the number of panels is the ceiling of $D/(2h)$, with $D=4,4,2,2,16$ in this order.

For the transport tables:

- `scaled` is $L_h=(W_2^2-S_{h^2})/h^3$. `leading` is its predicted limit $CA$. The geometric factor $A$ in the theorem itself excludes $C$.
- `second` is $(CA-L_h)/h$, to be compared with `B`. `compute.py` evaluates the time integral of the interior Fisher information by adaptive quadrature rather than substituting the simplified quadratic form. The sign examples also have rational checks.
- `panels` times `order` is `n`. With a quadrature weight $w_i$, `residual` is the largest relative row or column error over the three plans, using the unmodified sums. `gap` is the largest absolute difference between the plan and multiplier evaluations **divided by $h^2$**, with the same normalization constant. The plan is only approximately feasible, so this discrepancy is not an error certificate. `steps` is the largest number of Newton updates in the three solves. `raw_diff` uses original, unscaled bias units.

## Algorithms and checks

For $X=s$ the gap is $D=2(F(s)-F(t)-(s-t)Y(t))$, where $F'=Y$. The physical cost minus $D$ is separable and integrates to $W_2^2$. We keep gaps at most $(h\,\mathrm{cutoff})^2$, with `cutoff=7.5` in `transport.csv` and `mesh.csv`. Each target has $Y'\ge 1$, so the preliminary band $|s-t|\le h\,\mathrm{cutoff}$ includes every retained pair. The normalized reference is $\exp(-D/h^2)/(h\sqrt\pi)$.

Given column log multipliers $b$, normalize rows of $K_{ij} w_j e^{b_j}$ to obtain $P$. The column mismatch has Jacobian $\operatorname{diag}(P^\top w)-P^\top\operatorname{diag}(w)P$. Pin one log multiplier. Correct the roundoff in the exact zero sum of the Newton right side before pinning. Apply preconditioned conjugate gradients to the reduced system. All stopping tests use the actual plans. For `raw_diff`, a separate dense log-domain alternating scaling uses the physical costs, including the unregularized part, without a band.

`reflection.py` first solves $a(G*a)=1$ on $[0,R]$ with two ends by $a\leftarrow\sqrt{a/(G*a)}$. The moment estimates are half the integrals of $\log a$ and $\min(s,R-s)\log a$ respectively. At $R=32$ with 12 nodes per unit panel they agree with the one-sided calculation to within $2\times 10^{-14}$. This is an empirical comparison.

It then tests $X=s+s^2/2$ and $Y=2s-s^2/2$. Both densities vary on the same interval and $Y(s)=3/2-X(1-s)$. The solver forms the dense coupled Jacobian, fixes the last column multiplier, and uses no explicit cutoff (tiny entries may underflow). It verifies the separable cost difference and solves both self-problems. `self_difference` compares their normalized values. For this pair $A=2(1-1/\sqrt2)^2$. The interpolated slope is $1+t+(1-2t)s$; integrating the square of its reciprocal's $s$-derivative gives $1/12$ after time integration, versus $7/24$ for each self-term. The inward endpoint sum is $-5/4$. Hence $B=5C_1/4-5/384$.

Useful benchmarks:

| Quantity | Observed |
|---|---:|
| $C$ and $C_1$ (one-sided, 18 panels) | 0.1758260022 and 0.0431464981 |
| Largest relative marginal error in `compute.py` tables | $2.50\times10^{-12}$ or smaller |
| Largest normalized plan/multiplier discrepancy | $6.00\times10^{-14}$ or smaller |
| Largest original-cost discrepancy on the two 60-node checks | $5.44\times10^{-15}$ or smaller |
| `curve`, $h=0.0125$, `scaled`, 192 vs. 1536 nodes | −1.485921 vs. 0.04390479 |
| Reflected pair, `second`, 800 nodes vs. predicted limit | 0.04066193 vs. 0.04091229 |

The coarse-grid sign reversal persists despite a marginal error below $4\times10^{-15}$. Compare resolutions **at fixed $h$** before comparing noise scales. The observed approach to the limits does not prove a continuum rate. The planar test below concerns affine transport only.

## The example with two vanishing coefficients

`double.py` writes `projections.csv` and `double.csv`. In the projection check the profile is balanced on a finite interval with two ends. Integration uses `order` Gauss nodes per unit panel. The stochastic operator `P` includes the quadrature weights. With $j(s)=\int (s-t)P(s,t)\,dt$ and $d(s)=\int H(s-t)P(s,t)\,dt$, solve $(I+P)u=j$ and $(I-P)v=d$ (a rank-one mean fixes the second gauge). The quadratic forms $\langle j,u\rangle$ and $\langle d,v\rangle$ divided by two estimate the half-line $D_+,D_-$, accounting for the two ends. `identity_error` checks $J_2=-C$. These are diagnostics of the projection formula. No truncation error for those inverses is asserted.

The transport check uses $a_*=(21-\sqrt{231})/12$ and $Y'=(1-4a_*s(1-s))^{-2}$. Set the number of panels to the ceiling of $(1-a_*)^{-2}/(2h)$, using 8 or 10 nodes per panel and the `compute.py` gap solver. In **this table only**, `scaled` is $(S_{h^2}-W_2^2)/h^5$, and `prediction` comes from the last row of `projections.csv`. The predicted limit is about $-0.121182$. Roundoff in cost subtraction matters increasingly at small $h$.

## Disk to equal-area ellipse

Run `python -B supplement/ellipse.py` to regenerate `ellipse.csv`. The script imports the Gauss rule, profile computation and CSV writer from `compute.py`. It recomputes $C,C_1$ locally. The largest sparse matrix has 31,106 rows and may need about 1 GiB of memory.

The source $D$ is the unit disk and the target is $MD$ with $M=\operatorname{diag}(2,1/2)$. The source has covariance $I_2/4$, so the unregularized cost of the gradient map $x\mapsto Mx$ is $5/16$. Subtracting the separable terms from $|x-My|^2$ leaves $(x-y)^\top M(x-y)$. The three centered values `Fxx`, `Fxy` and `Fyy` equal the self-values on $D,M^{1/2}D,MD$. The transformed coordinates $z=(\lambda x_1,x_2/\lambda)/h$ have $\lambda=1,\sqrt2,2$ respectively. In each case the kernel relative to normalized disk area is $h^{-2}\exp(-|z-z'|^2)$. Solve $a(Ka)=1$ by $a\leftarrow\sqrt{a/(Ka)}$ and average $2\log a$ against the probability weights.

For each kernel use $\lceil\lambda/(2.5h)\rceil$ equal radial panels with `order` Gauss nodes per panel. At radius $r$ take $m=\max(4,\lceil\pi\lambda r/(2h\,\mathrm{spacing})\rceil)$ angular midpoints in the first quadrant. The combined weight of the four reflections is $2r w_r/m$ for radial weight $w_r$. Average the kernel over these four images. A pair of orbits is discarded only if the closest pair in transformed coordinates is farther apart than `cutoff`. With both representatives in the first quadrant their unchanged signs realize that minimum. No further truncation is applied to retained orbits. `nxx`, `nxy` and `nyy` count quadrant nodes. The three rules need not have equal sizes because each approximates a separate continuum integral.

- `scaled` equals $(\tfrac12(F_{xx}+F_{yy})-F_{xy})/h$. The surface integral `factor` is obtained by adaptive quadrature in normal angle and cross-checked using complete elliptic integrals for the perimeters. `leading` is $C$ times `factor`. `diff_h2` is $(L_h-L_*)/h^2$. The affine formula predicts boundedness of this quotient.
- `curvature_xx`, `curvature_xy` and `curvature_yy` are $(F_h[U]-2Ch|\partial U|/\pi)/h^2$ on the three domains. Their common `curvature_limit` is $1/4-4C_1$. `residual` is the largest absolute relative row or column error in the three reduced solves. `steps` is the largest number of symmetric updates.
- The four noise widths from $0.2$ to $0.025$ each use $(\mathrm{order},\mathrm{spacing})=(8,0.75),(10,0.65)$ and cutoff 6. At $h=0.1$ the final row retests the finer rule with cutoff 8. The change in `scaled` is below $10^{-12}$.
- The first row tests the reduction alone on an intentionally coarse common rule with three radial nodes and four angular midpoints per quadrant (`spacing` set to zero as a flag). `raw_diff` is the absolute discrepancy in original bias units against an independent alternating solve on all 48 points, using physical costs without a cutoff. It is below $10^{-13}$ on this grid. The negative `scaled` in that row illustrates discretization error. This row is excluded from the convergence comparison.


## Rational certificates

### Continuous bounds for the half-line profile

From `07_final/`, run `python -B supplement/certify.py` (Python 3.9 or newer,
standard library only). It reads `supplement/trial.txt` and regenerates
`supplement/certified.txt`. Every verification step uses integers or exact
fractions. The three intervals enclose the continuous moments of the
half-line solution. These bounds do not control the quadrature errors of
the transport experiments.

Each row of `trial.txt` gives 27 integers in ascending powers of
`u = 8*s - (2*i+1)`, divided by `2**160`, for panel `[i/4,(i+1)/4)`
with zero-based `i = 0,...,95`. The trial equals 1 beyond the panels.
To regenerate it as well, run `python -B supplement/certify.py --make`.
This slower optional step overwrites the trial with 88 averaged reciprocal
iterations starting from 1, truncating the local series at degree 26.
Convergence of these iterations is unnecessary for the certificate.

The verifier checks all panels, all Gaussian polynomial remainders, and
an analytic bound beyond 24. The output reports a compact bound on
`|b Kb - 1|`, a Gaussian tail bound on `|Kb - 1/b|`, weighted L2 and
uniform bounds on `b - m`, and outward-rounded moment intervals.
The L2 weight multiplies the error by `exp(s/8)` before taking its norm.
In the output, `C0` denotes `C`. To reuse the estimates, `load_profile()`
returns the integer rows and `verify(rows)` returns a rational upper bound
on the weighted L2 error. The derivation is in the paper's certificate
for the half-line moments.

### Sign check

Run `python -B supplement/sign.py` to recheck the input trial, perform the positive rational cubature from Appendix A.2, and write `sign.txt`. The program uses Python integers and fractions. The analytic error budget covers tails, replacement of the continuous profile by the trial, polynomial moment errors, and rounding. The tested flux yields an upper bound on $D_-$, so the certified result is $\mathcal K<-0.001$. The additional digits estimated for $\mathcal K$ in `projections.csv` are not certified.

## Optional Lean checks

From a configured Mathlib project using Lean **4.36.0** and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run the following with the actual path:

```sh
lake env lean "/absolute/path/to/supplement/BoundaryChecks.lean"
```

The file prints eleven declarations and their axioms. Four additions check `matched_trace` (slope cancellation), `image_flux` (the polynomial in the image term), `fifth_sign` (the sign implication given the stated bounds), and `double_zero` (the exact root and the strict sign given a negative factor). The original seven check the integrated residual estimate under a quadratic-form hypothesis, a logarithm inequality, the projected coefficient **given** three moments, the second stream derivative without the constant Gaussian prefactor, the scalar normal-stretch inequality, the algebraic quantile identity, and the second-difference bound used to invert a dilation. In the last check use $x_n=D_*(h/a^n)$ and $r=a^{-\gamma}$. The kernel analysis, the rational verification programs and the main theorems have not been formalized. See [the Lean transcript](../records/lean-verified.txt).

## 参考文献

[1] Schubr S (2026). The small-regularization limit of the Sinkhorn metric tensor on bounded domains. *Luminary Research Archive LO-2026-0210 v1*. https://doi.org/10.5281/zenodo.24565657
