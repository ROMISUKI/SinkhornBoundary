# Boundary Terms in the Sinkhorn Divergence

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25725841.svg)](https://doi.org/10.5281/zenodo.25725841)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2027-01-02-000079.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-02-000079)
[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/ROMISUKI/SinkhornBoundary.svg)](https://pragyaangaur.dev/paperlane/lean/ROMISUKI/SinkhornBoundary.html)

**Interval Expansions, Non-Affine Hessian Geometry, and Regularity Obstructions**

- **Author:** Zhide Duan (Tongji University, Shanghai, China)
- **ORCID:** [0009-0001-4324-4422](https://orcid.org/0009-0001-4324-4422)
- **Contact:** `2252878@tongji.edu.cn`
- **MSC 2020:** `49Q22`, `45G10`, `41A60`
- **Version:** `v2.0.0` (29 December 2026)

---

## Overview

This repository contains the v2.0.0 preprint manuscript (46 pages), LaTeX source, vector figures, the complete 293-module Lean 4 formalization (`lean4/`), Python numerical diagnostics, and computer-assisted rational certificates (`supplement/`) for *Boundary Terms in the Sinkhorn Divergence*.

Key results established in the manuscript:
1. **Two-term interval expansion (Theorem 1.1):** For fixed strictly positive $C^2$ densities on compact intervals, $S_\varepsilon - W_2^2 = -CA\varepsilon^{3/2} + B\varepsilon^2 + O(\varepsilon^{5/2})$, where $A = \sum_{e\in\{0,1\}}(\sqrt{u(e)}-\sqrt{v(e)})^2$ and $B$ combines interior displacement-interpolated Fisher information with an endpoint-derivative correction.
2. **Higher-dimensional surface law & affine curvature (Theorem 1.2 & Proposition 5.2):** Under convex source $\Omega$, $C^2$ boundaries, positive Lipschitz densities, and a uniformly elliptic $C^{1,1}$ gradient diffeomorphism $T=\nabla\Phi$, the leading bias is $L_\partial\varepsilon^{3/2} + O(\varepsilon^2)$, vanishing if and only if $DT(x)\,n(x)=n(x)$ on $\partial\Omega$. For symmetric positive definite affine maps on $C^3$ (possibly nonconvex) domains with $C^2$-extendable positive densities, Proposition 5.2 gives the full $\varepsilon^2$ curvature coefficient with $O(\varepsilon^{5/2})$ remainder.
3. **Second-order bias for non-affine transport via the Hessian metric (Theorem 1.3 & Section 6):** When $f\in C^1(\overline\Omega)$ and $\Phi|_{\overline\Omega}$ admits a $C^3$ neighborhood extension (possibly nonconvex target $\Lambda$), $S_\varepsilon - W_2^2 = L_\partial\varepsilon^{3/2} + B\varepsilon^2 + o(\varepsilon^2)$, where $B = \mathcal B(M,\rho) - \frac12\mathcal B(I,f) - \frac12\mathcal B(I,g)$ is governed by the Hessian Riemannian metric $G=M=DT$, its cubic tensor $A_{ijk}=\partial_k M_{ij}$, trace $\tau=d\log\det M$, and $G$-mean curvature $H_G$. Whenever $L_\partial=0$, every boundary contribution to $B$ cancels pointwise on $\partial\Omega$.
4. **Lipschitz obstruction and cluster-interval structure (Theorem 1.4 & Section 7.1–7.2):** Under the original Lipschitz hypotheses of Theorem 1.2, a constant $\varepsilon^2$ coefficient need not exist: on the unit ball $U\subset\mathbb R^d$ ($d\ge2$), $T(x)=(\frac38+\frac58|x|^2)x$ with $f_{1/2}(x)=Z_{1/2}^{-1}(1+\frac12 t\sin(\log(1+|\log t|)))$ produces a nondegenerate compact cluster interval $[b_*-a_{\mathrm{osc}}, b_*+a_{\mathrm{osc}}]$ with $a_{\mathrm{osc}}=\frac{25|\partial U|C_1}{162 Z_{1/2}}>0$. Conversely, for every triple under Theorem 1.2, the cluster set is a nonempty compact interval captured identically along the fixed mesh $s_n=(n+1)^{-1/4}$.
5. **Finite-sum Cauchy criterion and oscillation recovery (Theorem 1.5 & Section 7.3–7.4):** Via $N(t)=\lceil t^{-4}\rceil$ alternating Sinkhorn normalizations on any finite measurable partition $P_t$ of radius $\rho_t=t^3/(4N(t)+1)$, the finite-sum approximation $J(t)$ satisfies $|S_t - J(t)| \le (16d_K^4+8d_K)t^3$; a constant $\varepsilon^2$ coefficient exists iff the three-scale sequence $(Z_n)$ is Cauchy (with limit $B$), and $(B_J(s_n))$ recovers the full cluster interval.
6. **Third-order interval coefficient & sharp interior regularity threshold (Theorems 8.2 & 9.1):** Under matched endpoint traces, the $\varepsilon^{5/2}$ coefficient simplifies to $\mathcal K\sum_{e\in\{0,1\}}u(e)(u'(e)-v'(e))^2$ with $\mathcal K < -10^{-3}$ certified by rational arithmetic; in 1D, the sharp class-wide Hölder threshold for the leading endpoint law is $\beta = 1/2$.

---

## Repository Layout

- `paper/`
  - `boundary_manuscript.pdf` — Compiled v2.0.0 preprint (46 pages, 3 figures).
  - `boundary_manuscript.tex` & `references.tex` — Complete LaTeX source (`\pdfoutput=1` enabled).
  - `figures/` — Vector PDF figures (`profile.pdf`, `convergence.pdf`, `ellipse.pdf`).
- `lean4/`
  - Complete Lean 4 formalization (Lean `4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`): 293 local modules in standalone kernel replay (`Replay.lean`), 292 nonempty modules checked individually by `leanchecker`, zero `sorry`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
  - Formally verifies Theorems 1.1 and 1.2–1.5 (including pointwise boundary cancellation, radial Lipschitz obstruction, cluster-interval structure, finite-sum error bound, Cauchy criterion, and agreement of Theorem 1.3 with the 1D and convex-domain affine coefficients).
  - Includes `SHA256SUMS`, `Audit/`, `NonAffineSinkhorn/reproduce.py`, and full audit logs.
- `supplement/`
  - `certify.py` & `trial.txt` — Rational-arithmetic verifier certifying 18-digit enclosures of $C, C_1, C_2$ (Appendix A.1).
  - `sign.py` — Rational cubature verifier certifying $\mathcal K < -10^{-3}$ (Appendix A.2).
  - `compute.py`, `ellipse.py`, `reflection.py`, `figures.py` — Exploratory numerical diagnostics and figure generators.
  - `BoundaryChecks.lean` — 11 standalone helper lemmas for the 1D/affine parts.

---

## Quick Verification

### 1. Lean 4 Formalization (293 modules)

```bash
cd lean4
lake exe cache get
python -B -X utf8 NonAffineSinkhorn/reproduce.py
```

### 2. Rational Certificates (pure Python standard library)

```bash
cd supplement
python certify.py
python sign.py
```

---

## AI Disclosure

AI systems autonomously proposed the research problems and extensions, carried out the mathematical proofs, computational experiments, rational certificates, Lean 4 formalization, independent read-only reviews, English exposition, and LaTeX/PDF typesetting. The author read and reviewed the manuscript and takes responsibility for its public presentation and faithful disclosure. This preprint has not undergone external human peer review.

## License

- Code, formal proofs, and verification scripts in `lean4/` and `supplement/` are released under the **MIT License** (see [`LICENSE`](LICENSE)).
- The manuscript (`paper/`) remains copyright © 2026 Zhide Duan; redistribution for non-commercial academic archiving (including arXiv and Zenodo) is permitted.
