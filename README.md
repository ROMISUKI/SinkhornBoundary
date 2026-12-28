# Boundary Terms in the Sinkhorn Divergence

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25725841.svg)](https://doi.org/10.5281/zenodo.25725841)

**Three Interval Coefficients, a Sharp Regularity Threshold, and a Surface Law**

- **Author:** Zhide Duan (Tongji University, Shanghai, China)
- **ORCID:** [0009-0001-4324-4422](https://orcid.org/0009-0001-4324-4422)
- **Contact:** `2252878@tongji.edu.cn`
- **MSC 2020:** `49Q22`, `45G10`, `41A60`

---

## Overview

This repository contains the preprint manuscript, LaTeX source, figures, Python numerical verification scripts, computer-assisted rational certificates, and auxiliary Lean 4 formal checks for *Boundary Terms in the Sinkhorn Divergence*.

Key results established in the manuscript:
1. **Two-term interval expansion (Theorem 1.1):** For fixed strictly positive $C^2$ densities on compact intervals, $S_\varepsilon - W_2^2 = -CA\varepsilon^{3/2} + B\varepsilon^2 + O(\varepsilon^{5/2})$, where $A = \sum_{e\in\{0,1\}}(\sqrt{u(e)}-\sqrt{v(e)})^2$ and $B$ combines interior displacement-interpolated Fisher information with an endpoint-derivative correction.
2. **Third-order interval coefficient & double-zero resolution (Theorem 6.2):** When endpoint traces match, the $\varepsilon^{5/2}$ coefficient reduces to $\mathcal K \sum_{e\in\{0,1\}} u(e)(u'(e)-v'(e))^2$ with $\mathcal K < -10^{-3}$ certified by rational arithmetic, resolving the double-vanishing family at $a_* = (21-\sqrt{231})/12$.
3. **Higher-dimensional surface law & affine curvature (Theorem 1.2 & Proposition 5.2):** Under convex source $\Omega$, $C^2$ boundaries, positive Lipschitz densities, and a uniformly elliptic $C^{1,1}$ gradient diffeomorphism $T=\nabla\Phi$, the leading bias is $-C\varepsilon^{3/2}\int_{\partial\Omega} f(1+|b|-2\sqrt{n\cdot b})\,\mathrm dS + O(\varepsilon^2)$ ($b=(DT)^{-1}n$). For symmetric positive definite affine maps on $C^3$ (possibly nonconvex) domains with $C^2$-extendable positive densities, we also obtain the complete $\varepsilon^2$ curvature coefficient.
4. **Sharp interior regularity threshold (Theorem 7.1):** An interior Gaussian increment condition $Q_h(\sqrt f)+Q_h(\sqrt g)=o(h)$ is sufficient in general and necessary for comparison against any fixed dilation $(a^2\mathrm{id})_\#\mu$ ($a>1$), giving a sharp class-wide Hölder threshold at $\beta=1/2$ and sharp remainder $O(\varepsilon^{1+\beta})$ for $0<\beta\le 1$.

---

## Repository Layout

- `paper/`
  - `boundary_manuscript.pdf` — Compiled preprint (31 pages, 3 figures).
  - `boundary_manuscript.tex` & `references.tex` — Complete LaTeX source (`\pdfoutput=1` enabled).
  - `figures/` — Vector PDF figures (`profile.pdf`, `convergence.pdf`, `ellipse.pdf`).
- `supplement/`
  - `certify.py` & `trial.txt` — Rational-arithmetic verifier certifying 18-digit enclosures of $C, C_1, C_2$ (Appendix A.1).
  - `sign.py` — Rational cubature verifier certifying $\mathcal K < -10^{-3}$ (Appendix A.2).
  - `compute.py`, `ellipse.py`, `reflection.py`, `figures.py` — Exploratory numerical diagnostics and figure generators.
  - `BoundaryChecks.lean` — 11 auxiliary algebraic/analytic declarations verified in Lean 4 (`v4.36.0` / Mathlib).
  - `README.md` — Detailed reproduction instructions for all tables, certificates, and figures.

---

## Quick Verification

To independently run the two computer-assisted rational certificates (pure Python standard library, no external dependencies):

```bash
cd supplement
python certify.py
python sign.py
```

For full numerical and Lean 4 reproduction instructions, see [`supplement/README.md`](supplement/README.md).

---

## AI Disclosure

Substantive AI assistance was used in mathematical derivations, extensions, computation, auxiliary formal checks, read-only refereeing, and LaTeX typesetting; full details are documented in the *Acknowledgments and AI disclosure* section of [`paper/boundary_manuscript.pdf`](paper/boundary_manuscript.pdf). This preprint has not yet undergone external peer review.

## License

- Code and verification scripts in `supplement/` are released under the **MIT License** (see [`LICENSE`](LICENSE)).
- The manuscript (`paper/`) remains copyright © 2026 Zhide Duan; redistribution for non-commercial academic archiving (including arXiv and Zenodo) is permitted.
