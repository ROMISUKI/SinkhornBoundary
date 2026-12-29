# Second-order bias via the Hessian metric

**Status.** Derivation and proof guide for open question (i) in
[`boundary_manuscript.tex`, line 990](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L990).
Under the hypotheses of Theorem 1.2 the normalized
second remainder can have an interval of limit points (§7). With the
additional regularity below, (1)–(2) give the full coefficient, including
the curvature and normal derivative terms. The target can be nonconvex.
Sections 11–14 give a test under the original hypotheses, using finitely
many cell masses and distances per scale. The names below refer to the namespace
`NonAffineSinkhorn` unless qualified otherwise. See [Progress.md](Progress.md)
for the verification commands and a guide to the source files.

## 1. Formula and hypotheses

Use the full squared distance, \(h=\sqrt\varepsilon\), and \(C,C_1,m,\ell=\log m\)
of the [manuscript, lines 89–114](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L89).
In particular \(m(s)\int_0^\infty
\pi^{-1/2}e^{-(s-t)^2}m(t)\,dt=1\) for \(s\ge0\), and
\(C_j=\int_0^\infty s^j\ell(s)\,ds\), \(C=C_0\).

**Hypotheses for the positive result.** Work in a finite-dimensional real
inner product space of dimension \(d\ge1\). Let \(\Omega,\Lambda\) be
bounded open sets with \(C^2\) boundaries, with \(\Omega\) convex. Let
\(f,g\) be continuous and strictly positive on the respective closures,
with integral one over the open sets. Set \(\mu=f\,dx|_\Omega\) and
\(\nu=g\,dy|_\Lambda\). Assume \(T(\Omega)=\Lambda\), \(T_\#\mu=\nu\),
\(T=\nabla\Phi\), \(M=DT\) on \(\overline\Omega\) using derivatives
relative to the closure. Assume \(cI\le M\le LI\) for \(0<c\le L\) and
\(M\) Lipschitz there (`SinkhornBoundary.GradientMap`).
The two regularity requirements beyond the
[surface law, lines 150–159](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L150) are:

* \(f\in C^1(\overline\Omega)\) in the sense of `ContDiffOn`;
* \(\Phi|_{\overline\Omega}\) admits a \(C^3\) extension to a neighbourhood
  of \(\overline\Omega\) (`ExtendsPotential`).

The Jacobian identity \(g(Tx)=f(x)/\det M(x)\) holds on the closure.
The inverse on the image is differentiable there, with differential
\(M(x)^{-1}\) at \(Tx\). Thus \(dg\) exists and is continuous up to the
boundary (`Body.Gradient.target_differentiable`, `target_derivative_cont`).
No derivatives of a zero extension are taken. The extra hypotheses suffice;
the counterexample rules out the original class as a whole and does not
give a necessary regularity condition.

Put \(G=M\), viewed as a Riemannian metric on the source, and write
\[
 dV=\sqrt{\det M}\,dx,\quad \rho=f/\sqrt{\det M},\quad
 A_{ijk}=\partial_k M_{ij},\quad \tau_k=M^{ij}A_{ijk}.
\]
The cubic tensor uses the original affine connection; its components in a
pointwise *linear* orthonormal frame are used for contractions. In particular
\(\tau=d\log\det M\). All norms in the cross formula use \(G\).
Let \(n\) be the Euclidean outer normal,
\(\sigma=(n^TM^{-1}n)^{1/2}\), \(N=M^{-1}n/\sigma\),
\(dS_G=\sqrt{\det M}\,\sigma\,dS\). Define
\[
 \Gamma(v,w)=\tfrac12 M^{-1} A(v,w,\cdot),\qquad
 H_G=\sum_{\alpha=1}^{d-1}
 G(D_{e_\alpha}N+\Gamma(e_\alpha,N),e_\alpha)
\]
in an orthonormal tangent frame. Thus the outward convention gives positive
curvature for a Euclidean sphere. Write
\[
\begin{split}
 \mathcal B(G,\rho)={}&\int_\Omega \rho\left[
 \frac{|d\log\rho|_G^2}{16}+
 \frac{|A|_G^2}{48}-\frac{|\tau|_G^2}{64}\right]dV\\
 &+\int_{\partial\Omega}
 \left[-2C_1\,d\rho(N)+(\tfrac18-2C_1)H_G\rho\right]dS_G .
\end{split} \tag{1}
\]
Use the same expression for \(I,f\) on the source and \(I,g\) on the target
(both have \(A=0\)). The coefficient in the divergence is
\[
 B=\mathcal B(M,\rho)-\tfrac12\mathcal B(I,f)-\tfrac12\mathcal B(I,g).
 \tag{2}
\]
**Theorem** (`second_order_limit`, `nonaffine_expansion`). Write
\[
 L_\partial=-C\int_{\partial\Omega} f
     \left(1+|M^{-1}n|-2\sigma\right)\,dS .
\]
Then, with relative entropy measured against the product of the two marginals,
\[
 S_\varepsilon(\mu,\nu)-W_2^2(\mu,\nu)
 =L_\partial\,\varepsilon^{3/2}+B\,\varepsilon^2+o(\varepsilon^2).
\]
In fact the [centred cross cost](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L172)
\[
 F_h=\frac{E_{h^2}-W_2^2}{h^2}+d\log(h\sqrt\pi)
       +\tfrac12\left(\int_\Omega f\log f\,dx+\int_\Lambda g\log g\,dy\right)
\]
has coefficients
\(2C\int_{\partial\Omega}f\sigma\,dS\) and \(\mathcal B(M,\rho)\) at
orders \(h,h^2\). Each centred self cost has the corresponding Euclidean
coefficients. See `domain_limits`, `source_expansion` and
`coefficient_integrable`. No \(O(h^5)\) bound on the bias remainder is
claimed at this regularity. If \(L_\partial=0\), all boundary contributions
to (2) cancel (§10).

## 2. Duality with a trial plan

Pull the second coordinate back by \(T\). With \(\mu=f\,dx\), the reference
measure is now \(\mu\otimes\mu\). The cost differs from
\[
 D=2[\Phi(x)-\Phi(y)-T(y)\cdot(x-y)]
\]
by \( |x|^2-2\Phi(x)+|T(y)|^2+2\Phi(y)-2y\cdot T(y)\).
This separable part has the same integral for every coupling. Since
\(D\ge c|x-y|^2\) and \(D(x,x)=0\), the diagonal attains the unregularized
infimum, which is exactly that integral. The pullback is bijective on
couplings and preserves relative entropy. Set
\(D_s=(x-y)\cdot(T(x)-T(y))\), \(D_a=D-D_s\).
Use the following densities relative to the **probability product**:
\[
 P=\frac{v(x)v(y)e^{-D_s/h^2}}{(h\sqrt\pi)^d\sqrt{\rho(x)\rho(y)}},
 \qquad V=\frac{D_a}{h^2}-\frac{\log\det M(y)-\log\det M(x)}4,\quad K=P e^{-V}.
\]
Here \(v=m(R/h)\), where the depth \(R\) of §4 vanishes on the boundary
and is bounded away from zero outside a boundary collar. \(P\) is symmetric, without any
exact scaling requirement. Since \(\int\log\rho\,d\mu=(\mathrm{Ent} f+\mathrm{Ent}g)/2\),
the centred value (manuscript lines 172–177) has lower bound
\[
 L_h=2\int\log v\,d\mu +1-\int K\,d\mu^2 .
 \tag{3}
\]
For any feasible \(Q=(1+b)P\) of finite relative entropy, \(F_h-L_h\)
is bounded above by
\[
 \int P\,[\operatorname{klFun}(1+b)+bV+e^{-V}-1+V]\,d\mu^2,\qquad
 \operatorname{klFun}(t)=t\log t+1-t.
 \tag{4}
\]
In fact this is the gap of that specific plan by substitution. Its integrand
is \(K\operatorname{klFun}(Q/K)\). `dual_gap` first proves the identity
for an arbitrary finite-entropy plan by its Radon–Nikodym derivative.
For \(r=(y-x)/h\), \(|V|\lesssim h(|r|+|r|^3)\), and both \(P,K\) are
bounded by a constant times \(h^{-d}\exp(-c|r|^2)\). Hence
\[
 1-\int K=1-\int P-\tfrac12\int P V^2+O(h^3)
 \tag{5}
\]
by antisymmetry and the global exponential Taylor bound with factor \(1+e^{-V}\).
For \(|b|\le1/2\), `tilted_gap_bound` bounds the integrand in (4) by
\[
 P\left[\tfrac12(b+V)^2+4|b|^3+4|V|^3(1+e^{-V})\right].
\]
For \(\|b\|_\infty=O(h)\) the last two terms integrate to \(O(h^3)\).
The constant may depend on a fixed approximation used in §5. All
unsubscripted plan integrals here use \(d\mu^2\).

## 3. A change of variables that removes second derivatives of \(M\)

Fix \(x\), set \(S=M(x)^{1/2}\), \(z=S(y-x)\), \(t=S^{-1}(T(y)-T(x))\),
\(w=(z+t)/2,\ k=(t-z)/2\). Then **exactly**
\[
 D_s=|w|^2-|k|^2,\quad
 dV(y)=J\,dw,\quad
 J=\frac{\sqrt{\det L}}{\det((I+L)/2)}
   =\sqrt{\det(I-C_*^2)},\quad
 L=S^{-1}M(y)S^{-1},\quad C_*=(L-I)(L+I)^{-1}.
 \tag{6}
\]
The map is injective by strong monotonicity in \(z\). In fact the squared
distance of the images of \(y,y'\) is at least \(c|y-y'|^2\) by the
chord identity. Both \(|w|\) and \(|z|\) are comparable to
\(|y-x|\). Work in the affine frame \(S^{-1}\) at \(x\), so \(A=A_x\) has
orthonormal indices. Uniformly for small \(w\),
\[
 k=\tfrac14 A(w,w,\cdot)+o(|w|^2),\qquad
 J=1-\tfrac18|A(w,\cdot,\cdot)|^2+o(|w|^2).
\]
Consequently the difference between the transformed kernel and
\(\pi^{-d/2}e^{-|r|^2}\,dr\), now with \(r=w/h\), divided by \(h^2\),
converges at each fixed interior \(x,r\) to that Gaussian times
\[
 \tfrac1{16}|A(r,r,\cdot)|^2-\tfrac18|A(r,\cdot,\cdot)|^2 .
\]
The difference quotient on the transformed domain is bounded by
\(C(|r|^4+|r|^2)e^{-c|r|^2}\): use \(|k|\le C|w|^2\),
\(|J-1|\le C|w|^2\), \(|w|^2-|k|^2\ge c|w|^2\), and the mean value
inequality for the exponential. The comparison includes the same transformed
domain and both profile factors on each side, so no boundary indicator has
been differentiated here. In Lean the comparison Gaussian is pulled back
to the original domain by the determinant of \(D_yw\). One can then
use \(y=x+h u\) in a fixed integral over \(u\), with the indicator of
the domain, and take the limit at almost every interior \(x\).

Under the limiting Gaussian of covariance \(I/2\), the two contractions have
means \((2|A|^2+|\tau|^2)/4\) and \(|A|^2/2\), by pairing the indices.
The contribution to the **mass defect** is therefore
\(|A|^2/32-|\tau|^2/64\), integrated against \(d\mu\).
Writing \(q=\sqrt\rho\), the exact symmetric identity for \(1-\int P\)
adds a Dirichlet term
\[
 \frac12\iint (q(x)-q(y))^2\,v(x)v(y)
       (h\sqrt\pi)^{-d}e^{-D_s/h^2}\,dV(x)dV(y).
\]
Its limit after division by \(h^2\) is \(\frac14\int|dq|_G^2dV\), by the
Lipschitz bound, a.e. differentiability and dominated convergence. The
remaining row is weighted by \(q(x)^2dV(x)=d\mu(x)\).

For the skew term use \(D_a=\int_0^1(2s-1) M(x+s(y-x))[y-x,y-x]\,ds\).
Thus \(V/h\) tends to
\[
 W_x(r)=\tfrac16(A(r,r,r)-\tfrac32\tau(r)).
 \tag{7}
\]
In this frame \(\mathbb E[W^2]=|A|^2/48\): of the 15 pairings of the
two cubics, six cross all three slots and nine have an internal contraction
on each side. The linear subtraction removes the nine. Therefore (5) subtracts
\(|A|^2/96\), giving exactly the two cubic-tensor terms of (1).

## 4. The moving edge of the row integral

Choose a \(C^2\) defining function \(F\) equal to inward signed Euclidean
distance near the boundary, positive inside. A smooth cutoff replaces the
distance by a positive constant deeper inside (`extend_depth`). Write
\[
 J_F=M^{-1}\nabla F,\quad D=(F^2+dF(J_F))^{1/2},\quad R=F/D,\quad
 N=-J_F/D. \tag{8}
\]
Here \(D\) denotes a positive depth denominator, distinct from the directed
cost in §2. The extended \(N\) has squared metric norm \(1-R^2\), so the
normal contribution to its covariant trace vanishes at the boundary. Thus
\(H_G=\operatorname{div}N+\tfrac12\,d\log\det M(N)\) there. This is the
definition in `Hessian.mean`; `Body.Gradient.cross_trace` identifies it with
the tangential trace. The chosen \(R\) allows an expansion at the surface
using only first derivatives of \(D\).

At \(x\) set \(s=R(x)/h\). In the rescaled chart \(\xi=w_x(y)/h\) let
\(U_{x,h}\) be the actual image of the closed source, and put
\(t(\xi)=R(y)/h\) on that image. Write \(z=n_x\cdot\xi\) with
\(n_x=-S_x^{-\top}\nabla F(x)/|S_x^{-\top}\nabla F(x)|\) near the
boundary. Let \(\gamma\) be the Gaussian of covariance \(I/2\). After
the bulk comparison of §3, the boundary quantity to be evaluated is
\[
 2\int \ell(s)\,d\mu(x)+\int e_{\rm chart}(x)\,d\mu(x),\qquad
 e_{\rm chart}(x)=1-m(s)\int_{U_{x,h}} m(t(\xi))\,d\gamma(\xi).
 \tag{9}
\]
The half-space row with \(t=s-z\) is exactly one. The two estimates used
to compare it with (9) are
\[
 |t-(s-z)|\le K h(s+|\xi|)^2\quad(\xi\in U_{x,h}),\qquad
 |e_{\rm chart}(x)|\le K' h e^{-c' s}. \tag{10}
\]
The first follows from the quadratic remainders for \(F,T\), the Lipschitz
bound for \(D\), and \(D-|S_x^{-\top}\nabla F(x)|=O(F(x)^2)\) near the
surface. Far inside one can choose any unit direction and enlarge \(K\).

For the second estimate, split the zero extension of \(m\) into a step of
height \(m(0)\) and the continuous extension by zero of \(m-m(0)\).
For the continuous part use the exponential bound on \(m'\) when both
arguments are large. The region \(|\xi|\gtrsim s\) has a Gaussian tail.
For the step, if an exterior point disagrees with the flat half-space,
stop the segment from \(0\) to \(\xi\) at its first exit. Its height
there is zero. The first estimate at that point bounds the disagreement
by the same strip \(|z-s|\le Kh(s+|\xi|)^2\) as in the interior case.
For \(hs\) small, separate the far tail \(|\xi|\gtrsim 1/h\); in the
remaining strip the normal width is bounded by
\(O(h(s^2+|\xi_T|^2))\), where \(\xi_T=\xi-zn_x\). For \(hs\) bounded
below, the ball contained in the image and the decay of \(m-1\) give the
deep-interior bound. These estimates yield `Frame.chart_decay`.

To compute the limit, use coordinates \(z=s+hq\) in the strip. The
stopped point tends to the same limiting point as \(\xi\) for fixed
positive limiting \(s\). The scaled height expansion of §8 therefore
decides membership except on the null set \(q=-B_s(\xi)\)
(`Slice.Approach.side`). The signed step difference integrates in \(q\)
to \(B_s(\xi)\); multiplying by \(m(0)\) gives the jump term in §8.
The associated half-line moments and the cancellation of the normal
part of this quadratic correction are evaluated in §9.

## 5. Feasibility at the correct precision

Here are two constructions avoiding any spectral hypothesis on the unfrozen
kernel. Let \(e(x)=1-\int P(x,y)d\mu(y)\). The estimates in §§3–4 give
\(\|e\|_\infty=O(h)\) and \(\|e\|_2=o(h)\): the additional row factor
\(q(y)/q(x)-1\) is \(O(h|r|)\); divided by \(h\) its integral tends to
zero at each differentiability point in the interior by oddness.

Take a nonnegative continuous averaging kernel \(k(x,y)\) supported where
\(|x-y|\le h\) with row one and \(k\le Ch^{-d}\), by normalizing
\((1-|x-y|/h)_+\); interior cones and the positive density provide the
denominator bound. Set
\[
 R_e(x,y)=e(x)k(x,y)+e(y)k(y,x)-\int e(z)k(z,x)k(z,y)\,d\mu(z).
 \tag{11}
\]
It is symmetric and has row \(e\) by Fubini. Its support lies within \(2h\)
of the diagonal where \(P\ge ch^{-d}\). The column integrals of \(k\) are
bounded. Thus \(|R_e/P|\le C\|e\|_\infty\) and
\(\int R_e^2/P\le C\|e\|_2^2\). For the third summand square by weighted
Cauchy–Schwarz with weight \(k(z,x)k(z,y)\), whose integral in \(z\) is
\(\le Ch^{-d}\); then integrate in \(x,y\) using the row identities.

To correct the skew, fix an approximation tolerance and work in original
affine coordinates \(r=(y-x)/h\). The desired first order density is
\[
 F(x,r)=-f(x)\sqrt{\det M_x}\,\pi^{-d/2}
 e^{-M_x[r,r]}\left(A_x[r,r,r]-\tfrac32\tau_x(r)\right)/6
\]
relative to \(dx\,dy\), with the factor \(h^{1-d}\) suppressed. Approximate
it in squared norm with weight \(e^{M_x[r,r]}\,dx\,dr\) by finite sums of
\[
 c\,\eta(x)^2\left[(B u\cdot r)^3-
     \tfrac32 B[u,u](Bu\cdot r)\right] e^{-B[r,r]} .
 \tag{12}
\]
Here are the details of the localization used by `Model.approximate_skew`.
Let \(K\) be a Lipschitz constant for \(M\) and \(c\) the lower ellipticity
constant. For \(0<\delta\le1\) cover the closure by finitely many balls of
radius \(a/2\) with centres \(z_i\) in the closure, where
\(a=\delta c/(2(K+1))\). Choose bumps \(\beta_i=1\) on those balls,
supported in the corresponding closed balls of radius \(a\). Take a \(C^1\)
function \(u_0\) nonzero precisely on the open source and set
\[
 \eta_i=\frac{u_0\beta_i}{(a+\sum_j u_0^2\beta_j^2)^{1/2}} .
\]
Their squared sum lies between \(u_0^2/(a+u_0^2)\) and one, and hence
tends to one in the interior (`Mesh.exists_of_compact`, `Mesh.avg_limit`).
At \(z_i\) use \(B_i=(1+\delta)M_{z_i}\). If \(x,y\) are in the same
closed ball and in the body, then their chord is there as well and
\(B_i-\overline M_{xy}\ge\delta cI/2\), where the bar denotes a chord
average. This is `Frame.form_gap`. Cubes of linear forms span symmetric
cubics by polarization. Contracting their last two indices with the inverse
form yields the linear subtraction in (12). At \(\delta=0\) the frozen
polynomial equals the Wick cubic (7) times its density factor. Continuity
at each interior point and an integrable Gaussian envelope for the
weighted squared error give the approximation (`Frame.error_limit`).

For each atom take **minus** the mixed derivative in directions \(u,u\) of
\[
 c\,h^{3-d}\eta(x)\eta(y)\psi((y-x)/h),\qquad
 \psi(r)=(Bu\cdot r)e^{-B[r,r]}/4 .
\]
The second derivative of \(\psi\) along \(u\) is the polynomial-Gaussian
factor in (12). The signed density is antisymmetric and both margins vanish
exactly by integration by parts: each is the integral of a directional
derivative of a compactly supported function, and the cutoffs and their
derivatives vanish off the closed body. After division by \(h^{1-d}\) it tends to
(12); its magnitude is bounded by \(C(1+|r|^3)e^{-B[r,r]}\). Whenever
the two cutoffs or their derivatives contribute, the chord bound above
applies. Divide the sum by \(f(x)f(y)\) to get \(J_h\) relative to
\(d\mu^2\). Then \(\|J_h/P\|_\infty=O_{\rm approx}(h)\). Moreover
\[
 h^{-2}\int P(J_h/P+V)^2\,d\mu^2
 \longrightarrow \int \frac{|F_{\rm approx}-F|^2}
 {f(x)\sqrt{\det M_x}\,\pi^{-d/2}e^{-M_x[r,r]}}\,dx\,dr .
\]
This follows directly by scaling \(y=x+hr\), with domination from the
strict Gaussian margin for \(J_h\), and the polynomial bound on \(V/h\).
The denominator differs from the norm weight above by a bounded multiplier
after inversion. Taking \(b=(R_e+J_h)/P\) gives an admissible positive
coupling for small \(h\). Divide (4) by \(h^2\), take a limsup at fixed
approximation, then send its tolerance to zero. In Lean `Frame.infimum_estimate`
bounds the error after division by \(h^2\) by an arbitrary tolerance plus
a fixed multiple of \(\|e\|_2^2/h^2\); `Frame.infimum_limit` takes the
limit. This proves the \(o(h^2)\) gap for (3) at the required scale.

**Measure and cost conventions.** `all_cost` compares the finite-entropy
infimum with the extended nonnegative infimum over every probability coupling
for \(\varepsilon>0\). The product plan has zero KL and the supports are compact.
At \(\varepsilon=0\), `all_transport` uses every coupling, including singular
ones. `open_costs` proves integrability of the squared distance for each of
these couplings and finiteness of both infima. In particular,
`open_cost_eq_lintegral` identifies the project's cost with
\[
 \inf_{\gamma\in\Pi(\mu,\nu)}
 \left\{\int^{+}|x-y|^2\,d\gamma+
            \varepsilon\,\mathrm{KL}(\gamma\mid\mu\otimes\nu)\right\}
\]
for \(\varepsilon\ge0\), where the integral is the nonnegative Lebesgue
integral and \(0\cdot\infty=0\). The identity applies to all three pairs
of marginals. `bias_eq_euclidean` returns the exact
`SinkhornBoundary.euclideanBias` used in the final statements.

## 6. Checks

* Constant \(M\): the isometry \(x\mapsto M^{1/2}x\) sends \(\rho\,dV\)
  to the pushed density times ordinary volume. Both cubic terms vanish.
  Normals, curvature and normal derivatives in (1) transform isometrically;
  (2) becomes precisely the [affine difference, lines 607–630](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L607).
  `affine_formula` proves the equality with the manuscript's \(P\) and
  \(B\) for a convex source and a \(C^2\) representative of the density.
  It uses the separable cost identity, an actual positive square root, and
  uniqueness of the coefficients. This check does not extend the present
  theorem to nonconvex affine sources or give the \(O(h^5)\) remainder of
  the affine proposition.
* In dimension one write \(x=X(s),\,y=Y(s)\) for the quantiles and
  \(u=1/X',\,v=1/Y'\). Then \(M=u/v,\ \rho=\sqrt{uv}=w,\ dV=ds/w\),
  \(|A|^2=|\tau|^2=w^2(u'/u-v'/v)^2\). The cross bulk per \(ds\) is
  \(w'^2/16+w^2(u'/u-v'/v)^2/192\). Subtracting \((u'^2+v'^2)/32\) gives
  \[
    \tfrac1{16}\left[\left(\tfrac v{3u}-\tfrac12\right)u'^2+
      \left(\tfrac u{3v}-\tfrac12\right)v'^2+\tfrac13u'v'\right]
  \]
  as in [lines 123–129](../SinkhornBoundary/manuscript/boundary_manuscript.tex#L123).
  Curvature vanishes and the normal term reduces to
  \(-C_1(u-v)\partial_{\rm in}(u-v)\) at each end.
  `Interval.open_agreement` proves equality of the two coefficients with
  `-C * endpointA` and `coefficientB` whenever the same laws have the
  manuscript's shifted interval and quantile representations. It applies
  `epsilon_unique` to two expansions of the same infimum.
* Interchanging the marginals preserves the infimum: swap the coordinates
  of every coupling and apply KL data processing in both directions.
  `coefficient_reciprocity` deduces equality of both coefficients and of
  the full cross expressions when the hypotheses are available in both
  directions. Only the forward hypotheses are needed for the expansion.

## 7. Why the original regularity does not give a class-wide limit

Take the open unit ball \(U\) in any \(d\ge 2\) and use its closure for
the density traces. The transport is
\[
 \Phi(x)=\tfrac3{16}|x|^2+\tfrac5{32}|x|^4,\qquad
 T(x)=(\tfrac38+\tfrac58|x|^2)x.
\]
The radial derivative is \(3/8+15|x|^2/8\); the tangential eigenvalue
is \(3/8+5|x|^2/8\). The map fixes the sphere pointwise, maps \(U\)
onto itself and has a \(C^2\) inverse. In particular the outward normal
stretch is \(9/4\). Put \(t=1-|x|\) on \(U\), and set
\[
 r_\alpha(x)=1+\alpha t\sin(\log(1+|\log t|)),\qquad Z_\alpha=\int_U r_\alpha\,dx,
 \qquad f_\alpha=r_\alpha/Z_\alpha,\quad
 g_\alpha(Tx)=f_\alpha(x)/\det DT(x).
\]
The oscillatory summand is defined to be zero at \(t=0\); the measures
assign zero mass to the complement of \(U\). The two choices of \(\alpha\)
are \(0\) (`flat`) and \(1/2\) (`wave`). On the closed ball the raw
densities lie in \([1/2,3/2]\) and are Lipschitz. The bound follows from
the Lipschitz constant 2 of \(t\sin(\log(1+|\log t|))\) on the ray.
The determinant factor and change of variables preserve strict positivity
and Lipschitz regularity on the support.

For \(h_n=\exp(1-\exp(2\pi n+\theta))\), each fixed \(b>0\) satisfies
\(\sin(\log(1+|\log(h_n b)|))\to\sin\theta\).
Write \(\Delta_\alpha(\varepsilon)=S_\varepsilon-W_2^2\) for each pair.
Compare \(Z_{1/2}\Delta_{1/2}\) and \(Z_0\Delta_0\). In the common
source coordinates the raw traces agree. The chart row error is identical
for each choice of density and bounded by \(Ch e^{-ct/h}\). Its integral
against the difference of the two raw densities is \(o(h^2)\) in centred
units. For the target self logarithm, replacing \(1-|T(x)|\) by \(9t/4\)
also costs \(o(h^2)\) in the difference: the depth error is \(O(t^2)\)
and the derivative of \(\ell\) decays exponentially. Thus the remaining
three logarithms use depths \(3t/2,t,9t/4\). Changing variables to
\(t=bhs\) contributes \(b^2\) in the oscillatory term. The signed sum is
\((2/3)^2-1/2-(4/9)^2/2=-25/162\). The resulting statement
(`Radial.contrast_phase`) is
\[
 \lim_n\frac{Z_{1/2}\Delta_{1/2}(h_n^2)-Z_0\Delta_0(h_n^2)}{h_n^4}
 =B_{\rm fixed}-\tfrac{25}{162}|\partial U| C_1\sin\theta .
\]
Here \(B_{\rm fixed}\) is the difference of the two weighted bulk terms.
The phases \(\pi/2,-\pi/2\) differ since \(C_1>1/32\). Subtracting
any \(A/h\) cannot give a finite limit: multiplying the difference by
\(h_n\) first forces \(A=0\). The constant control admits a two-term
expansion by the positive theorem of §1 (`Radial.control_limit`).
Hence for the **specified** pair \(\alpha=1/2\),
for every \(A\in\mathbb R\),
\[
 \frac{\Delta_{1/2}(\varepsilon)-A\varepsilon^{3/2}}{\varepsilon^2}
\]
has no finite limit. `Radial.lipschitz_obstruction` combines the hypotheses,
non-affinity, strict negativity of the surface term, the \(O(\varepsilon^2)\)
bound of Theorem 1.2 and failure of every constant two-term expansion.

The remainder can be described at **all scales**. Put
\(\chi(t)=\sin(\log(1+|\log t|))\) and let \(B_0\) be (2) for the
constant control. The radial normal gives \(M^{-1}n=4n/9\) and the
surface bracket is \(1/9\). With \(S_d=d|U|=|\partial U|\),
\[
 L_\alpha=-\frac{C S_d}{9Z_\alpha},\quad
 b_*=\frac{B_{\rm fixed}+Z_0B_0}{Z_{1/2}},\quad
 a_*=\frac{25 S_d C_1}{162 Z_{1/2}}>0 .
\]
For every fixed \(b>0\), \(\chi(hb)-\chi(h)\to0\). Along any sequence
one can pass to a subsequence on which the latter phase converges and
apply the radial dominated convergence calculation. This yields
\[
 \frac{\Delta_{1/2}(\varepsilon)-L_{1/2}\varepsilon^{3/2}}{\varepsilon^2}
 = b_*-a_*\chi(\sqrt\varepsilon)+o(1).
\]
`Radial.ball_area`, `leading_value`, `amplitude_eq`, `wave_drift` and
`wave_cluster` prove these identities and the exact interval of subsequential
limits \([b_*-a_*,b_*+a_*]\). The result is compatible with the error
bound in Theorem 1.2. The same construction works in dimension one for
Lipschitz data, outside the \(C^2\) interval theorem.

## 8. Explicit formula in the coordinates used by Lean

For the centred cross cost choose a point \(c\) in the interior of the
convex label domain \(U=\overline\Omega\), a regular defining function
\(F\) positive inside, and set
\[
 D=\sqrt{F^2+dF\,M^{-1}dF^\top},\qquad R=F/D.
\]
For each unit direction \(\theta\), let \(p=c+r(\theta)\theta\) be the
boundary point, \(v=c-p\), and \(X(t)=p+tv\). The radius is the reciprocal
of the gauge of \(U-c\) at \(\theta\). Lebesgue measure in these coordinates
is \(r^d(1-t)^{d-1}\,dt\,d\theta\), \(0<t<1\); \(d\theta\) has total
mass \(d|B_1|\). Define, at \(p\),
\[
 a=\frac{dF(v)}D,\qquad b=\frac{D^2F[v,v]/2-a\,dD(v)}D,\qquad
 j_1=df(v)-(d-1)f .
\]
Here \(D^2F\) denotes the ordinary Hessian of \(F\). Convexity and
regularity give \(a>0\). Indeed \(dF(y-p)\ge0\) for each interior \(y\);
equality for \(y=c\) would force \(dF=0\) by varying \(c\) in a ball.
Uniformly in direction, \(R(X(t))\ge c_0t\) and
\(|R(X(t))-at|\le C_0t^2\). Pointwise the quadratic coefficient is \(b\).
These results use one derivative of \(D\).

Let \(S^\top S=M\), \(n_*=-S^{-\top}dF^\top/D\) at \(p\).
For \(\xi\in\mathbb R^d\), put \(w=S^{-1}\xi,\ z=n_*\cdot\xi\) and
\[
 B_s(\xi)=
 -\frac{D^2F[w,w]}{2D}
 -\frac14 n_*\cdot S^{-\top}D^2T[w,w]
 +\frac{dD(w)}D(s-z).
\]
Specifically, when \(x_h\to p\), \(s_h=R(x_h)/h\to s>0\) and
\(\xi_h=w_{x_h}(y_h)/h\to\xi\) with \(x_h,y_h\in U\), the expansion is
\[
 \frac{s_h-n_{x_h}\cdot\xi_h-R(y_h)/h}{h}\longrightarrow B_s(\xi).
\]
Indeed \((y_h-x_h)/h\to w\). In the Taylor expansion of \(F(y_h)\), write
\(S_{x_h}(y_h-x_h)=h\xi_h-k_{x_h}(y_h)\), with \(k\) from §3.
The second-order term in \(F\) gives the first summand of \(B_s\),
the correction \(k/h^2\) gives the second, and expanding the denominator
at \(x_h\) gives the third (`Model.Defining.inner_height`).
For \(\Xi\) of density \(\pi^{-d/2}e^{-|\xi|^2}\), write
\(Z=n_*\cdot\Xi,\ \Xi_T=\Xi-Zn_*\), and set
\[
 \mathcal V(s)=m(s)\left[
 \mathbb E\big[{\bf1}_{Z<s}B_s(\Xi)m'(s-Z)\big]+
 m(0)\,\frac{e^{-s^2}}{\sqrt\pi}\,
 \mathbb E B_s(\Xi_T+s n_*)\right].
\]
The second expectation records the jump at the moving edge of the
truncated profile. It is essential even for constant density.
`Model.Defining.residual_limit` obtains this expression by second-order
Taylor expansion of \(F,T\) at a moving base point, first-order expansion
of \(D\), and stopping exterior rays at the edge of the midpoint image.
The moving unit normal uses \(-S_x^{-\top}dF_x^\top/\|S_x^{-\top}dF_x^\top\|\);
its normalization differs from division by \(D(x)\) by \(O(F(x)^2)\).

The coefficient of \(h\) in the centred cost is
\(L=2C\int r^d f/a\,d\theta\). The coefficient of \(h^2\) is the
bulk integral in (1) plus
\[
 \int r^d\int_0^\infty
 \left[2j_1 t\,\ell(at)+2 f b t^2\ell'(at)+f\,\mathcal V(at)\right]
 \,dt\,d\theta . \tag{13}
\]
All unlabelled coefficients in the brackets are evaluated at \(p\).
`Cone.correction` implements these three summands; `SinkhornBoundary.flux`
is \(-\ell'\) on the positive ray.
The difference quotient is bounded by a sum of multiples of
\((1+t+t^2)e^{-c_1t}\) for a positive \(c_1\), also beyond the centre
where \(ht\ge1\) and \(1/h\le t\). This permits both integrations in the
limit. `Model.Defining.independent` proves independence of the centre,
defining function and frame by uniqueness of the two coefficients.
The divergence subtracts half of each self coefficient for both orders.
No unknown scaling factor, asymptotic residual or cost occurs in (13).

## 9. Reduction of (13) to the curvature form

Write \(P(u,w)=(-D^2F[u,w]+dF(\Gamma(u,w)))/(2D)\).
Differentiating \(D^2=F^2+|dF|_G^2\) at the surface gives
\(dD(w)/D=2P(N,w)\). On tangent vectors \(2P=\mathrm{II}_G\).
With \(w=w_T+zN\) and \(p_0=P(N,N)\) one obtains
\[
 B_s(\xi)=P(w_T,w_T)+2sP(N,w_T)+p_0(2sz-z^2).
\]
The mixed term is odd in the tangential Gaussian; the first term has
mean \(H_G/4\). Write \(K(z)=e^{-z^2}/\sqrt\pi\) and let \(dm_+\)
include the atom \(m(0)\delta_0\). Since \(K*m_+=1/m\) on the ray,
the tangential contribution to \(\int_0^\infty\mathcal V(s)\,ds\) is
\(-H_G\int\ell'/4=H_G/8\). For the last term use \(2sz-z^2=s^2-u^2\)
with \(u=s-z\). Its scalar multiplier integrates to
\[
 \int_0^\infty m(s)\int_{[0,\infty)}K(s-u)(s^2-u^2)\,dm_+(u)\,ds
 =-2\int_0^\infty s^2\ell'(s)\,ds=4C_1 .
\]
Indeed the \(s^2\) term differentiates the convolution and the \(u^2\)
term uses the convolution itself after interchanging the integrals.
The exponential derivative bound and the Gaussian second moment give
absolute integrability of each term, including the atom.

Combining the row moments with \(\int_0^\infty s^2\ell'(s)\,ds=-2C_1\)
gives the following value for the inner integral in (13) (`Cone.evaluate`):
\[
 2C_1\left(\frac{j_1}{a^2}-\frac{2fb}{a^3}\right)
 +\frac f a\left(\frac{H_G}{8}+4C_1p_0\right). \tag{14}
\]
We now reduce this expression using ordinary Euclidean divergence on
the source. This avoids differentiating a change of boundary coordinates.
Write \(v(x)=c-x\), \(l=dF(v)\), \(J_F=G^{-1}\nabla F\),
\(\omega=\log\sqrt{\det G}\). For \(D,R,N\) as in (8), define
\[
 V=f\,\frac{l}{l^2+F^2}\left[(D^2-F^2)v-lJ_F\right].
\]
Since \(dF(J_F)=D^2-F^2\), \(dF(V)=0\) throughout the body. The denominator
is positive: \(F>0\) inside, \(l>0\) on the boundary. At the boundary the
factor \(l/(l^2+F^2)\) has the value and differential of \(1/l\).
Using \(\operatorname{div}v=-d\) and \(dl(v)=D^2F[v,v]-l\) gives
\[
 \frac{j_1}{a^2}-\frac{2fb}{a^3}
   =\frac{\operatorname{div}V+\operatorname{div}(fJ_F)}{l}.
 \tag{15}
\]
This is `Body.DepthData.volume_jet`. To integrate the first term take a
smooth bump \(\beta\) compactly supported in \((0,1)\) with positive integral.
The interior field \(\beta(F/h)V\), extended by zero, is compactly supported
and \(C^1\). Its divergence integrates to zero. The derivative of the cutoff
vanishes in the product rule because \(dF(V)=0\). Divide by \(h\) and use
the thin-layer limit along the rays to obtain
\[
 \int r^d\frac{\operatorname{div}V(p)}{l(p)}\,d\theta=0.
\]
This is `Body.level_divergence`.
The remaining divergence can be computed using \(J_F=-DN\) and
\(dD(N)=2Dp_0\):
\[
 \operatorname{div}(fJ_F)
 =-D\big[df(N)+f\operatorname{div}N+2fp_0\big].
\]
Since \(D/l=1/a\), the last term cancels \(4C_1fp_0/a\) in (14).
With \(\rho=f e^{-\omega}\) and \(H_G=\operatorname{div}N+d\omega(N)\),
the other terms of (14), apart from the zero-integral divergence, are
\[
 \frac{D}{l}e^\omega
 \left[-2C_1d\rho(N)+\left(\tfrac18-2C_1\right)H_G\rho\right].
\]
Finally \(r^d |\nabla F|\,d\theta/l=dS\). `Body.area_measure` proves
this by testing a thin layer first on rays and then in Euclidean normal
coordinates. `Tube.area_eq` identifies the latter area with the normalized
Euclidean Hausdorff measure `SinkhornBoundary.surfaceMeasure`. Multiplying
by \(D e^\omega/|\nabla F|\) gives \(dS_G\) and proves the boundary term
in (1). These steps are `Body.DepthData.wall_point`, `boundary_integral`,
`Body.Gradient.cross_surface` and `open_wall`.

**The target self cost.** The argument uses the same convex set of source
labels. The displacement in the target Gaussian is \((T(y)-T(x))/h\)
and the target volume density on the labels is \(\det M\). The metric
on the labels is \(M^\top M=M^2\), the relative density is
\(f/\det M=g\circ T\), and the connection on constant vectors is
\(M^{-1}D^2T\). The change to the actual target displacement is exact.
There is no chord correction or skew term for this self cost. The odd
and even moments give the target Fisher term, and the row repair still
uses small balls in the source. The lower Lipschitz bound for \(T\)
supplies the integrable Gaussian envelope. The stopping argument in §4
works on the actual image.

For the boundary calculation replace \(G\) by \(M^2\) in (8) and use
the target connection above in \(P\). The image of the resulting unit
normal under \(M\) is \(n_\Lambda(Tx)\), and the traced shape equals
\(H_\Lambda(Tx)\). To see why the trace is independent of the chosen
extension, the difference of the two normal fields in target coordinates
vanishes on the boundary. Its derivative annihilates the tangent plane,
and its normal component in the normal direction vanishes by first-order
normalization. Thus its trace is zero (`image_curvature`). The area
multiplier is \(\det M\,|M^{-1}n|\) (`target_integral`).
`target_fisher` and `target_wall` then give \(\mathcal B(I,g)\) on
\(\Lambda\) itself. The three leading measures in source coordinates are
\(f\sigma\,dS,\ f\,dS,\ f|M^{-1}n|\,dS\); subtraction yields \(L_\partial\).

## 10. When the first coefficient vanishes

By `SinkhornBoundary.GradientMap.surface_cancellation`,
\(L_\partial=0\) exactly when \(Mn=n\) at every source boundary point.
This also removes the entire boundary part of (2). To prove it, let
\[
 J_i=M^{-i}\nabla F,\quad D_i^2=F^2+dF(J_i),\quad
 N_i=-J_i/D_i,\quad \omega_i=\tfrac i2\log\det M
 \qquad(i=0,1,2).
\]
The indices refer to the source self, cross and target self terms.
At the boundary all \(D_i\) equal \(|\nabla F|\), and all \(N_i=n\).
Symmetry of \(M^{-1}\) gives
\[
 dF(J_0+J_2-2J_1)=D_0^2+D_2^2-2D_1^2=|J_1-J_0|^2.
\]
The right side vanishes to first order. Consequently \(dD_0+dD_2=2dD_1\).
The field \(J_0+J_2-2J_1\) vanishes on the entire surface. Its derivative
therefore kills all tangential vectors; differentiating the first equality
in the normal direction shows that the normal diagonal entry is zero as
well. Taking traces in \(J_i=-D_iN_i\) gives
\(\operatorname{div}N_0+\operatorname{div}N_2=2\operatorname{div}N_1\).
The same identity holds for \(H_i=\operatorname{div}N_i+d\omega_i(N_i)\).

Each boundary density relative to source \(dS\) now has the form
\[
 -2C_1\big[df(n)+f\operatorname{div}N_i\big]+\tfrac18 H_i f .
\]
Its second difference is zero pointwise. `boundary_cancellation` transfers
the integrated equality back to the two original domains. In particular
`matched_limit` gives
\[
 \lim_{\varepsilon\downarrow0}\frac{S_\varepsilon-W_2^2}{\varepsilon^2}
  =\int_\Omega f\left(\frac{|d\log\rho|_G^2}{16}
    +\frac{|A|_G^2}{48}-\frac{|\tau|_G^2}{64}\right)dx
   -\frac1{32}\int_\Omega\frac{|df|^2}{f}\,dx
   -\frac1{32}\int_\Lambda\frac{|dg|^2}{g}\,dy .
\]
This identity places no sign restriction on the remaining interior expression.

## 11. The full cluster set at the original regularity

Return to the assumptions of Theorem 1.2, including the original Lipschitz
bounds. Write \(W=W_2^2(\mu,\nu)\), \(a=L_\partial\),
\(D(t)=S_t-W\), and
\[
  q(t)=\frac{D(t)-a t^{3/2}}{t^2},\qquad t>0 .
\]
`SinkhornBoundary.surface_expansion` bounds \(q\) near zero. For any of the three
regularized costs \(F\), comparison of each coupling's objective gives
\[
  F(s)\le F(t)\le(t/s)F(s)\qquad(0<s\le t).
\]
The comparison holds for the extended nonnegative infima, including plans
of infinite entropy. Finiteness follows from the independent coupling and
bounded supports. Thus \(q\) is continuous on the positive ray. Both its
lower and upper limits at zero are attained along sequences, and every
strictly intermediate value is attained on every interval \((0,\delta)\).
The cluster set is exactly the nonempty compact interval
\([\liminf q,\limsup q]\). Subtracting a different leading term \(a't^{3/2}\)
adds \((a-a')/\sqrt t\), excluding even a finite subsequential limit.
The interval is a singleton precisely when a constant second coefficient
exists (`lipschitz_cluster_interval`, `lipschitz_cluster_with_lead`,
`lipschitz_singleton_iff`).

The fixed mesh \(s_n=(n+1)^{-1/4}\), \(n\ge0\), preserves all these limits.
Indeed for \(k=\lfloor t^{-4}\rfloor\), \(s=s_k\le t\) and
\(1\le(t/s)^2\le1+t^4\). For each cost above,
\[
  0\le F(s)/s^2-F(t)/t^2\le F(s)t^2\le F(1)t^2 .
\]
The same estimate applies to \(W\) viewed as a constant and to \(t^{3/2}\)
with unit upper bound at 1. The latter uses \((t/s)^{3/2}\le(t/s)^2\).
Combining the estimates gives
\(|q(s_k)-q(t)|\le C_{\rm mesh}t^2\), with `sampleConstant` equal to
the cross cost at 1 plus half each self cost at 1, \(W\), and \(|a|\).
Rounding any sequence and thinning its indices to a strictly increasing
subsequence proves `sample_cluster_iff`. The same bound gives
`sample_tendsto_iff` for the full one-sided limit.

## 12. A finite number of kernel normalizations

First take a compact metric probability space \((X,\lambda)\), with the
second countability and Borel conventions of `Iteration`, a continuous
cost \(0\le c\le A\), \(t>0\), and \(R=A/t\). For a continuous column
potential \(v\), put
\[
 u(x)=-\log\int e^{v(y)-c(x,y)/t}\,d\lambda(y),\qquad
 v^+(y)=-\log\int e^{u(x)-c(x,y)/t}\,d\lambda(x).
\]
Use \(\sigma(v)=\int u\,d\lambda+\int v\,d\lambda\),
\(P=e^{u+v-c/t}\), \(r(y)=\int P(x,y)\,d\lambda(x)=e^{v(y)-v^+(y)}\),
and \(d(v)=\int|1-r|\,d\lambda\). The rows of \(P\) have mass one.
Both \(u\) and \(v^+\) oscillate by at most \(R\) by comparing integrands.
Let \(F\) be the entropy-regularized cost with both marginals \(\lambda\).
Then
\[
 \begin{aligned}
 d(v)^2&\le4\{\sigma(v^+)-\sigma(v)\},\\
 0\le F/t-\sigma(v)&\le 2R\,d(v)
       \qquad(\operatorname{osc} v\le R).
 \end{aligned}
\]
For the first bound integrate
\[
 z|1-e^s|\le e^s-1-s+\tfrac12 z^2(1+e^s)
\]
with \(s=\log r\), \(z=d(v)/2\), using \(\int r=1\). This bounds the
gain from the column normalization. The next row normalization also has
nonnegative gain. The inequality \(\sigma(v)\le F/t\) follows from the
entropy dual bound. The tangent inequality obtained by integrating
\(e^z\ge1+z\) against a normalized row gives
\(\sigma(w)-\sigma(v)\le\int(w-v)(1-r)\,d\lambda\).
Subtract a constant from \(w-v\) and bound the integral by \(2R\,d(v)\)
when both oscillations are at most \(R\).

To compare this tangent bound to the infimum, take continuous potentials
arbitrarily close to the supremum of the scores. The first inequality
forces their defects to be arbitrarily small. For one such potential
form \(Q=P/r\), with exact columns, and
\(e(x)=1-\int Q(x,y)\,d\lambda(y)\).
Since \(e^{-2R}\le Q\le e^{2R}\), we have
\(|e(x)|\le e^{2R}d(v)\). For any sufficiently small \(\delta>0\)
make this bound at most \(\delta<e^{-2R}\). Then \(Q+e(x)\) is positive
and has both marginals exactly: \(\int e=0\). The pointwise entropy
gap relative to \(Q\) is at most \(e(x)^2/Q\le\delta\), by
\(\log z\le z-1\). The corrected plan gives \(F/t\le\sigma(v^+)+\delta\).
Applying the tangent bound at the potential being tested with those
near-optimal \(v^+\) and letting \(\delta\downarrow0\) proves the second
bound. This argument is at fixed \(t\); the exponential factors do not
enter the iteration count.

Start at \(v_0=0\) and use \(v_{n+1}=v_n^+\). The nonnegative errors
\(x_n=F/t-\sigma(v_n)\) satisfy
\(x_n^2\le16R^2(x_n-x_{n+1})\). Induction gives \(nx_n\le16R^2\)
also at \(R=0\) (`Iteration.Box.rate`). With \(N(t)=\lceil t^{-4}\rceil\),
\[
 0\le F-t\sigma(v_{N(t)})\le16A^2 t^3 .
\]
For the two actual laws, use \(\nu\) in the row integral and \(\mu\)
in the column integral, with the original squared distance. Evaluate the
score with these marginals, including one final row normalization.
`Iteration.value_map` pulls these iterates back to the common compact
source via \(x\mapsto x\) and \(y\mapsto T(y)\); injectivity also preserves
the full transport infimum and its entropy (`SinkhornBoundary.embedding_cost`). The
algorithm itself takes only the two measures. Subtract half of each self
value. With \(K=\overline U\cup\overline V\) and \(d_K=\operatorname{diam}K\),
the resulting \(J_0(t)\), `Iteration.raw`, satisfies
\[
 |S_t-J_0(t)|\le16d_K^4 t^3 .
\]
Here the three cost errors are one-sided and bounded by the same constant.

There is also a version using the given potential. Pull the cross cost
back and remove its separable part with `SinkhornBoundary.GradientMap.reduction`. The
directed cost is bounded by \(L\operatorname{diam}(\overline U)^2\).
`kernel_error` bounds the error of `kernelBias` as an approximation of
\(D(t)\) by `budget` times \(t^3\). For this version two scales suffice:
with \(J=\texttt{kernelBias}\), \((t^3J(t)-J(t^3))/t^5=q(t)+O(t)\).
The fixed-ratio expression \((J(4t)-8J(t))/(8t^2)\) converges to \(b\)
exactly when \(q(t)\to b\) (`fixed_ratio_criterion`).

## 13. Replacing every integral by a finite sum

For each \(t>0\), choose a finite-valued measurable map \(P_t\) with
\[
  P_t(K)\subset K,\qquad
  \sup_{x\in K}|P_t(x)-x|\le \rho_t=\frac{t^3}{4N(t)+1}.
\]
`Grid.admissible_exists` proves existence of such a family using finite
ball covers, measurable successive assignments and choice across scales.
Nested partitions are unnecessary.
Use the same representatives for both laws, with their respective weights.
Replace every integral, including the final score integrals, by
\[
 \sum_{y\in\operatorname{range} P_t}\lambda(P_t^{-1}\{y\})\,k(y)
   =\int k(P_t(x))\,d\lambda(x).
\]
The squared cost changes by at most \(\delta=4d_K\rho_t\). A logarithmic
normalization increases the uniform potential discrepancy by at most
\(\delta/t\): compare the two positive integrands by multiplicative
upper and lower bounds, integrate, then take logarithms. Thus the error
of a single value after \(N\) rounds is at most \((4N+1)\delta\).
Combining the three values and §12 gives, for \(J(t)=\texttt{Grid.sums}\),
\[
 \boxed{\quad|S_t-J(t)|\le(16d_K^4+8d_K)t^3,\qquad t>0.\quad}
\]
`Grid.error` holds for **every** admissible choice. The data used by
each sum are exact masses and pairwise distances of representatives.
Computing these masses for arbitrary input densities, finite precision
arithmetic, and statistical estimation from samples are separate issues.

## 14. Two discrete formulas with different uses

Take any \(J\) with \(|S_t-J(t)|\le Ht^3\), for example `Iteration.raw` from §12
or `Grid.sums` from §13. Write \(r(t)=(J(t)-W-a t^{3/2})/t^2\); then
\(|r(t)-q(t)|\le Ht\). The residual \(r\) is used in the proof. To evaluate
\(Z_n,W_J,A_J,B_J\) from the two laws or their cell sums one needs none of
\(W,T,D^2\Phi\) or the boundary coefficients.

**Testing convergence.** For \(s=s_n\) put
\[
 Z_n=\frac{J(s)-9J(s/4)+8J(s/16)}{120(s/16)^2}.
\]
The weights cancel both \(W\) and \(a\). Let \(j(n)=256n+255\), so
\(s_{j(n)}=s_n/4\). With \(r_n=r(s_n)\) we have
\[
 15Z_n=32r_n-18r_{j(n)}+r_{j(j(n))}.
\]
If \(r_n\to b\) then \(Z_n\to b\). Conversely, suppose
\(|Z_n-b|\le\eta\) for \(n\ge m\). Since \((r_n)\) is bounded and \(j(n)\ge n\),
the tail supremum \(R_m=\sup_{n\ge m}|r_n-b|\) is finite and satisfies
\(32R_m\le15\eta+19R_m\). Thus \(Z_n\to b\) forces \(r_n\to b\).
Section 11 now gives \(q(t)\to b\). In particular, existence of a
constant second coefficient is equivalent to the Cauchy condition for
\((Z_n)\) (`Grid.cauchy_iff`); its value is then \(\lim_n Z_n\).
The iteration counts for the three scales, per cost, are exactly
\(n+1,\ 256(n+1),\ 65536(n+1)\). These counts omit the cost of each
finite sum. The Cauchy condition concerns the entire infinite sequence.

**Recovering the oscillations.** Define
\[
 W_J(t)=\frac{8J(t)-J(4t)}7,\qquad
 A_J(t)=\frac{J(4t)-J(t)}{7t^{3/2}},\qquad
 B_J(t)=\frac{J(t)-W_J(t^3)-A_J(t^3)t^{3/2}}{t^2}.
\]
Substitution gives \(W_J(t)-W=O(t^2)\) and \(A_J(t)-a=O(\sqrt t)\).
In `Grid.criterion` a prescribed pair \((a',b)\) gives a little-oh
expansion exactly when \(A_J(s_n)\to a'\) and \(Z_n\to b\).
The third formula uses more widely separated scales. Direct cancellation
gives
\[
 B_J(t)=r(t)+\frac t7\{(1-8t^3)r(t^3)+16(t^3-1)r(4t^3)\}=q(t)+O(t).
\]
Consequently
\[
 D(t)=a t^{3/2}+B_J(t)t^2+O(t^3)
\]
with a **scale-dependent** second term. Every finite cluster value of
\(q\) occurs along a subsequence \(B_J(s_{n_k})\) with strictly increasing indices
and conversely (`Grid.cluster`). The claim about the full cluster set
uses \(B_J\); only convergence equivalence is asserted for \(Z_n\).
On the smooth class, `Grid.geometric_limit` identifies the limit of
\(Z_n\) with (2). In §7's example, `Radial.wave_finite_sums` proves that
\((Z_n)\) fails the Cauchy condition and that \(B_J(s_n)\) has precisely
the cluster interval \([b_*-a_*,b_*+a_*]\).
