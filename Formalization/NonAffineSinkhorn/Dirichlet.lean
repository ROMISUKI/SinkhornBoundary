module

public import Formalization.NonAffineSinkhorn.Localization
public import Formalization.NonAffineSinkhorn.Transport
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Limit of the full nonlocal Dirichlet energy, including the true
half-line multiplier on each endpoint of an arbitrary chord. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function SinkhornBoundary
open scoped Topology NNReal RealInnerProductSpace
namespace NonAffineSinkhorn.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {T : E → E} {R q d : E → ℝ} {m : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}

def wgt (m : ℝ → ℝ) (R d : E → ℝ) (h : ℝ) (x : E) := d x * m (R x / h)

def gradKernel (T : E → E) (m : ℝ → ℝ) (R d q : E → ℝ) (h : ℝ) (x y : E) :=
  wgt m R d h x * wgt m R d h y * ((q y - q x)/h)^2 * exp (-symCost id T (x,y)/h^2)

def gradLimit (T : E → E) (d q : E → ℝ) (x r : E) :=
  d x ^ 2 * (fderiv ℝ q x r)^2 * exp (-⟪r, fderiv ℝ T x r⟫)

theorem sym_limit {x : E} (ht : DifferentiableAt ℝ T x) (r : E) :
    Tendsto (fun h : ℝ => symCost id T (x,x+h • r)/h^2) (𝓝[>] 0)
      (𝓝 ⟪r,fderiv ℝ T x r⟫) := by
  have hd := (ht.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  apply ((tendsto_const_nhds (x := r)).inner (𝕜 := ℝ) hd).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h₀ : h ≠ 0 := (show 0 < h from hh).ne'
  simp only [symCost, id_eq, sub_add_cancel_left, real_inner_smul_right,
    inner_neg_left, real_inner_smul_left, inner_sub_right]
  field_simp
  ring

theorem grad_limit {x : E} (ht : DifferentiableAt ℝ T x) (hm : IsProfile m)
    (hR : ContinuousAt R x) (hr : 0 < R x) (hd : ContinuousAt d x)
    (hq : DifferentiableAt ℝ q x) (r : E) :
    Tendsto (fun h : ℝ => gradKernel T m R d q h x (x+h • r)) (𝓝[>] 0)
      (𝓝 (gradLimit T d q x r)) := by
  have hw (a : E) : Tendsto (fun h : ℝ => wgt m R d h (x+h • a)) (𝓝[>] 0) (𝓝 (d x)) := by
    simpa only [Function.comp_def, mul_one, wgt] using
      (hd.tendsto.comp (move x a)).mul (profile_limit hm hR hr a)
  have hx : Tendsto (fun h : ℝ => wgt m R d h x) (𝓝[>] 0) (𝓝 (d x)) := by
    simpa using hw 0
  have hq' := (hq.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  simpa only [gradKernel, gradLimit, div_eq_inv_mul, smul_eq_mul, mul_neg, ← sq] using
    ((hx.mul (hw r)).mul (hq'.pow 2)).mul (sym_limit ht r).neg.rexp

theorem grad_bound (ht : ∀ x ∈ U, ∀ y ∈ U, c * ‖y-x‖^2 ≤ symCost id T (x,y))
    (hq : LipschitzOnWith K q U) {h B : ℝ} (hh : 0 < h)
    (hw : ∀ z ∈ U, |wgt m R d h z| ≤ B) {x : E} (hx : x ∈ U) (r : E) (hy : x+h • r ∈ U) :
    ‖gradKernel T m R d q h x (x+h • r)‖ ≤
      (B^2 * (K:ℝ)^2) * (‖r‖^2 * exp (-c*‖r‖^2)) := by
  have he : ‖x + h • r - x‖ = h * ‖r‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hv : -symCost id T (x,x+h • r)/h^2 ≤ -c*‖r‖^2 := by
    have hn := ht x hx _ hy
    rw [he] at hn
    rw [div_le_iff₀ (by positivity : 0 < h^2)]
    linarith only [hn]
  have hu : |(q (x+h • r)-q x)/h| ≤ K * ‖r‖ := by
    have hl := hq.dist_le_mul _ hy _ hx
    rw [Real.dist_eq, dist_eq_norm, he] at hl
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith only [hl]
  have hB := (abs_nonneg _).trans (hw x hx)
  rw [Real.norm_eq_abs, gradKernel, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (hw _ hx) (hw _ hy) (abs_nonneg _) hB)
    (pow_le_pow_left₀ (abs_nonneg _) hu 2) (by positivity) (by positivity))
    (exp_le_exp.mpr hv) (exp_pos _).le (by positivity)).trans_eq ?_
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem grad_pair_limit (hk : IsCompact U) (hc : Convex ℝ U)
    (hT : Measurable T) (ht : ∀ x ∈ interior U, DifferentiableAt ℝ T x)
    (hc₀ : 0 < c) (he : ∀ x ∈ U, ∀ y ∈ U, c * ‖y-x‖^2 ≤ symCost id T (x,y))
    (hm : IsProfile m) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hr : ∀ x ∈ interior U, 0 < R x) (hd : Continuous d)
    (hmq : Measurable q) (hq : LipschitzOnWith K q U) :
    Tendsto (fun h => (∫ x in U, ∫ y in U, gradKernel T m R d q h x y) / h^(finrank ℝ E))
      (𝓝[>] 0) (𝓝 (∫ x in U, ∫ r, gradLimit T d q x r)) := by
  obtain ⟨B,hB⟩ := hm.abs_bound
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  have hw (h : ℝ) (hh : 0 < h) (x : E) (hx : x ∈ U) : |wgt m R d h x| ≤ D*B := by
    have h₁ : |d x| ≤ D := hD x hx
    rw [wgt, abs_mul]
    exact mul_le_mul h₁ (hB _ (div_nonneg (hR₀ x) hh.le)) (abs_nonneg _)
      ((abs_nonneg _).trans h₁)
  apply pair_limit hk ((poly_two (E := E) hc₀).const_mul ((D*B)^2 * (K:ℝ)^2))
    (fun _ => by positivity)
  · intro h hh
    have hm' : Continuous (fun x => m (R x / h)) := hm.cont.comp_continuous
      (hR.div_const _) (fun x => div_nonneg (hR₀ x) hh.le)
    have hw' : Continuous (wgt m R d h) := hd.mul hm'
    unfold uncurry gradKernel symCost
    fun_prop
  · exact fun h hh _ hx => grad_bound he hq hh (hw h hh) hx
  · filter_upwards [interior_ae hk hc,
      ae_restrict_of_ae (hq.ae_differentiableWithinAt_of_mem_of_real (μ := volume))] with x hx hdq
    exact ⟨hx, grad_limit (ht x hx) hm hR.continuousAt (hr x hx) hd.continuousAt
      ((hdq (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx))⟩

def jac (S : E ≃L[ℝ] E) := |LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E)|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem jac_pos (S : E ≃L[ℝ] E) : 0 < jac S :=
  abs_pos.mpr (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero

theorem gaussian_change (S : E ≃L[ℝ] E) (F : E → ℝ) :
    (∫ r, F (S r)) = (jac S)⁻¹ * ∫ r, F r := by
  let e := S.toHomeomorph.toMeasurableEquiv
  have h : (volume : Measure E).map e = ENNReal.ofReal (jac S)⁻¹ • volume := by
    unfold jac
    rw [← abs_inv]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (LinearEquiv.isUnit_det' S.toLinearEquiv).ne_zero
  change (∫ r, F (e r)) = _
  rw [← integral_map_equiv, h, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (jac_pos S).le), smul_eq_mul]

def covector (S : E ≃L[ℝ] E) (l : E →L[ℝ] ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (l.comp S.symm.toContinuousLinearMap)

theorem grad_integral (x : E) (S : E ≃L[ℝ] E)
    (hS : ∀ r, ⟪r,fderiv ℝ T x r⟫ = ‖S r‖^2) (hd : d x = jac S) :
    (∫ r, gradLimit T d q x r) =
      d x * ‖covector S (fderiv ℝ q x)‖^2 * Gaussian.mass E / 2 := by
  let u := covector S (fderiv ℝ q x)
  have hu (r : E) : ⟪u,S r⟫ = fderiv ℝ q x r := by
    unfold u covector
    rw [InnerProductSpace.toDual_symm_apply]
    exact congrArg _ (S.symm_apply_apply r)
  have e (r : E) : gradLimit T d q x r = d x^2 * Gaussian.mon u u 2 0 (S r) := by
    simp only [gradLimit, hS, Gaussian.mon, hu, pow_zero, mul_one, mul_assoc]
  simp_rw [e]
  rw [integral_const_mul, gaussian_change]
  change d x^2 * ((jac S)⁻¹ * Gaussian.moment u u 2 0) = d x * ‖u‖^2 * Gaussian.mass E / 2
  rw [Gaussian.m20, real_inner_self_eq_norm_sq, hd]
  have := jac_pos S
  field_simp

theorem dirichlet_limit (hk : IsCompact U) (hc : Convex ℝ U)
    (hT : Measurable T) (ht : ∀ x ∈ interior U, DifferentiableAt ℝ T x)
    (hc₀ : 0 < c) (he : ∀ x ∈ U, ∀ y ∈ U, c * ‖y-x‖^2 ≤ symCost id T (x,y))
    (hm : IsProfile m) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hr : ∀ x ∈ interior U, 0 < R x) (hd : Continuous d)
    (hmq : Measurable q) (hq : LipschitzOnWith K q U)
    (S : E → E ≃L[ℝ] E) (hS : ∀ x ∈ interior U, ∀ r, ⟪r,fderiv ℝ T x r⟫ = ‖S x r‖^2)
    (hj : ∀ x ∈ interior U, d x = jac (S x)) :
    Tendsto (fun h => (∫ x in U, ∫ y in U, gradKernel T m R d q h x y) /
      h^(finrank ℝ E) / (2 * Gaussian.mass E)) (𝓝[>] 0)
      (𝓝 ((∫ x in U, d x * ‖covector (S x) (fderiv ℝ q x)‖^2) / 4)) := by
  have h := grad_pair_limit hk hc hT ht hc₀ he hm hR hR₀ hr hd hmq hq
  have e : (∫ x in U, ∫ r, gradLimit T d q x r) =
      ∫ x in U, d x * ‖covector (S x) (fderiv ℝ q x)‖^2 * Gaussian.mass E / 2 := by
    apply integral_congr_ae
    filter_upwards [interior_ae hk hc] with x hx
    exact grad_integral x (S x) (hS x hx) (hj x hx)
  rw [e, integral_div, integral_mul_const] at h
  convert! h.div_const (2 * Gaussian.mass E) using 2
  have : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  field_simp
  ring

end NonAffineSinkhorn.Local
