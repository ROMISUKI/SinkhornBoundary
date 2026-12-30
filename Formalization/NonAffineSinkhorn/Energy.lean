module

public import Formalization.NonAffineSinkhorn.Model

/-! Connect the integrals in the cost estimate to actual volume integrals.
All limits in this file hold for the trial probability-reference density. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Function Filter SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Model
open Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (s : Model E) [IsProbabilityMeasure s.μ]

def momentFn (n : ℕ) (θ h : ℝ) (z : s.U × s.U) :=
  s.P h z * |s.V h z/h|^n * exp (-θ*s.V h z)

def moment (n : ℕ) (θ h : ℝ) := ∫ z, s.momentFn n θ h z ∂s.μ.prod s.μ

def limitMoment (n : ℕ) :=
  (∫ x in s.U, ∫ r, skewLimit s.T s.φ s.j (fun y => s.d y * s.q y) n x r) / Gaussian.mass E

omit [IsProbabilityMeasure s.μ] [MeasurableSpace E] [BorelSpace E] in
theorem moment_cont (n : ℕ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    Continuous (s.momentFn n θ h) := by
  have hp := s.cp hh
  have hv := s.cV h
  unfold momentFn
  fun_prop

theorem moment_eq (n : ℕ) (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    s.moment n θ h =
      (∫ x in s.U, ∫ y in s.U,
        skewKernel s.T s.φ s.j s.m s.R (fun z => s.d z * s.q z) n θ h x y) / scale E h := by
  rw [moment, ← integral_div]
  simp_rw [← integral_div]
  apply s.pair_integral (s.moment_cont n θ hh)
  intro x y
  have hx := s.qp _ x.property
  have hy := s.qp _ y.property
  have hs := scale_pos E hh
  rw [momentFn, s.P_eq hh]
  change _ * (_ * (_ * |tilt id s.T s.φ s.j (h^2) (x.val,y.val)/h|^n *
    exp (-θ*tilt id s.T s.φ s.j (h^2) (x.val,y.val)))) = _
  simp only [f, v, w, skewKernel, wgt, sub_eq_add_neg, exp_add, neg_mul]
  field_simp

theorem moment_limit (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tendsto (s.moment n θ) (𝓝[>] 0) (𝓝 (s.limitMoment n)) := by
  have ht := skew_moment s.compact s.convex s.cpos s.potential s.gradient
    s.smooth.continuous.measurable s.deriv s.elliptic s.lipM s.cj s.lipj s.profile
    s.cr s.rn s.rp (s.cd.mul s.cq) n hθ
  apply (ht.div_const (Gaussian.mass E)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [s.moment_eq n θ hh, scale, div_div]
  rfl

theorem mass_limit :
    Tendsto (fun h => ∫ z, s.P h z ∂s.μ.prod s.μ) (𝓝[>] 0) (𝓝 (s.limitMoment 0)) := by
  apply (s.moment_limit 0 (left_mem_Icc.mpr zero_le_one)).congr
  intro h
  simp [moment, momentFn]

theorem tilt_limit :
    Tendsto (fun h => (∫ z, s.P h z * s.V h z^2 ∂s.μ.prod s.μ)/h^2)
      (𝓝[>] 0) (𝓝 (s.limitMoment 2)) := by
  apply (s.moment_limit 2 (left_mem_Icc.mpr zero_le_one)).congr
  intro h
  simp only [moment, momentFn, sq_abs, div_pow, neg_zero, zero_mul, exp_zero, mul_one,
    ← mul_div_assoc, integral_div]

theorem exp_error_eq {h : ℝ} (hh : 0 < h) :
    expError s.μ (s.P h) (s.V h)/h^2 =
      4*h * (s.moment 3 0 h + s.moment 3 1 h) := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  rw [expError, moment, moment, ← integral_add (compact_int (s.moment_cont 3 0 hh))
    (compact_int (s.moment_cont 3 1 hh)), ← integral_const_mul, ← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  simp only [momentFn, neg_zero, zero_mul, exp_zero, mul_one, neg_mul, one_mul, abs_div,
    abs_of_pos hh]
  field_simp

theorem exp_error_limit :
    Tendsto (fun h => expError s.μ (s.P h) (s.V h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  have ht := (s.moment_limit 3 (left_mem_Icc.mpr zero_le_one)).add
    (s.moment_limit 3 (right_mem_Icc.mpr zero_le_one))
  have he := ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul
    4).mul ht
  rw [mul_zero, zero_mul] at he
  exact he.congr' (Eventually.mono self_mem_nhdsWithin fun h hh => (s.exp_error_eq hh).symm)

theorem grad_eq {h : ℝ} (hh : 0 < h) :
    gradEnergy s.μ (s.P h) s.w / h^2 =
      (∫ x in s.U, ∫ y in s.U, gradKernel s.T s.m s.R s.d s.q h x y) /
        h^(finrank ℝ E) / (2 * Gaussian.mass E) := by
  have hp := s.cp hh
  have hw := s.cw
  have hc : Continuous (fun z : s.U × s.U =>
      s.P h z * (s.w z.1-s.w z.2)^2 / (s.w z.1 * s.w z.2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z => (mul_pos (s.wp _) (s.wp _)).ne'
  have he : (∫ z, s.P h z * (s.w z.1-s.w z.2)^2 / (s.w z.1 * s.w z.2) ∂s.μ.prod s.μ) =
      ∫ x in s.U, ∫ y in s.U, gradKernel s.T s.m s.R s.d s.q h x y * (h^2 / scale E h) := by
    apply s.pair_integral hc
    intro x y
    have hx := s.qp _ x.property
    have hy := s.qp _ y.property
    have hs := scale_pos E hh
    rw [s.P_eq hh]
    simp only [gradKernel, wgt, f, v, w]
    field_simp
    ring
  rw [gradEnergy, he]
  simp_rw [integral_mul_const]
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  unfold scale
  field_simp

theorem grad_limit (S : E → E ≃L[ℝ] E)
    (hS : ∀ x ∈ interior s.U, ∀ r, ⟪r,s.M x r⟫ = ‖S x r‖^2)
    (hj : ∀ x ∈ interior s.U, s.d x = jac (S x)) :
    Tendsto (fun h => gradEnergy s.μ (s.P h) s.w / h^2)
      (𝓝[>] 0) (𝓝 ((∫ x in s.U, s.d x * ‖covector (S x) (fderiv ℝ s.q x)‖^2) / 4)) := by
  have ht := dirichlet_limit s.compact s.convex s.smooth.continuous.measurable
    (fun x hx => (s.deriv x (interior_subset hx)).differentiableAt) s.cpos s.lower
    s.profile s.cr s.rn s.rp s.cd s.cq.measurable s.lipq S
    (by intro x hx r; rw [(s.deriv x (interior_subset hx)).fderiv]; exact hS x hx r) hj
  exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun h hh => (s.grad_eq hh).symm)

variable {ι : Type*} [Fintype ι]

omit [IsProbabilityMeasure s.μ] in
theorem projected_second (S : E → E ≃L[ℝ] E)
    (hS : ∀ x ∈ interior s.U, ∀ r, ⟪r,s.M x r⟫ = ‖S x r‖^2)
    (hj : ∀ x ∈ interior s.U, s.d x = jac (S x))
    (a : E → ι → ℝ) (u : E → ι → E)
    (ha : ∀ x ∈ interior s.U, ∀ r, W s.φ s.j x r = Gaussian.projected (a x) (u x) (S x r)) :
    s.limitMoment 2 =
      (∫ x in s.U, s.d x * s.q x^2 * Gaussian.cubicSq (a x) (u x)) / 48 := by
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  rw [limitMoment, ← integral_div, ← integral_div]
  apply integral_congr_ae
  filter_upwards [interior_ae s.compact s.convex] with x hx
  have he (r : E) : skewLimit s.T s.φ s.j (fun y => s.d y * s.q y) 2 x r =
      (s.d x * s.q x)^2 * ((Gaussian.projected (a x) (u x) (S x r))^2 *
        exp (-‖S x r‖^2)) := by
    rw [skewLimit, (s.deriv x (interior_subset hx)).fderiv, hS x hx, ha x hx, sq_abs, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, gaussian_change (S x)
    (fun z => Gaussian.projected (a x) (u x) z ^ 2 * exp (-‖z‖^2)),
    Gaussian.projected_integral, hj x hx]
  have := jac_pos (S x)
  field_simp

end NonAffineSinkhorn.Model
