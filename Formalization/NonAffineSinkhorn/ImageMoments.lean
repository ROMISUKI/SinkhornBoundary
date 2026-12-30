module

public import Formalization.NonAffineSinkhorn.ImageDepth

/-! Joint estimates for the odd row correction and the target Fisher
term, without a convexity assumption on `T '' X.U`. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Local
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def wgtY := wgt profile P.depth P.jacobian
def kernel (n : ℕ) (h : ℝ) (x y : E) :=
  P.wgtY h x * P.wgtY h y * ((P.Q y-P.Q x)/h)^n * exp (-‖P.T y-P.T x‖^2/h^2)
def localLimit (n : ℕ) (x r : E) :=
  P.jacobian x^2 * (fderiv ℝ P.Q x r)^n * exp (-‖fderiv ℝ P.T x r‖^2)
def dQ (x : E) := (InnerProductSpace.toDual ℝ E).symm
  ((fderiv ℝ P.Q x).comp (P.inv x))

theorem jac_cont : Continuous P.jacobian := P.det_smooth.continuous.abs
theorem wgt_cont {h : ℝ} (hh : 0 < h) : Continuous (P.wgtY h) :=
  P.jac_cont.mul (isProfile_profile.cont.comp_continuous (P.depth_cont.div_const _)
    (fun _ => div_nonneg (P.depth_nonneg _) hh.le))

theorem kernel_cont (n : ℕ) {h : ℝ} (hh : 0 < h) : Continuous (uncurry (P.kernel n h)) := by
  have := P.wgt_cont hh
  have := P.smooth.continuous
  have := P.Q_cont
  unfold uncurry kernel
  fun_prop

theorem kernel_limit (n : ℕ) {x : E} (hx : x ∈ interior X.U) (r : E) :
    Tendsto (fun h : ℝ => P.kernel n h x (x+h • r)) (𝓝[>] 0) (𝓝 (P.localLimit n x r)) := by
  have hw (a : E) : Tendsto (fun h : ℝ => P.wgtY h (x+h • a)) (𝓝[>] 0) (𝓝 (P.jacobian x)) := by
    simpa only [Function.comp_def,mul_one,wgtY,wgt] using
      ((P.jac_cont.tendsto _).comp (move x a)).mul
        (profile_limit isProfile_profile P.depth_cont.continuousAt (P.depth_pos hx) a)
  have hw' : Tendsto (fun h : ℝ => P.wgtY h x) (𝓝[>] 0) (𝓝 (P.jacobian x)) := by
    simpa using hw 0
  have hq := (P.Q_smooth.differentiableOn one_ne_zero x (interior_subset hx)).differentiableAt
    (mem_interior_iff_mem_nhds.mp hx)
  have hd := (hq.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  have ht := ((P.smooth.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt r
    ).tendsto_slope_zero_right
  have he : Tendsto (fun h : ℝ => -‖P.T (x+h • r)-P.T x‖^2/h^2) (𝓝[>] 0)
      (𝓝 (-‖fderiv ℝ P.T x r‖^2)) := by
    apply (ht.norm.pow 2).neg.congr
    intro h
    rw [norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,neg_div,div_eq_inv_mul]
  simpa only [kernel,localLimit,smul_eq_mul,div_eq_inv_mul,← sq] using
    ((hw'.mul (hw r)).mul (hd.pow n)).mul he.rexp

variable [MeasurableSpace E] [BorelSpace E]

theorem envelope (n : ℕ) :
    ∃ B : E → ℝ, Integrable B ∧ (∀ r, 0 ≤ B r) ∧ ∀ h : ℝ, 0 < h → ∀ x ∈ X.U,
      ∀ r : E, x+h • r ∈ X.U → ‖P.kernel n h x (x+h • r)‖ ≤ B r := by
  obtain ⟨K,hK⟩ := X.lip P.Q_smooth
  obtain ⟨M,hM⟩ := isProfile_profile.abs_bound
  obtain ⟨D,hD⟩ := X.compact.exists_bound_of_continuousOn P.jac_cont.continuousOn
  let c := P.ellipticity^2
  have hc : 0 < c := pow_pos P.pos _
  let A := (D*M)^2 * (K:ℝ)^n * exp (0+(n:ℝ)^2/(2*c))
  refine ⟨_,(Gaussian.gauss_int (E := E) (half_pos hc)).const_mul A,
    fun _ => by unfold A; positivity,?_⟩
  intro h hh x hx r hy
  let y := x+h • r
  have he : ‖y-x‖ = h*‖r‖ := by
    unfold y
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hq : |(P.Q y-P.Q x)/h| ≤ K*exp ‖r‖ := by
    have hl := hK.dist_le_mul y hy x hx
    rw [Real.dist_eq,dist_eq_norm,he] at hl
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    apply hl.trans
    rw [mul_right_comm,mul_assoc]
    gcongr
    linarith [add_one_le_exp ‖r‖]
  have hw (z : E) (hz : z ∈ X.U) : |P.wgtY h z| ≤ D*M := by
    have hd : |P.jacobian z| ≤ D := hD z hz
    rw [wgtY,wgt,abs_mul]
    exact mul_le_mul hd (hM _ (div_nonneg (P.depth_nonneg _) hh.le)) (abs_nonneg _)
      ((abs_nonneg _).trans hd)
  have hu : |P.wgtY h x * P.wgtY h y| ≤ (D*M)^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) ((abs_nonneg _).trans (hw x hx))
  have hp : -‖P.T y-P.T x‖^2/h^2 ≤ 0-c*‖r‖^2 := by
    have hl := P.lower_dist (x := x) (y := y) hx hy
    rw [le_inv_mul_iff₀ P.pos,he] at hl
    have := P.pos
    rw [div_le_iff₀ (pow_pos hh 2)]
    unfold c
    linarith only [pow_le_pow_left₀ (by positivity) hl 2]
  simpa only [kernel,A,y,Real.norm_eq_abs,abs_mul,abs_pow,abs_abs] using
    gauss_envelope n hc hq hp hu

theorem odd_zero (x : E) : (∫ r, P.localLimit 1 x r) = 0 := by
  have he (r : E) : P.localLimit 1 x (-r) = -P.localLimit 1 x r := by
    simp [localLimit]
  have h := integral_neg_eq_self (μ := volume) (P.localLimit 1 x)
  simp_rw [he,integral_neg] at h
  linarith

theorem even_integral {x : E} (hx : x ∈ X.U) :
    (∫ r, P.localLimit 2 x r) = P.jacobian x * ‖P.dQ x‖^2 * Gaussian.mass E / 2 := by
  let S := (fderiv ℝ P.T x).toContinuousLinearEquivOfDetNeZero (P.det_ne x hx)
  have hs : S.toContinuousLinearMap = fderiv ℝ P.T x :=
    (fderiv ℝ P.T x).coe_toContinuousLinearEquivOfDetNeZero (P.det_ne x hx)
  have hj : jac S = P.jacobian x := by rw [jacobian,← hs]; rfl
  have ha (r : E) : S r = fderiv ℝ P.T x r := by rw [← hs]; rfl
  have hu (r : E) : ⟪P.dQ x,fderiv ℝ P.T x r⟫ = fderiv ℝ P.Q x r := by
    rw [dQ,InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,P.inv_eq hx]
  have he (r : E) : P.localLimit 2 x r = P.jacobian x^2 * Gaussian.mon (P.dQ x) (P.dQ x) 2 0 (S r) := by
    simp only [localLimit,Gaussian.mon,hu,pow_zero,mul_one,mul_assoc,ha]
  simp_rw [he]
  rw [integral_const_mul,gaussian_change,hj]
  change _ * (_ * Gaussian.moment (P.dQ x) (P.dQ x) 2 0) = _
  rw [Gaussian.m20,real_inner_self_eq_norm_sq]
  have := P.jac_pos hx
  field_simp

def bulkY := (∫ x in X.U, P.jacobian x * ‖P.dQ x‖^2)/4

theorem pair_limitY :
    Tendsto (fun h => (∫ x in X.U, ∫ y in X.U, P.kernel 2 h x y) /
      h^(finrank ℝ E) / (2*Gaussian.mass E)) (𝓝[>] 0) (𝓝 P.bulkY) := by
  obtain ⟨B,hi,hn,hb⟩ := P.envelope 2
  have ht := pair_limit (G := P.localLimit 2) X.compact hi hn
    (fun _ hh => (P.kernel_cont 2 hh).measurable) hb
    ((interior_ae X.compact X.convex).mono fun _ hx => ⟨hx,P.kernel_limit 2 hx⟩)
  have he : (∫ x in X.U, ∫ r, P.localLimit 2 x r) =
      ∫ x in X.U, P.jacobian x * ‖P.dQ x‖^2 * Gaussian.mass E/2 := by
    apply integral_congr_ae
    exact (ae_restrict_mem X.compact.measurableSet).mono fun _ => P.even_integral
  rw [he,integral_div,integral_mul_const] at ht
  unfold bulkY
  convert! ht.div_const (2*Gaussian.mass E) using 2
  have : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  field_simp
  ring

end NonAffineSinkhorn.Body.Gradient
