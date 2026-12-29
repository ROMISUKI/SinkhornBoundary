module

public import Formalization.NonAffineSinkhorn.RadialError

/-! A non-affine, uniformly elliptic gradient diffeomorphism of the ball.
It fixes the sphere pointwise and has normal eigenvalue 9/4 there. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def factor (x : E) := 3/8 + 5/8 * ‖x‖^2
def T (x : E) := factor x • x
def phi (x : E) := 3/16 * ‖x‖^2 + 5/32 * (‖x‖^2)^2
def lam (x : E) := 3/8 + 15/8 * ‖x‖^2

omit [InnerProductSpace ℝ E] in
theorem factor_pos (x : E) : 0 < factor x := by unfold factor; positivity
omit [InnerProductSpace ℝ E] in
theorem lam_pos (x : E) : 0 < lam x := by unfold lam; positivity
theorem norm_T (x : E) : ‖T x‖ = factor x * ‖x‖ := by
  rw [T,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos x)]

theorem depth_poly (x : E) :
    1 - ‖T x‖ = (1 - ‖x‖) * (1 + 5/8 * ‖x‖ + 5/8 * ‖x‖^2) := by
  rw [norm_T,factor]
  ring

theorem T_body (x : E) : T x ∈ body E ↔ x ∈ body E := by
  simp only [body,mem_closedBall,dist_zero_right]
  rw [← sub_nonneg,← sub_nonneg (b := ‖x‖),depth_poly]
  exact mul_nonneg_iff_of_pos_right (by positivity)

theorem depth_T {x : E} (hx : x ∈ body E) :
    depth (T x) = depth x * (1 + 5/8 * ‖x‖ + 5/8 * ‖x‖^2) := by
  rw [depth_eq ((T_body _).mpr hx),depth_eq hx,depth_poly]

theorem T_depth_lower (x : body E) : depth x.val ≤ depth (T x.val) := by
  rw [depth_T x.property]
  exact le_mul_of_one_le_right (depth_nonneg _) (by nlinarith [norm_nonneg x.val])

theorem smooth_T : ContDiff ℝ 2 (T (E := E)) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).smul contDiff_id

theorem smooth_phi : ContDiff ℝ 3 (phi (E := E)) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2))

theorem deriv_T (x v : E) : fderiv ℝ T x v =
    factor x • v + (5/4 * ⟪x,v⟫) • x := by
  have h := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (5/8:ℝ)).const_add
    (3/8:ℝ)).smul (hasFDerivAt_id x)).fderiv
  unfold T factor
  erw [h]
  simp [innerSL_apply_apply, two_smul]
  module

theorem elliptic (x v : E) : 3/8 * ‖v‖^2 ≤ ⟪v,fderiv ℝ T x v⟫ := by
  rw [deriv_T, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v x, factor]
  linarith only [sq_nonneg ⟪v,x⟫, mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]

theorem det_ne (x : E) : (fderiv ℝ T x).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hne⟩ := (LinearMap.ker _).ne_bot_iff.mp
    (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ T x).toLinearMap) h).ne'
  change fderiv ℝ T x v = 0 at hv
  have he := elliptic x v
  rw [hv,inner_zero_right] at he
  exact not_lt.mpr he (by have := norm_pos_iff.mpr hne; positivity)

theorem fixes {x : E} (hx : ‖x‖ = 1) : T x = x := by
  norm_num [T, factor, hx]

theorem eigen {x n : E} (hn : ‖n‖ = 1) (he : ‖x‖ • n = x) (v : E) :
    ⟪n,fderiv ℝ T x v⟫ = lam x * ⟪n,v⟫ := by
  have h (z : E) : ⟪x,z⟫ = ‖x‖ * ⟪n,z⟫ := by rw [← real_inner_smul_left,he]
  rw [deriv_T,inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm x n,h n,h v,real_inner_self_eq_norm_sq,hn,lam,factor]
  ring

theorem nonaffine [Nontrivial E] :
    ¬ ∃ (L : E →L[ℝ] E) (b : E), ∀ x ∈ body E, T x = L x + b := by
  rintro ⟨L,b,h⟩
  have h₀ := h 0 (by simp [body])
  simp [T] at h₀
  obtain ⟨v,hv⟩ := exists_norm_eq E zero_le_one
  have he := h v (by simp [body,hv])
  rw [fixes hv,← h₀,add_zero] at he
  have hn : ‖(1/2:ℝ) • v‖ = 1/2 := by norm_num [norm_smul,hv]
  have hi := congrArg norm (h ((1/2:ℝ) • v) (by
    rw [body,mem_closedBall,dist_zero_right,hn]; norm_num))
  rw [norm_T,map_smul,← he,← h₀,add_zero,factor,hn] at hi
  norm_num at hi

variable (E) [FiniteDimensional ℝ E]

theorem gradient_T (x : E) : HasGradientAt phi (T x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert! ((hd.const_mul (3/16:ℝ)).add ((hd.pow 2).const_mul (5/32:ℝ))) using 1
  ext v
  simp [T,factor,InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, two_smul]
  ring

theorem T_anti : AntilipschitzWith (8/3) (T (E := E)) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := Chord.sym_lower (convex_univ (𝕜 := ℝ)) (fun z _ => gradient_T E z)
    (fun z _ => (smooth_T.differentiable (by norm_num) z).hasFDerivAt)
    (fun z _ => elliptic z) (mem_univ x) (mem_univ y)
  rw [norm_sub_rev] at h
  have ht := h.trans (real_inner_le_norm _ _)
  norm_num [dist_eq_norm] at ht ⊢
  nlinarith [norm_nonneg (x-y),norm_nonneg (T x-T y)]

omit [FiniteDimensional ℝ E] in
theorem T_surj : Surjective (T (E := E)) := by
  intro y
  let f := fun t : ℝ => t * factor (t • y)
  have hc : Continuous f := by unfold f factor; fun_prop
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (f := f) (by norm_num : (0:ℝ) ≤ 3)
    hc.continuousOn (show (1:ℝ) ∈ Icc (f 0) (f 3) from
      ⟨by simp [f],by unfold f factor; linarith only [sq_nonneg ‖(3:ℝ) • y‖]⟩)
  exact ⟨t • y, by rw [T,smul_smul,mul_comm,show t * factor (t • y) = 1 from ht,one_smul]⟩

def diffeo : E ≃ₜ E :=
  let e := Equiv.ofBijective T ⟨(T_anti E).injective, T_surj E⟩
  { e with
    continuous_toFun := smooth_T.continuous
    continuous_invFun := ((T_anti E).to_rightInverse e.apply_symm_apply).continuous }

theorem inverse_smooth : ContDiff ℝ 2 (diffeo E).symm := by
  apply (diffeo E).contDiff_symm (f₀' := fun x =>
    (fderiv ℝ T x).toContinuousLinearEquivOfDetNeZero (det_ne x)) _ smooth_T
  intro x
  rw [(fderiv ℝ T x).coe_toContinuousLinearEquivOfDetNeZero (det_ne x)]
  exact (smooth_T.differentiable (by norm_num) x).hasFDerivAt

def onBody : body E ≃ₜ body E where
  toFun x := ⟨T x.val,(T_body _).mpr x.property⟩
  invFun y := ⟨(diffeo E).symm y.val, (T_body _).mp (by
    change diffeo E _ ∈ body E
    rw [Homeomorph.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext ((diffeo E).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((diffeo E).apply_symm_apply y.val)
  continuous_toFun := (smooth_T.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((diffeo E).symm.continuous.comp continuous_subtype_val).subtype_mk _

end NonAffineSinkhorn.Radial
