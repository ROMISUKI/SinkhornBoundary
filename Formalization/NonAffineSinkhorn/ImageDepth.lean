module

public import Formalization.NonAffineSinkhorn.SmoothData

/-! Target self cost in source labels. `normalVector` is the pullback
of the target differential converted to a vector. No convexity or
choice of a parametrization of the target boundary is used. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module NormedSpace SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x y : E}

def inv (x : E) := (fderiv ℝ P.T x).inverse
def normalVector (x : E) := (InnerProductSpace.toDual ℝ E).symm
  ((fderiv ℝ X.F x).comp (P.inv x))
def speed (x : E) := √(X.F x ^ 2 + ‖P.normalVector x‖^2)
def depth (x : E) := X.F (X.r x) / P.speed (X.r x)
def jacobian (x : E) := |(fderiv ℝ P.T x).det|
def Q (x : E) := √(X.f (X.r x) / P.jacobian (X.r x))

theorem inv_eq (hx : x ∈ X.U) (v : E) : P.inv x (fderiv ℝ P.T x v) = v := by
  let A := (fderiv ℝ P.T x).toContinuousLinearEquivOfDetNeZero (P.det_ne x hx)
  have ha : A.toContinuousLinearMap = fderiv ℝ P.T x :=
    (fderiv ℝ P.T x).coe_toContinuousLinearEquivOfDetNeZero (P.det_ne x hx)
  rw [inv,← ha,ContinuousLinearMap.inverse_equiv]
  exact A.symm_apply_apply _

theorem inv_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 P.inv x :=
  (P.model.invertible hx).contDiffAt_map_inverse.comp x
    (P.smooth.fderiv_right (m := 1) (by norm_num)).contDiffAt

theorem vector_pair (hx : x ∈ X.U) (v : E) :
    ⟪P.normalVector x,fderiv ℝ P.T x v⟫ = fderiv ℝ X.F x v := by
  rw [normalVector,← InnerProductSpace.toDual_apply_apply,LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply,P.inv_eq hx]

theorem vector_ne (hx : x ∈ X.U) (hi : x ∉ interior X.U) : P.normalVector x ≠ 0 := by
  intro h
  apply X.regular x hx hi
  ext v
  rw [← P.vector_pair hx,h,inner_zero_left,zero_apply]

theorem vector_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 P.normalVector x :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    ((X.smooth.fderiv_right (m := 1) (by norm_num)).contDiffAt.clm_comp (P.inv_at hx))

theorem speed_pos (hx : x ∈ X.U) : 0 < P.speed x := by
  apply Real.sqrt_pos.mpr
  by_cases h : x ∈ interior X.U
  · exact add_pos_of_pos_of_nonneg (pow_pos (X.inside x h) _) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr (P.vector_ne hx h)) _)

theorem speed_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 P.speed x := by
  have h := (contDiff_norm_sq ℝ (E := E) (n := 1)).contDiffAt.comp x (P.vector_at hx)
  exact (((X.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.pow 2).add h).sqrt
    (sqrt_pos.mp (P.speed_pos hx)).ne'

theorem speed_smooth : ContDiffOn ℝ 1 P.speed X.U :=
  fun _ hx => (P.speed_at hx).contDiffWithinAt

theorem speed_eq (hx : x ∈ X.U) (hi : x ∉ interior X.U) :
    P.speed x = ‖P.normalVector x‖ := by
  simp [speed,X.zero _ hx hi]

theorem depth_eq (hx : x ∈ X.U) : P.depth x = X.F x / P.speed x := by
  rw [depth,X.re _ hx]

theorem depth_zero (hx : x ∈ X.U) (hi : x ∉ interior X.U) : P.depth x = 0 := by
  rw [P.depth_eq hx,X.zero x hx hi,zero_div]

theorem depth_pos (hx : x ∈ interior X.U) : 0 < P.depth x := by
  rw [P.depth_eq (interior_subset hx)]
  exact div_pos (X.inside _ hx) (P.speed_pos (interior_subset hx))

theorem depth_nonneg (x : E) : 0 ≤ P.depth x := by
  apply div_nonneg _ (P.speed_pos (X.rm x)).le
  by_cases h : X.r x ∈ interior X.U
  · exact (X.inside _ h).le
  exact (X.zero _ (X.rm x) h).ge

theorem depth_cont : Continuous P.depth :=
  (X.smooth.continuous.comp X.cr).div (P.speed_smooth.continuousOn.comp_continuous X.cr X.rm)
    fun x => (P.speed_pos (X.rm x)).ne'

theorem depth_smooth : ContDiffOn ℝ 1 P.depth X.U :=
  lift_smooth (((X.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffOn.div
    P.speed_smooth (fun _ hx => (P.speed_pos hx).ne')))

theorem jac_pos (hx : x ∈ X.U) : 0 < P.jacobian x := abs_pos.mpr (P.det_ne x hx)

theorem Q_pos (x : E) : 0 < P.Q x := sqrt_pos.mpr
  (div_pos (X.positive _ (X.rm x)) (P.jac_pos (X.rm x)))

theorem rawQ_smooth : ContDiffOn ℝ 1 (fun z => √(X.f z / P.jacobian z)) X.U :=
  (X.density.div (P.det_smooth.contDiffOn.abs P.det_ne)
    (fun _ hx => (P.jac_pos hx).ne')).sqrt fun _ hx =>
      (div_pos (X.positive _ hx) (P.jac_pos hx)).ne'

theorem Q_cont : Continuous P.Q := P.rawQ_smooth.continuousOn.comp_continuous X.cr X.rm
theorem Q_smooth : ContDiffOn ℝ 1 P.Q X.U := lift_smooth P.rawQ_smooth

theorem Q_sq (x : X.U) : P.Q x ^ 2 = P.model.g x := by
  rw [Q,X.re _ x.property,sq_sqrt (div_pos (X.positive _ x.property)
    (P.jac_pos x.property)).le,div_eq_iff (P.jac_pos x.property).ne',mul_comm]
  exact ((P.model.jac_density x).trans (P.density_eq x)).symm

theorem lower_dist (hx : x ∈ X.U) (hy : y ∈ X.U) :
    ‖y-x‖ ≤ P.ellipticity⁻¹ * ‖P.T y-P.T x‖ := by
  rw [le_inv_mul_iff₀ P.pos]
  by_cases he : y = x
  · simp [he]
  have h := (P.model.lower _ hx _ hy).trans (real_inner_le_norm _ _)
  change P.ellipticity * ‖y-x‖^2 ≤ ‖x-y‖*‖P.T x-P.T y‖ at h
  rw [norm_sub_rev x,norm_sub_rev (P.T x),sq,← mul_assoc,mul_comm ‖y-x‖] at h
  exact le_of_mul_le_mul_right h (norm_sub_pos_iff.mpr he)

variable [Nontrivial E]

def direction (x : E) : E := by
  classical
  exact if P.normalVector x = 0 then (exists_norm_eq E zero_le_one).choose
    else -normalize (P.normalVector x)

theorem direction_unit (x : E) : ‖P.direction x‖ = 1 := by
  unfold direction
  split
  · exact (exists_norm_eq E zero_le_one).choose_spec
  next h => rw [norm_neg,norm_normalize h]

theorem direction_pair (hx : x ∈ X.U) (v : E) :
    fderiv ℝ X.F x v = -‖P.normalVector x‖ * ⟪P.direction x,fderiv ℝ P.T x v⟫ := by
  rw [← P.vector_pair hx,direction]
  split
  next h => simp [h]
  rw [inner_neg_left,neg_mul_neg,← real_inner_smul_left,norm_smul_normalize]

theorem direction_at (hx : x ∈ X.U) (hi : x ∉ interior X.U) :
    ContinuousAt P.direction x := by
  have h := (P.vector_at hx).continuousAt
  have hn := P.vector_ne hx hi
  have hc : ContinuousAt (fun z => -normalize (P.normalVector z)) x :=
    ((h.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul h).neg
  apply hc.congr
  filter_upwards [h.eventually_ne hn] with z hz
  rw [direction,ite_eq_right hz]

end NonAffineSinkhorn.Body.Gradient
