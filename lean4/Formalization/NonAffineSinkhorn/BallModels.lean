module

public import Formalization.NonAffineSinkhorn.PolynomialMap
public import Formalization.NonAffineSinkhorn.Push
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The three actual measures and Hessian models for the ball example. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter SinkhornBoundary
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def vol (x : E) := √|(fderiv ℝ T x).det|

omit [FiniteDimensional ℝ E] in
theorem vol_pos (x : E) : 0 < vol x := sqrt_pos.mpr (abs_pos.mpr (det_ne x))
theorem smooth_det : ContDiff ℝ 1 (fun x : E => (fderiv ℝ T x).det) :=
  Chart.det_smooth.comp (smooth_T.fderiv_right (m := 1) (by norm_num))
theorem smooth_vol : ContDiff ℝ 1 (vol (E := E)) :=
  (smooth_det.abs det_ne).sqrt fun x => (abs_pos.mpr (det_ne x)).ne'

theorem lip_of_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) : ∃ L, LipschitzOnWith L f (body E) :=
  hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)

theorem lip_product {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : ∃ L, LipschitzOnWith L f (body E)) (hk : ∃ K, LipschitzOnWith K g (body E)) :
    ∃ C, LipschitzOnWith C (fun x => f x * g x) (body E) := by
  obtain ⟨L,hL⟩ := hl
  obtain ⟨K,hK⟩ := hk
  obtain ⟨R,hR⟩ := ((isCompact_closedBall (0:E) 1).image (hf.prodMk hg)).isBounded.subset_closedBall 0
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) := by fun_prop
  obtain ⟨D,hD⟩ := hs.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall _ _)
  exact ⟨_,hD.comp (hL.prodMk hK) (fun x hx => hR ⟨x,hx,rfl⟩)⟩

variable (E) [MeasurableSpace E] [BorelSpace E]

theorem root_pos (a : Param) (x : E) : 0 < root E a x := sqrt_pos.mpr
  (div_pos ((by norm_num : (0:ℝ) < 1/2).trans_le (raw_range a x).1) (Z_pos E a))

def qX (a : Param) (x : E) := root E a x * (√(vol x))⁻¹
def qY (a : Param) (y : E) := root E a ((diffeo E).symm y) * (vol ((diffeo E).symm y))⁻¹

theorem qX_reg (a : Param) : Continuous (qX E a) ∧
    ∃ L, LipschitzOnWith L (qX E a) (body E) := by
  have h := (smooth_vol.sqrt (fun x : E => (vol_pos x).ne')).inv
    (fun x => (sqrt_pos.mpr (vol_pos x)).ne')
  obtain ⟨L,hL⟩ := root_lip E a
  exact ⟨hL.continuous.mul h.continuous,lip_product hL.continuous h.continuous
    ⟨_,hL.lipschitzOnWith⟩ (lip_of_smooth h)⟩

theorem qY_reg (a : Param) : Continuous (qY E a) ∧
    ∃ L, LipschitzOnWith L (qY E a) (body E) := by
  have h := (smooth_vol.inv (fun x : E => (vol_pos x).ne')).comp
    ((inverse_smooth E).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))
  have hr := (root_lip E a).choose_spec.comp ((T_anti E).to_rightInverse
    (g := (diffeo E).symm) (diffeo E).apply_symm_apply)
  exact ⟨hr.continuous.mul h.continuous,lip_product hr.continuous h.continuous
    ⟨_,hr.lipschitzOnWith⟩ (lip_of_smooth h)⟩

def cross (a : Param) : Model E where
  U := body E
  T := T
  φ := phi
  M := fderiv ℝ T
  d := vol
  q := qX E a
  j := fun x => log (fderiv ℝ T x).det
  R := fun x => 3/2 * depth x
  m := profile
  c := 3/8
  K := (lip_of_smooth (smooth_T (E := E) |>.fderiv_right (m := 1) (by norm_num))).choose
  L := (lip_of_smooth ((smooth_det (E := E)).log det_ne)).choose
  Q := (qX_reg E a).2.choose
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  potential := smooth_phi
  gradient := gradient_T E
  smooth := smooth_T
  deriv := fun x _ => (smooth_T.differentiable (by norm_num) x).hasFDerivAt
  elliptic := fun x _ => elliptic x
  cpos := by norm_num
  lipM := (lip_of_smooth (smooth_T (E := E) |>.fderiv_right (m := 1) (by norm_num))).choose_spec
  cd := smooth_vol.continuous
  det := fun _ _ => rfl
  dp := fun x _ => vol_pos x
  cq := (qX_reg E a).1
  qp := fun x _ => mul_pos (root_pos E a x) (inv_pos.mpr (sqrt_pos.mpr (vol_pos _)))
  lipq := (qX_reg E a).2.choose_spec
  cj := (smooth_det.log det_ne).continuous
  logdet := fun _ _ => rfl
  lipj := (lip_of_smooth ((smooth_det (E := E)).log det_ne)).choose_spec
  cr := continuous_const.mul depth_lip.continuous
  rn := fun x => mul_nonneg (by norm_num) (depth_nonneg x)
  rp := fun x hx => mul_pos (by norm_num) ((data E a).rp x hx)
  profile := isProfile_profile

def target (a : Param) : Model E :=
  { data E a with
    q := qY E a
    Q := (qY_reg E a).2.choose
    cq := (qY_reg E a).1
    qp := fun _ _ => mul_pos (root_pos E a _) (inv_pos.mpr (vol_pos _))
    lipq := (qY_reg E a).2.choose_spec }

def crossFrame (a : Param) : Frame (cross E a) :=
  let p := (cross E flat).frame
  ⟨p.A,p.B,p.ca,p.ci,p.cb,p.pair,p.factor,p.volume⟩

def targetFrame (a : Param) : Frame (target E a) :=
  let p := euclidean E a
  ⟨p.A,p.B,p.ca,p.ci,p.cb,p.pair,p.factor,p.volume⟩

theorem cross_density (a : Param) : (cross E a).f = (data E a).f := by
  funext x
  change vol x.val * (root E a x.val * (√(vol x.val))⁻¹)^2 = 1 * (root E a x.val)^2
  rw [mul_pow,inv_pow,sq_sqrt (vol_pos _).le]
  have := vol_pos x.val
  field_simp

theorem target_density (a : Param) (x : body E) :
    (target E a).f (onBody E x) = (cross E a).g x := by
  change 1 * (root E a ((diffeo E).symm (diffeo E x.val)) *
    (vol ((diffeo E).symm (diffeo E x.val)))⁻¹)^2 =
    (root E a x.val * (√(vol x.val))⁻¹)^2 / vol x.val
  rw [Homeomorph.symm_apply_apply,mul_pow,mul_pow,inv_pow,inv_pow,sq_sqrt (vol_pos _).le]
  have := vol_pos x.val
  field_simp

theorem cross_measure (a : Param) : (cross E a).μ = (data E a).μ := by
  unfold Model.μ
  exact congrArg (weighted _) (cross_density E a)

theorem pushforward (a : Param) :
    (data E a).μ.map (onBody E).toMeasurableEquiv = (target E a).μ := by
  rw [← cross_measure E a]
  exact Model.push (s := cross E a) (t := target E a) (onBody E).toMeasurableEquiv
    (fun _ => rfl) (target_density E a)

theorem cross_prob (a : Param) : IsProbabilityMeasure (cross E a).μ :=
  (cross_measure E a).symm ▸ probability E a

theorem target_prob (a : Param) : IsProbabilityMeasure (target E a).μ := by
  have := probability E a
  rw [← pushforward E a]
  constructor
  erw [Measure.map_apply (onBody E).toMeasurableEquiv.measurable MeasurableSet.univ]
  exact measure_univ (μ := (data E a).μ)

end NonAffineSinkhorn.Radial
