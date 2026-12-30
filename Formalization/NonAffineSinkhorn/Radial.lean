module

public import Formalization.NonAffineSinkhorn.Height
public import Formalization.NonAffineSinkhorn.BallLayer

/-! A family of genuine positive Lipschitz probability densities on a
closed ball. All members use the same depth and the same midpoint map. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter SinkhornBoundary
open scoped Topology NNReal RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
open Trace

abbrev Param := Icc (0:ℝ) (1/2)
def flat : Param := ⟨0,by norm_num⟩
def wave : Param := ⟨1/2,by norm_num⟩
def body (E : Type*) [NormedAddCommGroup E] := closedBall (0:E) 1
variable {E : Type*} [NormedAddCommGroup E]

def depth (x : E) := max (1-‖x‖) 0
def raw (a : Param) (x : E) := 1 + a.val * osc (depth x)

theorem depth_nonneg (x : E) : 0 ≤ depth x := le_max_right _ _
theorem depth_eq {x : E} (hx : x ∈ body E) : depth x = 1-‖x‖ := by
  simp only [body, mem_closedBall, dist_zero_right] at hx
  exact max_eq_left (sub_nonneg.mpr hx)

theorem depth_lip : LipschitzWith 1 (depth (E := E)) := by
  apply LipschitzWith.max_const (f := fun x : E => 1-‖x‖)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one, one_mul, dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

theorem raw_range (a : Param) (x : E) : raw a x ∈ Icc (1/2:ℝ) (3/2) := by
  have h : depth x ≤ 1 := max_le (sub_le_self _ (norm_nonneg _)) zero_le_one
  have hb := (osc_bound (depth_nonneg x)).trans h
  unfold raw
  constructor <;> nlinarith [a.property.1, a.property.2, (abs_le.mp hb).1, (abs_le.mp hb).2]

theorem raw_lip (a : Param) : LipschitzWith 1 (raw (E := E) a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hv := (osc_lipschitz.dist_le_mul _ (depth_nonneg x) _ (depth_nonneg y)).trans
    (mul_le_mul_of_nonneg_left (depth_lip.dist_le_mul x y) (by positivity))
  simp only [NNReal.coe_one, NNReal.coe_ofNat, one_mul] at hv ⊢
  rw [Real.dist_eq] at hv
  rw [Real.dist_eq, raw, raw, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg a.property.1]
  exact (mul_le_mul a.property.2 hv (abs_nonneg _) (by norm_num)).trans_eq (by ring)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem grad (x : E) : HasGradientAt (fun y : E => (1/2:ℝ)*‖y‖^2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1/2:ℝ)
  convert! hd using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

variable (E) [MeasurableSpace E] [BorelSpace E]

def Z (a : Param) := ∫ x in body E, raw a x

theorem Z_pos (a : Param) : 0 < Z E a := by
  have hi : IntegrableOn (raw a) (body E) := (raw_lip (E := E) a).continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) 1)
  have h₁ (x : E) : 0 < raw a x := (by norm_num : (0:ℝ) < 1/2).trans_le (raw_range a x).1
  apply (integral_pos_iff_support_of_nonneg (fun x => (h₁ x).le) hi).mpr
  rw [show support (raw (E := E) a) = univ from eq_univ_of_forall (fun x => (h₁ x).ne'),
    Measure.restrict_apply_univ]
  exact (measure_ball_pos volume _ zero_lt_one).trans_le (measure_mono ball_subset_closedBall)

def root (a : Param) (x : E) := √(raw a x / Z E a)

theorem root_lip (a : Param) : ∃ L, LipschitzWith L (root E a) := by
  have hz := Z_pos E a
  have hd : ContDiffOn ℝ 1 (fun x : ℝ => √(x/Z E a)) (Icc (1/2:ℝ) (3/2)) :=
    (contDiffOn_id.div_const _).sqrt (fun x hx => (div_pos
      ((by norm_num : (0:ℝ) < 1/2).trans_le hx.1) hz).ne')
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  apply (hL.dist_le_mul _ (raw_range a x) _ (raw_range a y)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using (raw_lip a).dist_le_mul x y) L.coe_nonneg

def data (a : Param) : Model E where
  U := body E
  T := id
  φ := fun x => (1/2:ℝ)*‖x‖^2
  M := fun _ => 1
  d := fun _ => 1
  q := root E a
  j := fun _ => 0
  R := depth
  m := profile
  c := 1
  K := 0
  L := 0
  Q := (root_lip E a).choose
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  potential := contDiff_const.mul (contDiff_norm_sq ℝ)
  gradient := grad
  smooth := contDiff_id
  deriv := fun x _ => hasFDerivAt_id _
  elliptic := by intros; simp
  cpos := one_pos
  lipM := (LipschitzWith.const _).lipschitzOnWith
  cd := continuous_const
  det := by
    intro x _
    rw [show (1:E →L[ℝ] E).det = 1 from LinearMap.det_id, abs_one, sqrt_one]
  dp := fun _ _ => one_pos
  cq := (root_lip E a).choose_spec.continuous
  qp := fun x _ => sqrt_pos.mpr (div_pos
    ((by norm_num : (0:ℝ) < 1/2).trans_le (raw_range a x).1) (Z_pos E a))
  lipq := (root_lip E a).choose_spec.lipschitzOnWith
  cj := continuous_const
  logdet := by
    intro x _
    rw [show (1:E →L[ℝ] E).det = 1 from LinearMap.det_id, log_one]
  lipj := (LipschitzWith.const _).lipschitzOnWith
  cr := depth_lip.continuous
  rn := depth_nonneg
  rp := by
    intro x hx
    rw [depth_eq (interior_subset hx), sub_pos]
    simpa [body,interior_closedBall _ one_ne_zero] using hx
  profile := isProfile_profile

def euclidean (a : Param) : Frame (data E a) where
  A := fun _ => .refl ℝ E
  B := fun _ => .refl ℝ E
  ca := continuous_const
  ci := continuous_const
  cb := continuous_const
  pair := fun _ _ _ _ => rfl
  factor := fun _ _ _ => rfl
  volume := by
    intro x _
    change |LinearMap.det (LinearMap.id (R := ℝ) (M := E))| *
      |LinearMap.det (LinearMap.id (R := ℝ) (M := E))| = 1
    simp

theorem f_eq (a : Param) (x : body E) : (data E a).f x = raw a x.val / Z E a := by
  change 1 * √(raw a x.val / Z E a) ^ 2 = _
  rw [one_mul, Real.sq_sqrt (div_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans
    (raw_range a x.val).1) (Z_pos E a).le)]

attribute [local instance] Measure.Subtype.measureSpace

theorem probability (a : Param) : IsProbabilityMeasure (data E a).μ := by
  let s := data E a
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  let _ : IsFiniteMeasure (volume : Measure s.U) :=
    ⟨by rw [Measure.Subtype.volume_univ s.compact.measurableSet.nullMeasurableSet]
        exact s.compact.measure_lt_top⟩
  have he : (∫ x, s.f x) = 1 := by
    simp_rw [show s.f = fun x => raw a x.val / Z E a from funext (f_eq E a)]
    rw [integral_div, integral_subtype s.compact.measurableSet (raw a)]
    exact div_self (Z_pos E a).ne'
  constructor
  change weighted volume s.f univ = 1
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (compact_int s.cf)
      (ae_of_all _ (fun x => (s.fp x).le)), he, ENNReal.ofReal_one]

end NonAffineSinkhorn.Radial
