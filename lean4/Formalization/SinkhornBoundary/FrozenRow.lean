module

public import Formalization.SinkhornBoundary.FrozenComparison

/-! ## Exponentially localized error of the frozen row -/

@[expose] public section
noncomputable section

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {M : E → E →L[ℝ] E} {v : ℝ → E → ℝ}
  {k : ℕ} {r h c : ℝ} {x : E}

theorem Tube.unit_length (q : Tube U k r) (p : E) (hp : p ∈ frontier U) :
    wallLength U unitField p = 1 :=
  unitField_scale (regular_normal q.opened q.regular hp).unit

theorem Tube.unit_layer (q : Tube U k r) :
    NormalLayer U (wallLength U unitField) r (selfLayer U) := by
  have l := selfLayer_spec U r
  exact ⟨continuousOn_const.congr (fun p hp => q.unit_length p hp),
    fun p hp => (q.unit_length p hp).symm ▸ zero_lt_one,l.cont,l.lower,l.decay,
    fun h hh x hx => by rw [q.unit_length _ (foot_spec q.ne x).1]; exact l.exact_near h hh x hx⟩

omit [FiniteDimensional ℝ E] in
theorem NormalLayer.pair_bound {σ : E → ℝ} (l : NormalLayer U σ r v) :
    ∃ B ≥ 0, ∀ h, 0 < h → ∀ x u : E, |actualPair U v h x u| ≤ B := by
  obtain ⟨B,hB,hv⟩ := l.bound
  refine ⟨B^2,sq_nonneg _,fun h hh x u => ?_⟩
  by_cases hy : x+h • u ∈ U
  · rw [actualPair,indicator_of_mem hy,abs_mul,sq]
    exact mul_le_mul (hv _ hh _) (hv _ hh _) (abs_nonneg _) (zero_le_one.trans hB)
  rw [actualPair,indicator_of_notMem hy,mul_zero,abs_zero]
  exact sq_nonneg _

variable [MeasurableSpace E] [BorelSpace E]

def frozenRow (U : Set E) (M : E → E →L[ℝ] E) (v : ℝ → E → ℝ) (h : ℝ) (x : E) :=
  ∫ u, frozenGaussian (M x) u * actualPair U v h x u

theorem gaussian_mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hc : 0 < c) :
    (∫ u : E, exp (-c*‖u‖^2)) = radialMass E c :=
  GaussianFourier.integral_rexp_neg_mul_sq_norm hc

theorem WallMetric.tangent_mass (m : WallMetric U M c) (q : Tube U k r)
    (hh : 0 < h) (hx : x ∈ closure U) :
    (∫ u, frozenGaussian (M x) u * tangentPair U M h x u) = 1 := by
  let n := extendedNormal U x
  let s := depth U x/h
  have hn : n ≠ 0 := norm_ne_zero_iff.mp
    (by unfold n; rw [extendedNormal_unit q.opened q.regular q.ne]; exact one_ne_zero)
  have h₁ := (m.positive x hx).flat_wall hn (div_nonneg (depth_nonneg U x) hh.le) isProfile_profile
  rw [← integral_indicator (measurableSet_le (by fun_prop) measurable_const),
    ← integral_const_mul] at h₁
  refine Eq.trans ?_ h₁
  apply integral_congr_ae
  filter_upwards with u
  have hw : wallHeight U h x u ∈ ray ↔ ⟪n,u⟫ ≤ s := sub_nonneg
  have he : flatRate U M x = (normalScale (M x) n)⁻¹ := rfl
  by_cases ht : ⟪n,u⟫ ≤ s
  · simp only [tangentPair,indicator_of_mem (hw.mpr ht),indicator_of_mem
      (show u ∈ {z | ⟪n,z⟫ ≤ depth U x/h} from ht),he,← div_eq_mul_inv]
    rw [mul_left_comm]; rfl
  simp only [tangentPair,indicator_of_notMem (mt hw.mp ht),indicator_of_notMem
    (show u ∉ {z | ⟪n,z⟫ ≤ depth U x/h} from ht),mul_zero]

theorem NormalLayer.frozen_int {σ : E → ℝ} (l : NormalLayer U σ r v) (ho : IsOpen U)
    (hh : 0 < h) {A : E →L[ℝ] E} (hp : PositiveMap A) (x : E) :
    Integrable (fun u => frozenGaussian A u * actualPair U v h x u) := by
  obtain ⟨B,hB,hv⟩ := l.pair_bound
  have hg : Integrable (frozenGaussian A) := by
    by_contra hi
    exact one_ne_zero (hp.frozen_mass.symm.trans (integral_undef hi))
  have hm : Measurable (actualPair U v h x) :=
    measurable_const.mul (((l.cont _ hh).measurable.indicator ho.measurableSet).comp
      (show Measurable (fun u => x+h • u) by fun_prop))
  exact hg.mul_bdd (hm.aestronglyMeasurable) (.of_forall (hv _ hh x))

omit [MeasurableSpace E] [BorelSpace E] in
theorem WallMetric.frozen_bound (m : WallMetric U M c) (hb : Bornology.IsBounded U) :
    ∃ D ≥ 0, ∀ x ∈ closure U, ∀ u, |frozenGaussian (M x) u| ≤ D*exp (-c*‖u‖^2) := by
  have hdet : ContinuousOn (fun x => gaussianFactor E*√((M x).det)) (closure U) :=
    continuousOn_const.mul (((determinant_smooth E).continuous.comp_continuousOn m.continuous).sqrt)
  obtain ⟨D,hD⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hdet
  refine ⟨max D 0,le_max_right _ _,fun x hx u => ?_⟩
  rw [frozenGaussian,abs_mul,abs_of_pos (exp_pos _),neg_mul]
  exact mul_le_mul ((hD x hx).trans (le_max_left _ _))
    (exp_le_exp.mpr (neg_le_neg (m.coercive x hx u))) (exp_pos _).le (le_max_right _ _)

theorem NormalLayer.frozen_row (l : NormalLayer U (wallLength U M) r v)
    (m : WallMetric U M c) (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ d > 0, ∃ K ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U,
      |frozenRow U M v h x-1| ≤ K*h*exp (-d*(depth U x/h)) := by
  obtain ⟨d,hd,b,hb',A,hA,B,hB,he⟩ := l.dominated_comparison m q hb
  obtain ⟨D,hD,hg⟩ := m.frozen_bound hb
  have hc := m.cpos
  have h₂ := half_pos hc
  have h₄ : 0 < c/4 := by positivity
  have hR := radial_mass_pos E h₂
  have hS := stripConstant_pos E h₄ hb'
  refine ⟨d,hd,D*(A*radialMass E (c/2)+B*stripConstant E (c/4) b),by positivity,
    fun h hh x hx => ?_⟩
  let n := extendedNormal U x
  let s := depth U x/h
  have hn : ‖n‖ = 1 := extendedNormal_unit q.opened q.regular q.ne x
  have ht : Integrable (fun u => frozenGaussian (M x) u*tangentPair U M h x u) := by
    by_contra hi
    exact one_ne_zero ((m.tangent_mass q hh hx).symm.trans (integral_undef hi))
  have h₁ := (gaussian_int E h₂).const_mul (A*h)
  have h₃ := (stripGaussian_int h₄ hb' hh s hn).const_mul B
  rw [frozenRow,← m.tangent_mass q hh hx,← integral_sub (l.frozen_int q.opened hh (m.positive x hx) x) ht,
    ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (((h₁.fun_add h₃).const_mul (exp (-d*s))).const_mul D) ?_).trans_eq
  · rw [integral_const_mul,integral_const_mul,integral_add h₁ h₃,integral_const_mul,
      integral_const_mul,gaussian_mass E h₂,stripGaussian_mass h₄ hb' hh s hn]
    unfold s
    ring
  filter_upwards with u
  rw [Real.norm_eq_abs,← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_right (hg x hx u) (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he h hh x hx u) hD

end SinkhornBoundary
