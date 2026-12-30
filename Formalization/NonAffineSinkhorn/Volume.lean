module

public import Formalization.NonAffineSinkhorn.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.Module

/-! Uniform small-ball estimates for convex bodies with continuous
positive density. The source ball estimate is also usable when the target
is nonconvex, by keeping the same labels for all three costs. -/
@[expose] public noncomputable section
open MeasureTheory Metric Set Module Real
open scoped ENNReal
namespace NonAffineSinkhorn.Repair

theorem weighted_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) {S : Set X}
    (hs : MeasurableSet S) :
    (weighted μ f).real S = ∫ x in S, f x ∂μ := by
  have e := weighted_integral (μ := μ.restrict S) hf hp (fun _ => (1:ℝ))
  rw [integral_const, weighted, ← restrict_withDensity hs, measureReal_restrict_apply_univ] at e
  simpa [weighted] using e

attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E}

theorem subtype_ball (hm : MeasurableSet U) (x : U) (h : ℝ) :
    (volume : Measure U).real (closedBall x h) =
      volume.real (closedBall (x : E) h ∩ U) := by
  rw [measureReal_def, measureReal_def, ← volume_preimage_coe hm.nullMeasurableSet
    measurableSet_closedBall]
  rfl

theorem convex_lower (hk : IsCompact U) (hc : Convex ℝ U) (x : U)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ((1/(2*(diam U+1)))^(finrank ℝ E) * volume.real U) * h^(finrank ℝ E) ≤
      (volume : Measure U).real (closedBall x (h/2)) := by
  let t := h/(2*(diam U + 1))
  have hdiam := diam_nonneg (s := U)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < 2*(diam U+1))]
    linarith
  have hsub : AffineMap.homothety (x:E) t '' U ⊆ closedBall (x:E) (h/2) ∩ U := by
    rintro _ ⟨y,hy,rfl⟩
    change t • (y - (x:E)) + (x:E) ∈ _
    constructor
    · rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, ← dist_eq_norm]
      have e : t*(diam U+1) = h/2 := by unfold t; field_simp
      exact (mul_le_mul_of_nonneg_left ((dist_le_diam_of_mem hk.isBounded hy x.property).trans
        (le_add_of_nonneg_right zero_le_one)) ht.le).trans_eq e
    · rw [show t • (y - (x:E)) + (x:E) = (1-t) • (x:E) + t • y by module]
      exact hc x.property hy (sub_nonneg.mpr h₁) ht.le (by ring)
  rw [subtype_ball hk.measurableSet]
  apply le_trans _ (measureReal_mono (μ := volume) hsub
    (measure_mono inter_subset_right |>.trans_lt hk.measure_lt_top).ne)
  rw [measureReal_def, measureReal_def, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos ht _)]
  unfold t
  rw [div_pow, div_pow, one_pow]
  exact le_of_eq (by ring)

theorem ball_upper (hm : MeasurableSet U) (x : U) {h : ℝ} (hh : 0 < h) :
    (volume : Measure U).real (closedBall x h) ≤
      volume.real (ball (0:E) 1) * h^(finrank ℝ E) := by
  rw [subtype_ball hm]
  apply (measureReal_mono (μ := volume) inter_subset_left measure_closedBall_lt_top.ne).trans_eq
  rw [Measure.addHaar_real_closedBall volume _ hh.le, mul_comm]

theorem ball_density (hk : IsCompact U) (hc : Convex ℝ U)
    {f : U → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x)
    [IsProbabilityMeasure (weighted volume f)] :
    ∃ a > 0, ∃ b > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ x : U, a * h^(finrank ℝ E) ≤ (weighted volume f).real (closedBall x (h/2))) ∧
      (∀ x : U, (weighted volume f).real (closedBall x h) ≤ b * h^(finrank ℝ E)) := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hk
  have e : (volume : Measure U) Set.univ = volume U :=
    Measure.Subtype.volume_univ hk.measurableSet.nullMeasurableSet
  let _ : IsFiniteMeasure (volume : Measure U) := ⟨e ▸ hk.measure_lt_top⟩
  have hi := compact_int (μ := volume) hf
  have h₁ : (∫ x, f x) = 1 := by
    have h := weighted_real (μ := volume) hf.measurable (fun x => (hp x).le) MeasurableSet.univ
    simpa using h.symm
  have hu : 0 < volume.real U := by
    have h := (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mp
      (by rw [h₁]; exact zero_lt_one)
    apply ENNReal.toReal_pos _ hk.measure_lt_top.ne
    rw [← e]
    exact (h.trans_le (measure_mono (subset_univ _))).ne'
  have ne : (univ : Set U).Nonempty := by
    by_contra! h
    rw [measureReal_def, ← e, h, measure_empty, ENNReal.toReal_zero] at hu
    exact lt_irrefl _ hu
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn ne hf.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn ne hf.continuousOn
  have lo := hp x
  have top := hp y
  have db := diam_nonneg (s := U)
  have vol : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨f x * ((1/(2*(diam U+1)))^(finrank ℝ E) * volume.real U), by positivity,
    f y * volume.real (ball (0:E) 1), by positivity, fun h hh hh' => ⟨fun z => ?_, fun z => ?_⟩⟩
  · rw [weighted_real hf.measurable (fun x => (hp x).le) measurableSet_closedBall, mul_assoc]
    apply (mul_le_mul_of_nonneg_left (convex_lower hk hc z hh hh') lo.le).trans
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono (integrable_const _) hi.integrableOn fun w => hx (mem_univ w)
  · rw [weighted_real hf.measurable (fun x => (hp x).le) measurableSet_closedBall, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ball_upper hk.measurableSet z hh) top.le)
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono hi.integrableOn (integrable_const _) fun w => hy (mem_univ w)

end NonAffineSinkhorn.Repair
