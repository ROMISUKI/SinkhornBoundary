module
public import Formalization.SinkhornBoundary.Supplement.NormalVolume

/-! Surface measure from normal columns. The normalized weighted volume
of a column is independent of its height. The normal-coordinate formula
below uses Euclidean volume throughout. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U A : Set E} {I : Set ℝ} {k : ℕ} {r t b : ℝ}

def coords (U : Set E) (x : E) := (foot U x,depth U x)
def width (U : Set E) :=
  Classical.epsilon (fun b : ℝ ↦ ∃ k r, Tube k U r ∧ 0 < b ∧ b < r)

theorem inner_subset (hr : 0 < r) (hb : b ≤ r) : Ioo (0:ℝ) b ⊆ Ioo (-r) r :=
  Ioo_subset_Ioo (neg_nonpos.mpr hr.le) hb

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def area (U : Set E) : Measure E :=
  (volume (Ioo 0 (width U)))⁻¹ •
    ((flatVolume U).restrict (slab U (Ioo 0 (width U)))).map (foot U)

namespace Tube
variable (u : Tube k U r)
include u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_width : ∃ l a, Tube l U a ∧ 0 < width U ∧ width U < a :=
  Classical.epsilon_spec (p := fun b : ℝ ↦ ∃ l a, Tube l U a ∧ 0 < b ∧ b < a)
    ⟨r/2,k,r,u,half_pos u.pos,half_lt_self u.pos⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem closed_compact (b : ℝ) : IsCompact {x | |depth U x| ≤ b} := by
  refine (u.compact.cthickening (r := b+1)).of_isClosed_subset
    (isClosed_le (depth_cont U).abs continuous_const) ?_
  intro x hx
  obtain ⟨hp,he⟩ := nearest u.ne x
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨_,hp,
    he.trans_lt (lt_of_le_of_lt hx (lt_add_one _))⟩)

theorem flat_finite (hb : b < r) :
    IsFiniteMeasure ((flatVolume U).restrict (slab U (Ioo 0 b))) := by
  have hc : ContinuousOn (weight U) {x | |depth U x| ≤ b} :=
    fun _ hx ↦ (u.weight_cont (lt_of_le_of_lt hx hb)).continuousWithinAt
  have hi : IntegrableOn (weight U) (slab U (Ioo 0 b)) :=
    (hc.integrableOn_compact (u.closed_compact b)).mono_set
      (fun _ hx ↦ (abs_of_pos hx.1).trans_le hx.2.le)
  rw [flatVolume,restrict_withDensity (slab_meas U measurableSet_Ioo)]
  exact isFiniteMeasure_withDensity hi.integrable.lintegral_lt_top.ne

theorem area_finite : IsFiniteMeasure (area U) := by
  obtain ⟨l,a,v,hw,hv⟩ := u.exists_width
  let := v.flat_finite hv
  exact Measure.smul_finite _ (ENNReal.inv_ne_top.mpr
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hw)).ne')

theorem area_ae : ∀ᵐ p ∂area U, p ∈ frontier U := by
  obtain ⟨l,a,v,_,hv⟩ := u.exists_width
  have hm := (v.proj_cont (inner_subset v.pos hv.le)).aemeasurable
    (μ := flatVolume U) (slab_meas U measurableSet_Ioo)
  apply Measure.ae_smul_measure
  exact (ae_map_iff hm isClosed_frontier.measurableSet).mpr
    (.of_forall fun x ↦ (nearest u.ne x).1)

theorem flat_column (ha : MeasurableSet A) (hi : MeasurableSet I) (hs : I ⊆ Ioo (-r) r) :
    flatVolume U (column U A I) = area U A * volume I := by
  obtain ⟨l,a,v,hw,hv⟩ := u.exists_width
  have hm := (v.proj_cont (inner_subset v.pos hv.le)).aemeasurable
    (μ := flatVolume U) (slab_meas U measurableSet_Ioo)
  have he : volume (Ioo 0 (width U)) * flatVolume U (column U A I) =
      volume I * flatVolume U (column U A (Ioo 0 (width U))) := by
    rcases le_total a r with h|h
    · exact u.flat_rectangle ha hi measurableSet_Ioo hs (inner_subset u.pos (hv.le.trans h))
    exact v.flat_rectangle ha hi measurableSet_Ioo
      (hs.trans (Ioo_subset_Ioo (neg_le_neg h) h)) (inner_subset v.pos hv.le)
  have h₀ := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hw)).ne'
  have h₁ : volume (Ioo 0 (width U)) ≠ ∞ := by simp
  rw [area,smul_apply,smul_eq_mul,Measure.map_apply_of_aemeasurable hm ha,
    Measure.restrict_apply' (slab_meas U measurableSet_Ioo),mul_assoc,
    mul_comm _ (volume I),← column,← he,ENNReal.inv_mul_cancel_left h₀ h₁]

theorem flat_product (hb : b < r) :
    ((flatVolume U).restrict (slab U (Ioo 0 b))).map (coords U) =
      (area U).prod (volume.restrict (Ioo 0 b)) := by
  let := u.flat_finite hb
  have hs := inner_subset u.pos hb.le
  have hm : ContinuousOn (coords U) (slab U (Ioo 0 b)) :=
    (u.proj_cont hs).prodMk (depth_cont U).continuousOn
  apply Measure.ext_prod
  intro A I ha hi
  rw [Measure.map_apply_of_aemeasurable (hm.aemeasurable (slab_meas U measurableSet_Ioo)) (ha.prod hi),
    Measure.restrict_apply' (slab_meas U measurableSet_Ioo),Measure.prod_prod,
    Measure.restrict_apply hi,← u.flat_column ha (hi.inter measurableSet_Ioo)
      (inter_subset_right.trans hs)]
  congr 1
  ext x
  simp [coords,column,slab,and_assoc]

theorem integral_coords (hb : b < r) (F : E × ℝ → ℝ)
    (hf : AEStronglyMeasurable F ((area U).prod (volume.restrict (Ioo 0 b)))) :
    (∫ z, F z ∂(area U).prod (volume.restrict (Ioo 0 b))) =
      ∫ x in slab U (Ioo 0 b), weight U x * F (coords U x) := by
  have hs := inner_subset u.pos hb.le
  have hm : ContinuousOn (coords U) (slab U (Ioo 0 b)) :=
    (u.proj_cont hs).prodMk (depth_cont U).continuousOn
  have hw : ContinuousOn (weight U) (slab U (Ioo 0 b)) :=
    fun _ hx ↦ (u.weight_cont (abs_lt.mpr (hs hx))).continuousWithinAt
  have hi := slab_meas U (I := Ioo 0 b) measurableSet_Ioo
  rw [← u.flat_product hb] at hf ⊢
  rw [integral_map (hm.aemeasurable hi) hf,flatVolume,restrict_withDensity hi,
    integral_withDensity_eq_integral_toReal_smul₀ (hw.aemeasurable hi).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun hi
  intro x hx
  dsimp only
  rw [ENNReal.toReal_ofReal (u.weight_pos (abs_lt.mpr (hs hx))).le,smul_eq_mul]

theorem normal_integral (hb : b < r) (F : E → ℝ)
    (hf : AEStronglyMeasurable (fun z : E × ℝ ↦ jac U z.1 z.2 * F (along U z.1 z.2))
      ((area U).prod (volume.restrict (Ioo 0 b)))) :
    (∫ x in slab U (Ioo 0 b), F x) =
      ∫ z, jac U z.1 z.2 * F (along U z.1 z.2) ∂(area U).prod (volume.restrict (Ioo 0 b)) := by
  rw [u.integral_coords hb _ hf]
  apply setIntegral_congr_fun (slab_meas U measurableSet_Ioo)
  intro x hx
  have hp := u.front_jac_pos (nearest u.ne x).1 (abs_lt.mpr (inner_subset u.pos hb.le hx))
  simp only [coords,weight,recover u.opened u.regular u.ne,inv_mul_cancel_left₀ hp.ne']

end Tube
end SinkhornBoundary.Collar
