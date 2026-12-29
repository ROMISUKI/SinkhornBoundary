module
public import Formalization.SinkhornBoundary.Supplement.ParallelShift
public import Mathlib.MeasureTheory.Group.LIntegral

/-! The inverse Jacobian removes all variation of volume along a normal
interval. We prove the product identity on arbitrary Borel rectangles by
integrating the overlap formula for two translated intervals. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U A : Set E} {I J : Set ℝ} {k : ℕ} {r t b : ℝ}

def slab (U : Set E) (I : Set ℝ) := depth U ⁻¹' I
def column (U A : Set E) (I : Set ℝ) := (foot U ⁻¹' A) ∩ slab U I
def overlap (U A : Set E) (I J : Set ℝ) (t : ℝ) :=
  column U A I ∩ {x | depth U x + t ∈ J}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def flatVolume (U : Set E) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (weight U x))

instance flat_sigma (U : Set E) : SigmaFinite (flatVolume U) := by
  unfold flatVolume; infer_instance

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem slab_meas (U : Set E) (hi : MeasurableSet I) : MeasurableSet (slab U I) :=
  hi.preimage (depth_cont U).measurable

theorem overlap_integral (U A : Set E) (I : Set ℝ) (hj : MeasurableSet J) :
    (∫⁻ t, flatVolume U (overlap U A I J t)) =
      volume J * flatVolume U (column U A I) := by
  let F := fun t x ↦ J.indicator (1 : ℝ → ℝ≥0∞) (depth U x+t)
  let μ := (flatVolume U).restrict (column U A I)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hj).comp
      (((depth_cont U).measurable.comp measurable_snd).add measurable_fst)
  have he (t) : flatVolume U (overlap U A I J t) = ∫⁻ x, F t x ∂μ := by
    have hs : MeasurableSet {x | depth U x+t ∈ J} :=
      hj.preimage ((depth_cont U).measurable.add_const _)
    rw [overlap,inter_comm,← Measure.restrict_apply hs,← lintegral_indicator_one hs]
    apply lintegral_congr
    intro x
    by_cases hx : depth U x+t ∈ J <;> simp [F,indicator,hx]
  have ht (x) : ∫⁻ t, F t x = volume J :=
    (lintegral_add_left_eq_self (μ := volume) (J.indicator 1) (depth U x)).trans
      (lintegral_indicator_one hj)
  simp_rw [he]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  simp_rw [ht]
  rw [lintegral_const,show μ univ = _ from Measure.restrict_apply_univ _]

namespace Tube

variable (u : Tube k U r)
include u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem proj_cont (hi : I ⊆ Ioo (-r) r) : ContinuousOn (foot U) (slab U I) :=
  fun _ hx ↦ (u.proj _ (abs_lt.mpr (hi hx))).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ E] in
theorem column_meas (ha : MeasurableSet A) (hi : MeasurableSet I) (hs : I ⊆ Ioo (-r) r) :
    MeasurableSet (column U A I) := by
  classical
  let f := (slab U I).piecewise (foot U) (fun _ ↦ (0:E))
  have hf : Measurable f :=
    (u.proj_cont hs).measurable_piecewise continuousOn_const (slab_meas U hi)
  have he : column U A I = f ⁻¹' A ∩ slab U I := by
    ext x
    by_cases hx : x ∈ slab U I <;> simp [column,f,hx]
  rw [he]
  exact (hf ha).inter (slab_meas U hi)

omit [MeasurableSpace E] [BorelSpace E] in
theorem shift_overlap (hs : I ⊆ Ioo (-r) r) (hs' : J ⊆ Ioo (-r) r) (A : Set E) (t : ℝ) :
    shift U t '' overlap U A I J t = overlap U A J I (-t) := by
  ext x
  constructor
  · rintro ⟨y,⟨⟨ha,hi⟩,hj⟩,rfl⟩
    obtain ⟨hf,hd⟩ := u.shifted (x := y) (t := t) (abs_lt.mpr (hs' hj))
    refine ⟨⟨show foot U (shift U t y) ∈ A from hf.symm ▸ ha,
      show depth U (shift U t y) ∈ J by rwa [hd]⟩,?_⟩
    change depth U (shift U t y) + -t ∈ I
    rwa [hd,add_neg_cancel_right]
  · rintro ⟨⟨ha,hj⟩,hi⟩
    have hh := abs_lt.mpr (hs hi)
    obtain ⟨hf,hd⟩ := u.shifted (x := x) (t := -t) hh
    refine ⟨shift U (-t) x,⟨⟨show foot U (shift U (-t) x) ∈ A from hf.symm ▸ ha,
      show depth U (shift U (-t) x) ∈ I by rwa [hd]⟩,?_⟩,by simpa using u.shift_inv hh⟩
    change depth U (shift U (-t) x) + t ∈ J
    rwa [hd,neg_add_cancel_right]

theorem overlap_volume (ha : MeasurableSet A) (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hs : I ⊆ Ioo (-r) r) (hs' : J ⊆ Ioo (-r) r) (t : ℝ) :
    flatVolume U (overlap U A I J t) = flatVolume U (overlap U A J I (-t)) := by
  let S := overlap U A I J t
  have hm : MeasurableSet S := (u.column_meas ha hi hs).inter
    (hj.preimage ((depth_cont U).measurable.add_const t))
  have hd : ∀ x ∈ S, HasFDerivWithinAt (shift U t) (stretch U x t) S x :=
    fun x hx ↦ (u.regular_shift (x := x) (abs_lt.mpr (hs hx.1.2)) t).hasFDerivWithinAt
  have hleft : LeftInvOn (shift U (-t)) (shift U t) S :=
    fun x hx ↦ u.shift_inv (abs_lt.mpr (hs' hx.2))
  rw [← u.shift_overlap hs hs',flatVolume,withDensity_apply',withDensity_apply',
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hleft.injOn]
  apply setLIntegral_congr_fun hm
  intro x hx
  have hx' : |depth U x| < r := abs_lt.mpr (hs hx.1.2)
  have ht : |depth U x+t| < r := abs_lt.mpr (hs' hx.2)
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal (u.weight_shift hx' ht).symm

theorem flat_rectangle (ha : MeasurableSet A) (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hs : I ⊆ Ioo (-r) r) (hs' : J ⊆ Ioo (-r) r) :
    volume J * flatVolume U (column U A I) = volume I * flatVolume U (column U A J) := by
  rw [← overlap_integral U A I hj,← overlap_integral U A J hi]
  simp_rw [u.overlap_volume ha hi hj hs hs']
  exact lintegral_neg_eq_self (fun t ↦ flatVolume U (overlap U A J I t))

end Tube
end SinkhornBoundary.Collar
