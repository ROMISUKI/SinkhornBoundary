module

public import Formalization.SinkhornBoundary.WindowShift
public import Formalization.SinkhornBoundary.ChordEnergy

/-! ## Displacement coordinates in a bounded domain -/

@[expose] public section
noncomputable section

open Set MeasureTheory Module
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E} {x : E}
  {F : E × E → ℝ} {h : ℝ}

def shiftRegion (U : Set E) (h : ℝ) := {z : E × E | z.1 ∈ U ∧ z.1+h • z.2 ∈ U}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shiftRegion_open (ho : IsOpen U) (h : ℝ) : IsOpen (shiftRegion U h) :=
  (ho.preimage continuous_fst).inter (ho.preimage (continuous_fst.add (continuous_const.smul continuous_snd)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shiftRegion_compact (hk : IsCompact (closure U)) (hh : 0 < h) :
    IsCompact (shiftRegion (closure U) h) := by
  let G := fun z : E × E => (z.1,h⁻¹ • (z.2-z.1))
  have he : shiftRegion (closure U) h = G '' (closure U ×ˢ closure U) := by
    ext z
    refine ⟨fun hz => ⟨(z.1,z.1+h • z.2),hz,?_⟩,?_⟩
    · simp [G,inv_smul_smul₀ hh.ne']
    rintro ⟨y,hy,rfl⟩
    simpa only [G,shiftRegion,mem_ofPred_eq,smul_inv_smul₀ hh.ne',add_sub_cancel] using
      (show y.1 ∈ closure U ∧ y.2 ∈ closure U from hy)
  rw [he]
  exact (hk.prod hk).image (by unfold G; fun_prop)

theorem shiftRegion_int (ho : IsOpen U) (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hc : ContinuousOn F (shiftRegion (closure U) h)) :
    Integrable ((shiftRegion U h).indicator F) (volume.prod volume) := by
  apply IntegrableOn.integrable_indicator _ (shiftRegion_open ho _).measurableSet
  exact (hc.integrableOn_compact (shiftRegion_compact hb.isCompact_closure hh)).mono_set
    (fun _ hz => ⟨subset_closure hz.1,subset_closure hz.2⟩)

def stepIntegral (U : Set E) (h : ℝ) (F : E × E → ℝ) (x : E) :=
  ∫ u in {u | x+h • u ∈ U}, F (x,u)

omit [FiniteDimensional ℝ E] in
theorem step_meas (ho : IsOpen U) (h : ℝ) (x : E) : MeasurableSet {u | x+h • u ∈ U} :=
  (ho.preimage (show Continuous (fun u => x+h • u) by fun_prop)).measurableSet

theorem step_integral (ho : IsOpen U) (hh : 0 < h) (x : E) (F : E × E → ℝ) :
    stepIntegral U h F x = (∫ y in U, F (x,h⁻¹ • (y-x))) / h^finrank ℝ E := by
  let G := U.indicator (fun y => F (x,h⁻¹ • (y-x)))
  have he (u : E) : {u | x+h • u ∈ U}.indicator (fun u => F (x,u)) u = G (x+h • u) := by
    by_cases hu : x+h • u ∈ U <;> simp [G,indicator,hu,inv_smul_smul₀ hh.ne']
  rw [stepIntegral,← integral_indicator (step_meas ho h x)]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => G (x+z)) h (hR := hh.le),
    integral_add_left_eq_self G,smul_eq_mul,div_eq_inv_mul]
  unfold G
  rw [integral_indicator ho.measurableSet]

theorem step_int (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hc : ContinuousOn F (shiftRegion (closure U) h)) (hx : x ∈ closure U) :
    IntegrableOn (fun u => F (x,u)) {u | x+h • u ∈ U} := by
  have hk : IsCompact {u | x+h • u ∈ closure U} := by
    have he : {u | x+h • u ∈ closure U} = (fun y => h⁻¹ • (y-x)) '' closure U := by
      ext u
      refine ⟨fun hu => ⟨x+h • u,hu,by simp [inv_smul_smul₀ hh.ne']⟩,?_⟩
      rintro ⟨y,hy,rfl⟩
      simpa [smul_inv_smul₀ hh.ne'] using hy
    rw [he]
    exact hb.isCompact_closure.image (by fun_prop)
  have hf : ContinuousOn (fun u => F (x,u)) {u | x+h • u ∈ closure U} :=
    hc.comp (f := fun u => (x,u)) (by fun_prop) (fun _ hu => ⟨hx,hu⟩)
  exact (hf.integrableOn_compact hk).mono_set fun _ hu => subset_closure hu

theorem step_swap (ho : IsOpen U) (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hc : ContinuousOn F (shiftRegion (closure U) h)) :
    (∫ x in U, stepIntegral U h F x) = ∫ u, ∫ x in chordWindow U (h • u), F (x,u) := by
  let G := (shiftRegion U h).indicator F
  have hi := shiftRegion_int ho hb hh hc
  have he (x : E) : U.indicator (stepIntegral U h F) x = ∫ u, G (x,u) := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,stepIntegral,← integral_indicator (step_meas ho h x)]
      apply integral_congr_ae
      filter_upwards with u
      have he : (x,u) ∈ shiftRegion U h ↔ u ∈ {u | x+h • u ∈ U} :=
        ⟨fun hz => hz.2,fun hu => ⟨hx,hu⟩⟩
      by_cases hu : u ∈ {u | x+h • u ∈ U}
      · exact (indicator_of_mem hu _).trans (indicator_of_mem (he.mpr hu) _).symm
      exact (indicator_of_notMem hu _).trans (indicator_of_notMem (mt he.mp hu) _).symm
    simp [G,indicator,shiftRegion,hx]
  rw [← integral_indicator ho.measurableSet]
  simp_rw [he]
  rw [integral_integral_swap (f := fun x u => G (x,u)) hi]
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_indicator (window_open ho _).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ chordWindow U (h • u)
  · exact (indicator_of_mem (show (x,u) ∈ shiftRegion U h from hx) _).trans
      (indicator_of_mem hx (fun x => F (x,u))).symm
  exact (indicator_of_notMem (show (x,u) ∉ shiftRegion U h from hx) _).trans
    (indicator_of_notMem hx _).symm

theorem step_int_outer (ho : IsOpen U) (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hc : ContinuousOn F (shiftRegion (closure U) h)) : IntegrableOn (stepIntegral U h F) U := by
  have hi := shiftRegion_int ho hb hh hc
  apply (hi.integral_prod_left.integrableOn).congr_fun _ ho.measurableSet
  intro x hx
  rw [stepIntegral,← integral_indicator (step_meas ho h x)]
  apply integral_congr_ae
  filter_upwards with u
  have he : (x,u) ∈ shiftRegion U h ↔ u ∈ {u | x+h • u ∈ U} :=
    ⟨fun hz => hz.2,fun hu => ⟨hx,hu⟩⟩
  by_cases hu : u ∈ {u | x+h • u ∈ U}
  · rw [indicator_of_mem (he.mpr hu),indicator_of_mem hu]
  rw [indicator_of_notMem (mt he.mp hu),indicator_of_notMem hu]

theorem step_reverse (ho : IsOpen U) (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hc : ContinuousOn F (shiftRegion (closure U) h)) :
    (∫ x in U, stepIntegral U h (fun z => F (z.1+h • z.2,-z.2)) x) =
    ∫ x in U, stepIntegral U h F x := by
  let G := fun z : E × E => F (z.1,h⁻¹ • (z.2-z.1))
  have hg : ContinuousOn G (closure U ×ˢ closure U) := by
    refine hc.comp (f := fun z : E × E => (z.1,h⁻¹ • (z.2-z.1))) (by fun_prop) ?_
    intro z hz
    exact ⟨hz.1,by simpa [smul_inv_smul₀ hh.ne'] using hz.2⟩
  have hi : Integrable G ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact (hg.integrableOn_compact (hb.isCompact_closure.prod hb.isCompact_closure)).mono_set
      (prod_mono subset_closure subset_closure)
  simp_rw [step_integral ho hh]
  have he (x y : E) : F (x+h • (h⁻¹ • (y-x)),-(h⁻¹ • (y-x))) = G (y,x) := by
    simp [G,smul_inv_smul₀ hh.ne',← smul_neg]
  simp_rw [he,integral_div]
  exact congrArg (· / h^finrank ℝ E) (integral_integral_swap (f := fun x y => G (x,y)) hi).symm

end SinkhornBoundary
