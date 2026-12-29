module

public import Formalization.SinkhornBoundary.InteriorBall
public import Formalization.SinkhornBoundary.Radial
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! ## Surface measure on a regular domain

The ambient Hausdorff measure uses diameter to the power d−1. We use
Mathlib's normalization by Lebesgue measure on a Euclidean plane. A local change
of coordinates with identity differential flattens the boundary. Its
inverse yields local finiteness and its forward map gives full support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Module Set Filter Metric
open scoped ENNReal Topology NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {p : E} {F : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem defining_zero (ho : IsOpen U) (hp : p ∈ frontier U) (hc : ContinuousAt F p)
    (he : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x) : F p = 0 := by
  refine le_antisymm (le_of_not_gt fun h => hp.2 (ho.interior_eq.symm ▸ he.self_of_nhds.mpr h)) ?_
  by_contra! h
  obtain ⟨x,hx,ht⟩ := ((mem_closure_iff_frequently.mp hp.1).and_eventually
    (he.and (hc.eventually (gt_mem_nhds h)))).exists
  exact (ht.1.mp hx).not_ge ht.2.le

theorem defining_frontier (ho : IsOpen U) (hc : ContDiffAt ℝ 2 F p)
    (hn : fderiv ℝ F p ≠ 0) (he : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier U ↔ F x = 0 := by
  filter_upwards [hc.eventually (by norm_num),eventually_eventually_nhds.mpr he,
    (hc.continuousAt_fderiv (by norm_num)).eventually (isOpen_ne.mem_nhds hn)] with x hcx hx hn'
  refine ⟨fun hp => defining_zero ho hp hcx.continuousAt hx,fun h => ⟨?_,?_⟩⟩
  · have hne : (fderiv ℝ F x).toLinearMap ≠ 0 := fun h =>
      hn' (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
    have hs := (hcx.hasStrictFDerivAt_fderiv (by norm_num)).map_nhds_eq_of_surj
      (Module.Dual.range_eq_top_of_ne_zero hne)
    have hfr : ∃ᶠ y in 𝓝 x, 0 < F y := by
      rw [← frequently_map,hs,h]
      exact mem_closure_iff_frequently.mp (show (0:ℝ) ∈ closure (Ioi 0) by
        rw [closure_Ioi]; exact self_mem_Ici)
    exact mem_closure_iff_frequently.mpr ((hfr.and_eventually hx).mono fun _ ht => ht.2.mpr ht.1)
  · rw [ho.interior_eq]
    exact fun hxu => (hx.self_of_nhds.mp hxu).ne' h

theorem flatten (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    ∃ (P : Submodule ℝ E) (φ : E → E), finrank ℝ P = finrank ℝ E - 1 ∧ φ p = 0 ∧
      HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ E) p ∧
      ∀ᶠ x in 𝓝 p, x ∈ frontier U ↔ φ x ∈ P := by
  obtain ⟨F,hc,hn,he⟩ := hd p hp
  let D := fderiv ℝ F p
  have hD : D.toLinearMap ≠ 0 := fun h =>
    hn (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  obtain ⟨v,hv⟩ := LinearMap.surjective hD 1
  change D v = 1 at hv
  let φ := fun x => (x-p) + (F x - (D x-D p)) • v
  have h₀ := defining_zero ho hp hc.continuousAt he
  refine ⟨D.ker,φ,?_,by simp [φ,h₀],?_,?_⟩
  · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hD
    change finrank ℝ (LinearMap.ker D.toLinearMap) = _
    rw [← h,Nat.add_sub_cancel]
  · have hf : HasStrictFDerivAt F D p := hc.hasStrictFDerivAt_fderiv (by norm_num)
    have hg := (hf.sub (D.hasStrictFDerivAt.sub_const (D p))).smul_const v
    have hh := ((hasStrictFDerivAt_id (𝕜 := ℝ) p).sub_const p).add hg
    convert hh using 1
    · rfl
    · ext u
      simp
  · filter_upwards [defining_frontier ho hc hn he] with x hx
    rw [hx,show φ x ∈ D.ker ↔ D (φ x) = 0 from Iff.rfl]
    unfold φ
    rw [map_add,map_sub,map_smul,smul_eq_mul,hv,mul_one]
    ring_nf

variable [MeasurableSpace E] [BorelSpace E]

def surfaceDim (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℕ :=
  finrank ℝ E - 1

def areaFactor (k : ℕ) : ℝ≥0∞ :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin k))) μH[k]

def surfaceMeasure (U : Set E) : Measure E :=
  areaFactor (surfaceDim E) • (μH[(surfaceDim E : ℝ)] : Measure E).restrict (frontier U)

theorem areaFactor_pos (k : ℕ) : 0 < areaFactor k :=
  ENNReal.coe_pos.mpr (pos_of_ne_zero
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero k))

theorem areaFactor_finite (k : ℕ) : areaFactor k ≠ ∞ := ENNReal.coe_ne_top

omit [FiniteDimensional ℝ E] in
theorem surfaceMeasure_eq (U : Set E) :
    surfaceMeasure U = (μHE[surfaceDim E] : Measure E).restrict (frontier U) := by
  rw [Measure.euclideanHausdorffMeasure_def,Measure.restrict_smul,ENNReal.smul_def]
  rfl

theorem plane_measure (P : Submodule ℝ E) {d : ℕ} (hd : finrank ℝ P = d)
    (r : ℝ) (hr : 0 < r) :
    0 < μH[(d:ℝ)] (ball (0:E) r ∩ (P:Set E)) ∧
      μH[(d:ℝ)] (ball (0:E) r ∩ (P:Set E)) < ∞ := by
  subst d
  have h : (Subtype.val : P → E) '' ball 0 r = ball (0:E) r ∩ (P:Set E) := by
    ext x
    simp only [mem_image,mem_inter_iff,mem_ball,dist_zero_right]
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ ⟨hy,y.property⟩,fun hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩⟩
  have hi : Isometry (Subtype.val : P → E) := fun _ _ => rfl
  rw [← h,hi.hausdorffMeasure_image (.inl (by positivity))]
  exact ⟨isOpen_ball.measure_pos _ (nonempty_ball.mpr hr),measure_ball_lt_top⟩

theorem surface_local (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    let μ : Measure E := μH[(surfaceDim E:ℝ)]
    μ.FiniteAtFilter (𝓝[frontier U] p) ∧
      ∀ s ∈ 𝓝 p, 0 < μ (s ∩ frontier U) := by
  let μ : Measure E := μH[(surfaceDim E:ℝ)]
  obtain ⟨P,φ,hP,h₀,hφ,hw⟩ := flatten ho hd hp
  have h : HasStrictFDerivAt φ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) p := hφ
  let ψ := h.localInverse φ (ContinuousLinearEquiv.refl ℝ E) p
  have hinv : ∀ᶠ x in 𝓝 p, ψ (φ x) = x := h.eventually_left_inverse
  have hdim : 0 ≤ (surfaceDim E:ℝ) := by positivity
  constructor
  · obtain ⟨K,s,hs,hψ⟩ := h.to_localInverse.exists_lipschitzOnWith
    let A := ball (0:E) 1 ∩ (P:Set E)
    have hA : μ A < ∞ := (plane_measure P hP 1 zero_lt_one).2
    refine ⟨ψ '' (s ∩ A),?_,?_⟩
    · have ht : φ ⁻¹' ball (0:E) 1 ∈ 𝓝 p :=
        hφ.continuousAt.preimage_mem_nhds (by rw [h₀]; exact ball_mem_nhds _ zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hinv,
        mem_nhdsWithin_of_mem_nhds hw,mem_nhdsWithin_of_mem_nhds ht,
        mem_nhdsWithin_of_mem_nhds (hφ.continuousAt.preimage_mem_nhds hs)] with x hx hi he hb hs'
      exact ⟨φ x,⟨hs',hb,he.mp hx⟩,hi⟩
    · refine lt_of_le_of_lt ((hψ.mono (inter_subset_left (t := A))).hausdorffMeasure_image_le hdim) ?_
      have hs' : μ (s ∩ A) < ∞ := (measure_mono inter_subset_right).trans_lt hA
      rw [ENNReal.rpow_natCast]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs'
  · intro s hs
    obtain ⟨K,t,ht,hl⟩ := hφ.exists_lipschitzOnWith
    let B := s ∩ t ∩ {x | x ∈ frontier U ↔ φ x ∈ P}
    have hB : φ '' B ∈ 𝓝 (0:E) := by
      rw [← h₀,← h.map_nhds_eq_of_equiv]
      exact image_mem_map (inter_mem (inter_mem hs ht) hw)
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hB
    have he : ball (0:E) r ∩ (P:Set E) ⊆ φ '' (B ∩ frontier U) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hr' hy.1
      exact ⟨x,⟨hx,hx.2.mpr hy.2⟩,rfl⟩
    have hlt : 0 < μ (φ '' (B ∩ frontier U)) :=
      (plane_measure P hP r hr).1.trans_le (measure_mono he)
    have hl' : LipschitzOnWith K φ (B ∩ frontier U) := hl.mono (fun _ hx => hx.1.1.2)
    exact (ENNReal.mul_pos_iff.mp (hlt.trans_le (hl'.hausdorffMeasure_image_le hdim))).2.trans_le
      (measure_mono fun _ hx => ⟨hx.1.1.1,hx.2⟩)

theorem surface_finite (ho : IsOpen U) (hb : Bornology.IsBounded U) (hd : RegularBoundary U) :
    IsFiniteMeasure (surfaceMeasure U) := by
  have hk := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h : μH[(surfaceDim E:ℝ)] (frontier U) < ∞ :=
    hk.measure_lt_top_of_nhdsWithin fun _ hp => (surface_local ho hd hp).1
  constructor
  rw [surfaceMeasure,smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (areaFactor_finite _)) h

omit [FiniteDimensional ℝ E] in
theorem surface_ae (U : Set E) : ∀ᵐ x ∂surfaceMeasure U, x ∈ frontier U :=
  Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _

theorem surface_open_pos (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U)
    {s : Set E} (hs : IsOpen s) (hps : p ∈ s) : 0 < surfaceMeasure U s := by
  rw [surfaceMeasure,smul_apply,smul_eq_mul,Measure.restrict_apply hs.measurableSet]
  exact ENNReal.mul_pos (areaFactor_pos _).ne' ((surface_local ho hd hp).2 s (hs.mem_nhds hps)).ne'

end SinkhornBoundary
