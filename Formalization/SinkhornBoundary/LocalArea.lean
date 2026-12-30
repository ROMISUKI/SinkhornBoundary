module

public import Formalization.SinkhornBoundary.SurfaceMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! ## From local volume distortion to an integral change of variables -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SinkhornBoundary

def MassRatio (b : ℝ) (u v : ℝ≥0∞) : Prop :=
  u ≤ ENNReal.ofReal b * v ∧ v ≤ ENNReal.ofReal b * u

namespace MassRatio

variable {a b : ℝ} {u v w u' v' : ℝ≥0∞}

theorem symm (h : MassRatio a u v) : MassRatio a v u := ⟨h.2,h.1⟩

theorem mono (h : MassRatio a u v) (hab : a ≤ b) : MassRatio b u v :=
  ⟨h.1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hab) _),
    h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hab) _)⟩

theorem trans (h : MassRatio a u v) (k : MassRatio b v w) (ha : 0 ≤ a) :
    MassRatio (a*b) u w := by
  unfold MassRatio
  rw [ENNReal.ofReal_mul ha,mul_assoc,mul_comm (ENNReal.ofReal a) (ENNReal.ofReal b),mul_assoc]
  exact ⟨h.1.trans (mul_le_mul_right k.1 _),k.2.trans (mul_le_mul_right h.2 _)⟩

theorem scale (h : MassRatio a u v) (d : ℝ≥0∞) : MassRatio a (d*u) (d*v) := by
  unfold MassRatio
  rw [mul_left_comm _ d,mul_left_comm (ENNReal.ofReal a) d]
  exact ⟨mul_le_mul_right h.1 _,mul_le_mul_right h.2 _⟩

theorem add (h : MassRatio a u v) (k : MassRatio a u' v') : MassRatio a (u+u') (v+v') := by
  unfold MassRatio
  rw [mul_add,mul_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem eq (h : ∀ a : ℝ, 1 < a → MassRatio a u v) : u = v := by
  have ht (x : ℝ≥0∞) :
      Tendsto (fun a : ℝ => ENNReal.ofReal a*x) (𝓝[>] 1) (𝓝 x) := by
    have hc : ContinuousAt (fun z : ℝ≥0∞ => z*x) (ENNReal.ofReal 1) :=
      ENNReal.continuousAt_mul_const (.inr (by simp))
    simpa only [ENNReal.ofReal_one,one_mul,Function.comp_def] using
      (hc.comp (x := (1:ℝ)) ENNReal.continuous_ofReal.continuousAt).continuousWithinAt
        (s := Ioi 1) |>.tendsto
  have he : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a := self_mem_nhdsWithin
  exact le_antisymm (ge_of_tendsto (ht _) (he.mono fun a ha => (h a ha).1))
    (ge_of_tendsto (ht _) (he.mono fun a ha => (h a ha).2))

end MassRatio

theorem choose_distortion {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ∃ a : ℝ, 1 < a ∧ a^n ≤ b := by
  have ht : Tendsto (fun a : ℝ => a^n) (𝓝[>] 1) (𝓝 1) := by
    simpa only [one_pow] using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun a : ℝ => a^n) (𝓝 1) (𝓝 (1^n)) from tendsto_id.pow n) (s := Ioi 1))
  have he : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a := self_mem_nhdsWithin
  exact (he.and (ht.eventually (ge_mem_nhds hb))).exists

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ σ : Measure X} {b : ℝ}

theorem compact_ratio [CompactSpace X]
    (h : ∀ p : X, ∃ u ∈ 𝓝 p, ∀ s ⊆ u, MeasurableSet s → MassRatio b (μ s) (σ s)) :
    ∀ s, MeasurableSet s → MassRatio b (μ s) (σ s) := by
  let P (s : Set X) := ∃ u : Set X, s ⊆ u ∧ MeasurableSet u ∧
    ∀ t ⊆ u, MeasurableSet t → MassRatio b (μ t) (σ t)
  suffices P univ by
    obtain ⟨u,hu,_,hp⟩ := this
    exact fun s => hp s ((subset_univ _).trans hu)
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · refine ⟨∅,Subset.rfl,MeasurableSet.empty,fun s hs _ => ?_⟩
    simp [eq_empty_of_subset_empty hs,MassRatio]
  · rintro s t hst ⟨u,hu,hm,hp⟩
    exact ⟨u,hst.trans hu,hm,hp⟩
  · rintro s t ⟨u,hu,hm,hp⟩ ⟨v,hv,hn,hq⟩
    refine ⟨u ∪ v,union_subset_union hu hv,hm.union hn,fun w hw hw' => ?_⟩
    have h₁ := hp (w ∩ u) inter_subset_right (hw'.inter hm)
    have h₂ := hq (w \ u) (fun _ hx => (hw hx.1).resolve_left hx.2) (hw'.diff hm)
    rw [← measure_inter_add_sdiff w hm,← measure_inter_add_sdiff (μ := σ) w hm]
    exact h₁.add h₂
  intro p _
  obtain ⟨u,hu,hp⟩ := h p
  exact ⟨interior u,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hu),
    interior u,Subset.rfl,isOpen_interior.measurableSet,fun s hs => hp s (hs.trans interior_subset)⟩

theorem density_ratio {J : X → ℝ} (hj : Continuous J) (hp : ∀ x, 0 < J x)
    (p : X) (hb : 1 < b) (μ : Measure X) :
    ∃ u ∈ 𝓝 p, ∀ s ⊆ u, MeasurableSet s →
      MassRatio b (ENNReal.ofReal (J p)*μ s) ((μ.withDensity fun x => ENNReal.ofReal (J x)) s) := by
  have h := lt_mul_of_one_lt_left (hp p) hb
  have h₁ : ∀ᶠ x in 𝓝 p, J p < b*J x := (continuous_const.mul hj).continuousAt.eventually
    (lt_mem_nhds h)
  have h₂ : ∀ᶠ x in 𝓝 p, J x < b*J p := hj.continuousAt.eventually (gt_mem_nhds h)
  refine ⟨_,h₁.and h₂,fun s hs hm => ?_⟩
  rw [withDensity_apply _ hm,← setLIntegral_const,MassRatio,← lintegral_const_mul _
    hj.measurable.ennreal_ofReal,← lintegral_const_mul _ measurable_const]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hb.le)]
    exact ENNReal.ofReal_le_ofReal (hs hx).1.le
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hb.le)]
  exact ENNReal.ofReal_le_ofReal (hs hx).2.le

variable [T2Space X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {K : Set X} {T : X → Y} {J : X → ℝ} {ν : Measure Y}

def LocalArea (μ : Measure X) (ν : Measure Y) (K : Set X) (T : X → Y) (p : X) (j : ℝ) :=
  ∀ b : ℝ, 1 < b → ∃ u ∈ 𝓝[K] p, ∀ s ⊆ u, MeasurableSet s →
    MassRatio b (ν (T '' s)) (ENNReal.ofReal j * μ s)

theorem area_comap (hk : IsCompact K) (hc : ContinuousOn T K) (hi : InjOn T K)
    (hj : ContinuousOn J K) (hp : ∀ p ∈ K, 0 < J p)
    (ha : ∀ p ∈ K, LocalArea μ ν K T p (J p)) :
    ν.comap (K.domRestrict T) =
      (μ.comap (Subtype.val : K → X)).withDensity (fun x => ENNReal.ofReal (J x)) := by
  let := isCompact_iff_compactSpace.mp hk
  have ht : MeasurableEmbedding (K.domRestrict T) :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))).measurableEmbedding
  have he := MeasurableEmbedding.subtype_coe hk.measurableSet
  have hJ : Continuous (fun x : K => J x) := continuousOn_iff_continuous_domRestrict.mp hj
  ext s hs
  apply MassRatio.eq
  intro b hb
  refine compact_ratio ?_ s hs
  intro p
  obtain ⟨a,ha₁,ha₂⟩ := choose_distortion hb 2
  obtain ⟨u,hu,hu'⟩ := ha p p.property a ha₁
  obtain ⟨v,hv,hv'⟩ := density_ratio hJ (fun x => hp x x.property) p ha₁
    (μ.comap (Subtype.val : K → X))
  have hmem : (Subtype.val : K → X) ⁻¹' u ∈ 𝓝 p := by
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact preimage_mem_comap hu
  refine ⟨_,inter_mem hmem hv,fun t htt htm => ?_⟩
  have hm := hu' (Subtype.val '' t) (image_subset_iff.mpr (htt.trans inter_subset_left))
    (he.measurableSet_image.mpr htm)
  rw [ht.comap_apply,domRestrict_eq,image_comp]
  have h := hv' t (htt.trans inter_subset_right) htm
  rw [he.comap_apply] at h
  exact (hm.trans h (zero_le_one.trans ha₁.le)).mono (by rwa [← sq])

theorem area_integral (hk : IsCompact K) (hc : ContinuousOn T K) (hi : InjOn T K)
    (hj : ContinuousOn J K) (hp : ∀ p ∈ K, 0 < J p)
    (ha : ∀ p ∈ K, LocalArea μ ν K T p (J p)) (g : Y → ℝ) :
    (∫ y in T '' K, g y ∂ν) = ∫ x in K, J x * g (T x) ∂μ := by
  let := isCompact_iff_compactSpace.mp hk
  have ht : MeasurableEmbedding (K.domRestrict T) :=
    ((continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
      (fun x y h => Subtype.ext (hi x.property y.property h))).measurableEmbedding
  have he := MeasurableEmbedding.subtype_coe hk.measurableSet
  have hJ : Continuous (fun x : K => J x) := continuousOn_iff_continuous_domRestrict.mp hj
  have hT : Set.range (K.domRestrict T) = T '' K := by
    rw [domRestrict_eq,range_comp,Subtype.range_coe]
  rw [← hT,← ht.map_comap,ht.integral_map,area_comap hk hc hi hj hp ha,
    integral_withDensity_eq_integral_toReal_smul₀ hJ.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← map_comap_subtype_coe hk.measurableSet,he.integral_map]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hp x x.property).le,smul_eq_mul]; rfl

end SinkhornBoundary
