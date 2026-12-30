module

public import Formalization.NonAffineSinkhorn.Push

/-! Support inclusions preserve all attainable values. In particular the
ambient problem includes every coupling of the zero-extended laws. -/
@[expose] public noncomputable section
open MeasureTheory InformationTheory Set Function Filter
namespace NonAffineSinkhorn
variable {X Y V W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableSpace W] {p : X → V} {q : Y → W}
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}

theorem kl_embedding (hp : MeasurableEmbedding p)
    (α β : Measure X) [IsProbabilityMeasure α] [IsFiniteMeasure β] :
    klDiv (α.map p) (β.map p) = klDiv α β := by
  have : Nonempty X := α.nonempty_of_neZero
  apply (klDiv_map_le α β hp.measurable).antisymm
  have he := klDiv_map_le (α.map p) (β.map p) hp.measurable_invFun
  rwa [Measure.map_map hp.measurable_invFun hp.measurable,
    Measure.map_map hp.measurable_invFun hp.measurable,
    hp.leftInverse_invFun.id,Measure.map_id,Measure.map_id] at he

theorem map_margins (hp : MeasurableEmbedding p) (hq : MeasurableEmbedding q) :
    Margins (μ.map p) (ν.map q) (γ.map (Prod.map p q)) ↔ Margins μ ν γ := by
  have h₁ : (γ.map (Prod.map p q)).map Prod.fst = (γ.map Prod.fst).map p := by
    rw [Measure.map_map measurable_fst (hp.prodMap hq).measurable,
      Measure.map_map hp.measurable measurable_fst]; rfl
  have h₂ : (γ.map (Prod.map p q)).map Prod.snd = (γ.map Prod.snd).map q := by
    rw [Measure.map_map measurable_snd (hp.prodMap hq).measurable,
      Measure.map_map hq.measurable measurable_snd]; rfl
  constructor
  · intro h
    exact ⟨hp.map_injective (h₁.symm.trans h.fst),hq.map_injective (h₂.symm.trans h.snd)⟩
  · intro h
    exact ⟨h₁.trans (congrArg _ h.fst),h₂.trans (congrArg _ h.snd)⟩

theorem lift_margins (hp : MeasurableEmbedding p) (hq : MeasurableEmbedding q)
    {δ : Measure (V × W)} (h : Margins (μ.map p) (ν.map q) δ) :
    ∃ γ, Margins μ ν γ ∧ γ.map (Prod.map p q) = δ := by
  have h₁ : ∀ᵐ z ∂δ, z.1 ∈ range p := by
    apply ae_of_ae_map (p := fun x => x ∈ range p) measurable_fst.aemeasurable
    rw [h.fst,hp.ae_map_iff]
    exact ae_of_all _ (fun x => mem_range_self _)
  have h₂ : ∀ᵐ z ∂δ, z.2 ∈ range q := by
    apply ae_of_ae_map (p := fun y => y ∈ range q) measurable_snd.aemeasurable
    rw [h.snd,hq.ae_map_iff]
    exact ae_of_all _ (fun x => mem_range_self _)
  have he : (δ.comap (Prod.map p q)).map (Prod.map p q) = δ := by
    rw [(hp.prodMap hq).map_comap,Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [h₁,h₂] with z hx hy
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨(x,y),Prod.ext hx hy⟩
  exact ⟨_,(map_margins hp hq).mp (he.symm ▸ h),he⟩

theorem transport_embed (μ : Measure X) (ν : Measure Y) (hp : MeasurableEmbedding p)
    (hq : MeasurableEmbedding q) (c : V × W → ℝ) :
    transport (μ.map p) (ν.map q) c = transport μ ν (c ∘ Prod.map p q) := by
  apply congrArg sInf
  apply Set.Subset.antisymm
  · rintro _ ⟨δ,h,hi,rfl⟩
    obtain ⟨γ,hm,rfl⟩ := lift_margins hp hq h
    exact ⟨γ,hm,(hp.prodMap hq).integrable_map_iff.mp hi,((hp.prodMap hq).integral_map c).symm⟩
  rintro _ ⟨γ,hm,hi,rfl⟩
  exact ⟨_,(map_margins hp hq).mpr hm,(hp.prodMap hq).integrable_map_iff.mpr hi,
    (hp.prodMap hq).integral_map c⟩

theorem cost_embed (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hp : MeasurableEmbedding p) (hq : MeasurableEmbedding q)
    (c : V × W → ℝ) (ε : ℝ) :
    cost (μ.map p) (ν.map q) c ε = cost μ ν (c ∘ Prod.map p q) ε := by
  have he (γ : Measure (X × Y)) (hm : Margins μ ν γ) :
      klDiv (γ.map (Prod.map p q)) ((μ.map p).prod (ν.map q)) = klDiv γ (μ.prod ν) := by
    have := hm.prob
    rw [Measure.map_prod_map μ ν hp.measurable hq.measurable,kl_embedding (hp.prodMap hq)]
  apply congrArg sInf
  apply Set.Subset.antisymm
  · rintro _ ⟨δ,h,rfl⟩
    change FinitePlan _ _ _ δ at h
    obtain ⟨γ,hm,rfl⟩ := lift_margins hp hq h.toMargins
    refine ⟨γ,show FinitePlan _ _ _ γ from
      ⟨hm,(hp.prodMap hq).integrable_map_iff.mp h.int,(he γ hm) ▸ h.kl⟩,?_⟩
    rw [objective,objective,he γ hm,(hp.prodMap hq).integral_map]
    rfl
  rintro _ ⟨γ,h,rfl⟩
  change FinitePlan _ _ _ γ at h
  refine ⟨γ.map (Prod.map p q),show FinitePlan _ _ _ _ from
    ⟨(map_margins hp hq).mpr h.toMargins,(hp.prodMap hq).integrable_map_iff.mpr h.int,
      by rw [he γ h.toMargins]; exact h.kl⟩,?_⟩
  rw [objective,objective,he γ h.toMargins,(hp.prodMap hq).integral_map]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

theorem sinkhorn_embed (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : X → E} {g : Y → E} (hf : MeasurableEmbedding f)
    (hg : MeasurableEmbedding g) (ε : ℝ) :
    sinkhorn (μ.map f) (ν.map g) id id ε = sinkhorn μ ν f g ε := by
  rw [sinkhorn,cost_embed μ ν hf hg,cost_embed μ μ hf hf,cost_embed ν ν hg hg]
  rfl

attribute [local instance] Measure.Subtype.measureSpace
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

theorem extend_density {U : Set E} (hU : MeasurableSet U) (f : E → ℝ) :
    (weighted volume (fun x : U => f x.val)).map Subtype.val = weighted volume (U.indicator f) := by
  have he : (fun x => ENNReal.ofReal (U.indicator f x)) =
      U.indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases h : x ∈ U <;> simp [h]
  rw [weighted,weighted,he,withDensity_indicator hU]
  ext V hv
  rw [Measure.map_apply measurable_subtype_coe hv,withDensity_apply _ (measurable_subtype_coe hv),
    withDensity_apply _ hv,← lintegral_indicator (measurable_subtype_coe hv),
    ← lintegral_indicator hv,← lintegral_subtype_comap hU]
  apply lintegral_congr
  intro x
  by_cases h : x.val ∈ V <;> simp [h]

end NonAffineSinkhorn
