module

public import Formalization.NonAffineSinkhorn.Closed
public import Formalization.SinkhornBoundary.Plan

/-! Agreement with the extended nonnegative infimum over *all*
couplings used in the interval development, in any finite dimension. -/
@[expose] public noncomputable section
open MeasureTheory InformationTheory Set Real Filter SinkhornBoundary
open scoped Topology ENNReal
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ η : Measure E} {ε : ℝ}

def Carried (μ : Measure E) := ∃ K : Set E, IsCompact K ∧ ∀ᵐ x ∂μ, x ∈ K

theorem carried_cost (hm : Carried μ) (hn : Carried η) {γ : Measure (E × E)}
    (hc : Coupling μ η γ) : Integrable (sqCost id id) γ := by
  obtain ⟨K,hK,hμ⟩ := hm
  obtain ⟨L,hL,hη⟩ := hn
  have := hc.prob
  exact integrable_compact_ae (hK.prod hL) (by unfold sqCost; fun_prop)
    ((hc.left.quasiMeasurePreserving.ae hμ).and (hc.right.quasiMeasurePreserving.ae hη))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

theorem all_cost (hm : Carried μ) (hn : Carried η) (hε : 0 < ε) :
    cost μ η (sqCost id id) ε = (transportCost ε (sqCost id id) μ η).toReal := by
  let c : E × E → ℝ := sqCost id id
  have hp : Coupling μ η (μ.prod η) :=
    ⟨inferInstance,by simp [Measure.fst],by simp [Measure.snd]⟩
  have hi := carried_cost hm hn hp
  have hb : BddBelow (values μ η c ε) := by
    refine ⟨0,?_⟩
    rintro _ ⟨γ,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hε.le ENNReal.toReal_nonneg)
  have he {γ : Measure (E × E)} (hk : klDiv γ (μ.prod η) ≠ ∞) :
      SinkhornBoundary.objective ε c μ η γ ≠ ∞ ∧
      (SinkhornBoundary.objective ε c μ η γ).toReal = objective μ η c ε γ :=
    objective_real hε (ae_of_all _ fun _ => sq_nonneg _) hk
  have ht : transportCost ε c μ η ≠ ∞ :=
    ne_top_of_le_ne_top (he (γ := μ.prod η) (by simp)).1 (iInf₂_le_of_le _ hp le_rfl)
  apply le_antisymm
  · apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
    apply le_iInf₂
    intro γ hγ
    by_cases hk : klDiv γ (μ.prod η) = ∞
    · simp [SinkhornBoundary.objective,hk,(ENNReal.ofReal_pos.mpr hε).ne']
    apply ENNReal.ofReal_le_of_le_toReal
    rw [(he hk).2]
    have h : FinitePlan μ η c γ :=
      ⟨⟨hγ.first,hγ.second⟩,carried_cost hm hn hγ,hk⟩
    exact csInf_le hb ⟨γ,h,rfl⟩
  apply le_csInf (values_nonempty hi ε)
  rintro _ ⟨γ,h,rfl⟩
  change FinitePlan μ η c γ at h
  have hg : Coupling μ η γ := ⟨h.toMargins.prob,h.fst,h.snd⟩
  exact (ENNReal.toReal_mono (he h.kl).1 (iInf₂_le_of_le γ hg le_rfl)).trans_eq (he h.kl).2

theorem all_transport (hm : Carried μ) (hn : Carried η) :
    transport μ η (sqCost id id) = (transportCost 0 (sqCost id id) μ η).toReal := by
  let c : E × E → ℝ := sqCost id id
  have hp : Coupling μ η (μ.prod η) :=
    ⟨inferInstance,by simp [Measure.fst],by simp [Measure.snd]⟩
  have hi := carried_cost hm hn hp
  have hb : BddBelow (transportValues μ η c) := by
    refine ⟨0,?_⟩
    rintro _ ⟨γ,_,_,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _
  have he (γ : Measure (E × E)) :
      SinkhornBoundary.objective 0 c μ η γ = ENNReal.ofReal (∫ z, c z ∂γ) := by
    simp [SinkhornBoundary.objective]
  have ht : transportCost 0 c μ η ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (iInf₂_le_of_le _ hp le_rfl)
    rw [he]; exact ENNReal.ofReal_ne_top
  apply le_antisymm
  · apply (ENNReal.ofReal_le_iff_le_toReal ht).mp
    apply le_iInf₂
    intro γ hγ
    rw [he]
    exact ENNReal.ofReal_le_ofReal (csInf_le hb
      ⟨γ,⟨hγ.first,hγ.second⟩,carried_cost hm hn hγ,rfl⟩)
  have hne : (transportValues μ η c).Nonempty :=
    ⟨_,μ.prod η,⟨hp.first,hp.second⟩,hi,rfl⟩
  apply le_csInf hne
  rintro _ ⟨γ,h,_,rfl⟩
  have hg : Coupling μ η γ := ⟨h.prob,h.fst,h.snd⟩
  apply ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => sq_nonneg _)
  exact iInf₂_le_of_le γ hg (he _).le

def extendedBias (μ η : Measure E) (ε : ℝ) :=
  let C := fun e (α β : Measure E) => (transportCost e (sqCost id id) α β).toReal
  C ε μ η - C ε μ μ / 2 - C ε η η / 2 - C 0 μ η

theorem extended_eq (hm : Carried μ) (hn : Carried η) (hε : 0 < ε) :
    extendedBias μ η ε = sinkhorn μ η id id ε - transport μ η (sqCost id id) := by
  rw [sinkhorn,all_cost hm hn hε,all_cost hm hm hε,all_cost hn hn hε,all_transport hm hn]
  rfl

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {X : Body V} (P : X.Gradient)

theorem Body.carried (X : Body V) : Carried X.law := by
  refine ⟨X.U,X.compact,?_⟩
  rw [← X.push_val,(MeasurableEmbedding.subtype_coe X.compact.measurableSet).ae_map_iff]
  exact ae_of_all _ fun x => x.property

theorem Body.Gradient.image_carried : Carried (X.law.map P.T) := by
  refine ⟨_,X.compact.image P.smooth.continuous,?_⟩
  rw [← P.target_push,P.target_embedding.ae_map_iff]
  exact ae_of_all _ fun x => mem_image_of_mem _ x.property

theorem Body.Gradient.extended_expansion [Nontrivial V] [IsProbabilityMeasure X.law]
    {ρ : Measure V} (hp : X.law.map P.T = ρ) :
    Tendsto (fun ε => (extendedBias X.law ρ ε - P.leadingBias*ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 P.closedCoefficient) := by
  subst ρ
  have : IsProbabilityMeasure (X.law.map P.T) :=
    (Measure.isProbabilityMeasure_map_iff P.smooth.continuous.measurable.aemeasurable).mpr
      inferInstance
  rw [← P.closed_eq]
  apply (P.general_expansion rfl).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [extended_eq X.carried P.image_carried hε]

end
end NonAffineSinkhorn
