module

public import Formalization.NonAffineSinkhorn.Expansion

/-! Finiteness of the actual costs, and reciprocity of the coefficients.
The latter is a consistency check when both choices of source are admissible. -/
@[expose] public noncomputable section
open MeasureTheory InformationTheory Real Set Filter Function SinkhornBoundary
open scoped Topology ENNReal
namespace NonAffineSinkhorn
section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ η : Measure X)

/-- Compare the real-integral convention to the nonnegative integral plan by plan,
including couplings with infinite relative entropy. -/
theorem cost_eq_lintegral (ε : ℝ) (hi : ∀ γ, Coupling μ η γ → Integrable squaredDist γ) :
    euclideanCost ε μ η =
      ⨅ (γ : Measure (X × X)) (_ : Coupling μ η γ),
        (∫⁻ z, ENNReal.ofReal (squaredDist z) ∂γ) + ENNReal.ofReal ε * klDiv γ (μ.prod η) := by
  unfold euclideanCost transportCost
  refine iInf_congr fun γ => iInf_congr fun hγ => ?_
  rw [SinkhornBoundary.objective,ofReal_integral_eq_lintegral_ofReal (hi γ hγ)
    (ae_of_all _ fun _ => sq_nonneg _)]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure η]

theorem finite_euclidean_cost (ε : ℝ) (hi : ∀ γ, Coupling μ η γ → Integrable squaredDist γ) :
    euclideanCost ε μ η ≠ ∞ := by
  have hc : Coupling μ η (μ.prod η) := ⟨inferInstance,Measure.fst_prod,Measure.snd_prod⟩
  rw [cost_eq_lintegral μ η ε hi]
  apply ne_top_of_le_ne_top _ (iInf₂_le _ hc)
  rw [klDiv_self,mul_zero,add_zero,← ofReal_integral_eq_lintegral_ofReal (hi _ hc)
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

variable [BorelSpace X] [SecondCountableTopology X]

theorem swap_le (ε : ℝ) : euclideanCost ε η μ ≤ euclideanCost ε μ η := by
  refine le_iInf₂ fun γ hγ => ?_
  have : IsProbabilityMeasure γ := hγ.prob
  have hs : Coupling η μ (γ.map Prod.swap) :=
    ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hγ.prob,
      by simpa using hγ.second,by simpa using hγ.first⟩
  have hd : Measurable (squaredDist (Y := X)) := by unfold squaredDist; fun_prop
  have he : (∫ z, squaredDist z ∂γ.map Prod.swap) = ∫ z, squaredDist z ∂γ := by
    rw [integral_map measurable_swap.aemeasurable hd.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [squaredDist,dist_comm])
  have hk := klDiv_map_le γ (μ.prod η) measurable_swap
  rw [Measure.prod_swap] at hk
  refine iInf₂_le_of_le _ hs ?_
  rw [SinkhornBoundary.objective,SinkhornBoundary.objective,he]
  exact add_le_add le_rfl (mul_le_mul_right hk _)

theorem swap_cost (ε : ℝ) : euclideanCost ε η μ = euclideanCost ε μ η :=
  le_antisymm (swap_le μ η ε) (swap_le η μ ε)

theorem swap_bias (ε : ℝ) : euclideanBias ε η μ = euclideanBias ε μ η := by
  rw [euclideanBias,euclideanBias,← euclideanCost_zero,← euclideanCost_zero,
    swap_cost μ η ε,swap_cost μ η 0]
  ring

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ Ψ : E → ℝ}
  {T S : E → E} {M N : E → E →L[ℝ] E} {c L B c' L' B' : ℝ}

theorem open_carried (hf : DomainDensity U f) : Carried (law volume U f) := by
  refine ⟨closure U,hf.bounded.isCompact_closure,?_⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem hf.opened.measurableSet).mono fun _ hx => subset_closure hx)

theorem open_costs (hf : DomainDensity U f) (hg : DomainDensity V g) (ε : ℝ) :
    let μ := law volume U f
    let η := law volume V g
    euclideanCost ε μ η ≠ ∞ ∧ euclideanW2Sq μ η ≠ ∞ ∧
      ∀ γ, Coupling μ η γ → Integrable squaredDist γ := by
  intro μ η
  have : IsProbabilityMeasure μ := prob_law hf
  have : IsProbabilityMeasure η := prob_law hg
  have he : squaredDist = sqCost (id : E → E) id := by
    funext z
    simp [squaredDist,sqCost,dist_eq_norm]
  have hi : ∀ γ, Coupling μ η γ → Integrable squaredDist γ := by
    rw [he]
    exact fun _ hγ => carried_cost (open_carried hf) (open_carried hg) hγ
  exact ⟨finite_euclidean_cost μ η ε hi,euclideanCost_zero μ η ▸ finite_euclidean_cost μ η 0 hi,hi⟩

/-- The two infima for bounded open-domain laws, with nonnegative transport
integrals and no restriction on the entropy of the candidate coupling. -/
theorem open_cost_eq_lintegral (hf : DomainDensity U f) (hg : DomainDensity V g) (ε : ℝ) :
    let μ := law volume U f
    let η := law volume V g
    euclideanCost ε μ η =
      (⨅ (γ : Measure (E × E)) (_ : Coupling μ η γ),
        (∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂γ) + ENNReal.ofReal ε * klDiv γ (μ.prod η)) ∧
    euclideanW2Sq μ η =
      ⨅ (γ : Measure (E × E)) (_ : Coupling μ η γ), ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ 2) ∂γ := by
  intro μ η
  have hi := (open_costs hf hg ε).2.2
  refine ⟨cost_eq_lintegral μ η ε hi,?_⟩
  rw [← euclideanCost_zero]
  simpa only [ENNReal.ofReal_zero,zero_mul,add_zero,squaredDist] using cost_eq_lintegral μ η 0 hi

theorem coefficient_reciprocity [Nontrivial E]
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ)
    (q : GradientMap V Ψ S N c' L' B') (ho' : S '' V = U)
    (hp' : (law volume V g).map S = law volume U f)
    (hd' : ContDiffOn ℝ 1 g (closure V)) (hΨ : ExtendsPotential V Ψ) :
    surfaceCoefficient U f M = surfaceCoefficient V g N ∧
      secondCoefficient U V f g M = secondCoefficient V U g f N ∧
      Hessian.cross U f M = Hessian.cross V g N := by
  have : IsProbabilityMeasure (law volume U f) := prob_law hf
  have : IsProbabilityMeasure (law volume V g) := prob_law hg
  have h := second_order_limit hf hg hu hv p ho hp hd hΦ
  have k := second_order_limit hg hf hv hu q ho' hp' hd' hΨ
  simp_rw [swap_bias (law volume U f) (law volume V g)] at k
  obtain ⟨ha,hb⟩ := epsilon_unique h k
  refine ⟨ha,hb,?_⟩
  unfold secondCoefficient at hb
  linarith only [hb]

end NonAffineSinkhorn
