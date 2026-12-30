module

public import Formalization.NonAffineSinkhorn.GridPartition
public import Formalization.NonAffineSinkhorn.GridStep

/-! Error of replacing every kernel integral and both final integrals by
finite weighted sums, with the round count of the ambient iteration. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Grid

section
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [LocallyCompactSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : Set X} {P : SimpleFunc X X} {ε δ : ℝ}
  (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ x ∂ν, x ∈ K) (hε : 0 < ε)
  (hd : ∀ x ∈ K, ∀ y ∈ K, |squaredDist (x,y) - squaredDist (P x,P y)| ≤ δ)
include hK hμ hν hε hd

/-- Each round consists of two normalizations. -/
theorem potential_error (n : ℕ) :
    Continuous (Iteration.potential μ ν ε n) ∧
    ∀ x ∈ K, |Iteration.potential μ ν ε n x - potential P μ ν ε n (P x)| ≤
      2*(n:ℝ)*(δ/ε) := by
  induction n with
  | zero =>
    refine ⟨continuous_const,fun x _ => ?_⟩
    simp [Iteration.potential,potential]
  | succ n ih =>
    have hD : Continuous (squaredDist (Y := X)) := continuous_dist.pow 2
    obtain ⟨hc,hr⟩ := soft_error (P := P) hK hν hε hD hd ih.1 ih.2
    obtain ⟨hc',hr'⟩ := soft_error (P := P) (D := Iteration.rev squaredDist) hK hμ hε
      (hD.comp continuous_swap) (fun x hx y hy => hd y hy x hx) hc hr
    rw [Iteration.potential,iterate_succ_apply',potential,iterate_succ_apply']
    refine ⟨hc',fun x hx => (hr' x hx).trans_eq ?_⟩
    rw [Nat.cast_succ]
    ring

/-- The score uses the last column potential and one further row normalization. -/
theorem value_error :
    |Iteration.value μ ν ε - value P μ ν ε| ≤ (4*(Iteration.rounds ε : ℝ)+1)*δ := by
  have hD : Continuous (squaredDist (Y := X)) := continuous_dist.pow 2
  obtain ⟨hv,hv'⟩ := potential_error hK hμ hν hε hd (Iteration.rounds ε)
  obtain ⟨hc,hr⟩ := soft_error (P := P) hK hν hε hD hd hv hv'
  have h₁ := weighted_error hK hμ hc hr
  have h₂ := weighted_error hK hν hv hv'
  have he : (4*(Iteration.rounds ε : ℝ)+1)*δ =
      ε * ((2*(Iteration.rounds ε : ℝ)*(δ/ε) + δ/ε) + 2*(Iteration.rounds ε : ℝ)*(δ/ε)) := by
    field_simp
    ring
  dsimp only [Iteration.value,value]
  rw [← mul_sub,abs_mul,abs_of_pos hε,he]
  apply mul_le_mul_of_nonneg_left _ hε.le
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g : E → ℝ}
  {ε : ℝ} {P : SimpleFunc E E}

/-- The same partition works for the cross value and both self values.
The bound uses only the two compact supports and holds for every positive ε. -/
theorem raw_error (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hε : 0 < ε) (hP : Valid P U V ε) :
    let μ := law volume U f
    let ν := law volume V g
    |Iteration.raw μ ν ε - raw P μ ν ε| ≤ budget U V * ε^3 := by
  intro μ ν
  have : IsProbabilityMeasure μ := prob_law hf
  have : IsProbabilityMeasure ν := prob_law hg
  let K := closure U ∪ closure V
  have hK : IsCompact K := hf.bounded.isCompact_closure.union hg.bounded.isCompact_closure
  have hμ : ∀ᵐ x ∂μ, x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem hf.opened.measurableSet).mono fun _ hx => Or.inl (subset_closure hx))
  have hν : ∀ᵐ x ∂ν, x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem hg.opened.measurableSet).mono fun _ hx => Or.inr (subset_closure hx))
  have hd : ∀ x ∈ K, ∀ y ∈ K,
      |squaredDist (x,y) - squaredDist (P x,P y)| ≤ 4 * diam K * radius ε :=
    fun _ hx _ hy => squared_error (P := P) hK.isBounded hP hx hy
  have h₁ := value_error hK hμ hν hε hd
  have h₂ := value_error hK hμ hμ hε hd
  have h₃ := value_error hK hν hν hε hd
  have he : (4*(Iteration.rounds ε : ℝ)+1) * (4 * diam K * radius ε) =
      4 * diam K * ε^3 := by
    unfold radius
    field_simp
  rw [he] at h₁ h₂ h₃
  change |Iteration.raw μ ν ε - raw P μ ν ε| ≤ 8 * diam K * ε^3
  rw [Iteration.raw,raw,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

end NonAffineSinkhorn.Grid
