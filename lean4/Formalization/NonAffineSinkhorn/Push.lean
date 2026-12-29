module

public import Formalization.NonAffineSinkhorn.Normalize

/-! Change of variables for the original probability measures and the
three cost infima on their own supports. -/
@[expose] public noncomputable section
open MeasureTheory Real Function Set Filter Module
open scoped ENNReal Topology
namespace NonAffineSinkhorn

section
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p : X → E} {q : Y → E}

theorem centered_pullback_sub (e : X ≃ᵐ Y) (he : μ.map e = ν)
    (hp : Continuous p) (hq : Continuous q) (f : X → ℝ) (g : Y → ℝ)
    {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    sinkhorn μ ν p q ε - transport μ ν (sqCost p q) =
      ε * (centered μ μ p (q ∘ e) f (g ∘ e) ε κ -
        centered μ μ p p f f ε κ / 2 - centered ν ν q q g g ε κ / 2) := by
  have h : ent μ (g ∘ e) = ent ν g := by
    rw [ent,ent,← he,integral_map_equiv]
    rfl
  have ec : sqCost p q ∘ right X e = sqCost p (q ∘ e) := rfl
  rw [sinkhorn, cost_pullback e he, transport_pullback μ e he, ec]
  unfold centered
  rw [self_transport μ hp,self_transport ν hq,h]
  field_simp
  ring
end

namespace Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s t : Model E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem jac_density (s : Model E) (x : s.U) :
    |(s.M x).det| * s.g x = s.f x := by
  have he : |(s.M x).det| = s.d x ^ 2 := by rw [s.det _ x.property,sq_sqrt (abs_nonneg _)]
  rw [he,g,f]
  have := s.dp _ x.property
  field_simp

theorem push (e : s.U ≃ᵐ t.U) (he : ∀ x : s.U, (e x).val = s.T x)
    (hg : ∀ x : s.U, t.f (e x) = s.g x) : s.μ.map e = t.μ := by
  have hj : InjOn s.T s.U := by
    intro x hx y hy h
    exact congrArg Subtype.val (e.injective (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from
      Subtype.ext ((he ⟨x,hx⟩).trans (h.trans (he ⟨y,hy⟩).symm))))
  have hi : s.T '' s.U = t.U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← he ⟨x,hx⟩]
      exact (e _).property
    · intro hy
      exact ⟨_,(e.symm ⟨y,hy⟩).property,(he _).symm.trans (congrArg Subtype.val
        (e.apply_symm_apply ⟨y,hy⟩))⟩
  ext V hv
  let F := V.indicator (fun x => ENNReal.ofReal (t.f x))
  let G := extend (Subtype.val : t.U → E) F 0
  have hG (x : t.U) : G x = F x := Subtype.val_injective.extend_apply _ _ _
  have hd := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume s.compact.measurableSet
    (fun x hx => (s.deriv x hx).hasFDerivWithinAt) hj G
  rw [hi,← lintegral_subtype_comap t.compact.measurableSet,
    ← lintegral_subtype_comap s.compact.measurableSet] at hd
  rw [Measure.map_apply e.measurable hv, μ, μ, weighted, weighted,
    withDensity_apply _ (e.measurable hv),withDensity_apply _ hv,
    ← lintegral_indicator (e.measurable hv),← lintegral_indicator hv]
  change _ = ∫⁻ x, F x ∂(volume : Measure t.U)
  simp_rw [← hG]
  refine Eq.trans ?_ hd.symm
  apply lintegral_congr
  intro x
  rw [← he x,hG]
  by_cases h : e x ∈ V
  · rw [indicator_of_mem (show x ∈ e ⁻¹' V from h),show F (e x) = _ from indicator_of_mem h _,
      hg,← ENNReal.ofReal_mul (abs_nonneg _),s.jac_density]
  rw [indicator_of_notMem (show x ∉ e ⁻¹' V from h),show F (e x) = 0 from
    indicator_of_notMem h _, mul_zero]

end Model

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Model E} (p : Frame s) [IsProbabilityMeasure s.μ]

theorem boundary_row {h : ℝ} (hh : 0 < h) :
    p.boundary h = ∫ x, residual s.μ (p.chartP h) x ∂s.μ := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have hi := compact_int (μ := s.μ.prod s.μ) (p.chartP_cont hh)
  rw [boundary, integral_prod _ hi]
  simp only [residual]
  rw [integral_sub (integrable_const _) hi.integral_prod_left, integral_const, probReal_univ,
    one_smul]

theorem layer_row {h : ℝ} (hh : 0 < h) :
    p.layer h = ∫ x, 2*log (s.v h x) + residual s.μ (p.chartP h) x ∂s.μ := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  rw [layer,p.boundary_row hh,ent,integral_add
    ((compact_int ((s.cv hh).log (fun x => (s.vp hh x).ne'))).const_mul _)
    (compact_int (residual_cont s.μ (p.chartP_cont hh))),integral_const_mul]

end Frame
end NonAffineSinkhorn
