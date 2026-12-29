module

public import Formalization.NonAffineSinkhorn.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Pullback by a bimeasurable transport on the supports. This handles
all plans, including singular ones for the unregularized value. -/

@[expose] public noncomputable section
open MeasureTheory InformationTheory Set

namespace NonAffineSinkhorn

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    {γ : Measure (X × Y)} {c : X × Z → ℝ}

def right (X : Type*) [MeasurableSpace X] (T : Y ≃ᵐ Z) : X × Y ≃ᵐ X × Z :=
  (MeasurableEquiv.refl X).prodCongr T

@[simp] theorem right_apply (T : Y ≃ᵐ Z) (z : X × Y) :
    right X T z = (z.1,T z.2) := rfl

theorem Margins.mapRight (h : Margins μ ν γ) (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) :
    Margins μ ρ (γ.map (right X T)) := by
  constructor
  · rw [Measure.map_map measurable_fst (right X T).measurable]
    exact h.fst
  · rw [Measure.map_map measurable_snd (right X T).measurable]
    change γ.map (T ∘ Prod.snd) = ρ
    rw [← Measure.map_map T.measurable measurable_snd, h.snd, ht]

theorem kl_equiv (T : Y ≃ᵐ Z) {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] :
    klDiv (α.map T) (β.map T) = klDiv α β := by
  refine (klDiv_map_le α β T.measurable).antisymm ?_
  simpa only [T.map_symm_map] using klDiv_map_le (α.map T) (β.map T) T.symm.measurable

theorem product_right (μ : Measure X) [IsFiniteMeasure ν] (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) :
    (μ.prod ν).map (right X T) = μ.prod ρ := by
  have e := Measure.map_prod_map μ ν measurable_id T.measurable
  rw [Measure.map_id, ht] at e
  exact e.symm

/-- The unregularized infimum over probability plans with finite cost.
There is no absolute continuity requirement in this definition. -/
def transportValues (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) : Set ℝ :=
  {r | ∃ γ, Margins μ ν γ ∧ Integrable c γ ∧ (∫ z, c z ∂γ) = r}

def transport (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) : ℝ :=
  sInf (transportValues μ ν c)

theorem transportValues_subset (μ : Measure X) (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) (c : X × Z → ℝ) :
    transportValues μ ν (c ∘ right X T) ⊆ transportValues μ ρ c := by
  rintro _ ⟨γ, h, hi, rfl⟩
  refine ⟨_, h.mapRight T ht, (integrable_map_equiv _ _).mpr hi, ?_⟩
  rw [integral_map_equiv]
  rfl

theorem transport_pullback (μ : Measure X) (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) (c : X × Z → ℝ) :
    transport μ ρ c = transport μ ν (c ∘ right X T) := by
  have ht' : ρ.map T.symm = ν := by rw [← ht, T.map_symm_map]
  have e : c ∘ right X T ∘ right X T.symm = c := by
    funext z
    simp
  apply congrArg sInf
  apply Set.Subset.antisymm _ (transportValues_subset μ T ht c)
  have h := transportValues_subset μ T.symm ht' (c ∘ right X T)
  rw [Function.comp_assoc, e] at h
  exact h

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
theorem values_subset (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) (c : X × Z → ℝ) (ε : ℝ) :
    values μ ν (c ∘ right X T) ε ⊆ values μ ρ c ε := by
  rintro _ ⟨γ, h, rfl⟩
  change FinitePlan _ _ _ γ at h
  have hp := h.toMargins.prob
  have he : klDiv (γ.map (right X T)) (μ.prod ρ) = klDiv γ (μ.prod ν) := by
    rw [← product_right μ T ht, kl_equiv]
  refine ⟨_, (show FinitePlan μ ρ c (γ.map (right X T)) from
    ⟨h.toMargins.mapRight T ht, (integrable_map_equiv _ _).mpr h.int,
      by rw [he]; exact h.kl⟩), ?_⟩
  rw [objective, he, integral_map_equiv]
  rfl

theorem cost_pullback (T : Y ≃ᵐ Z) (ht : ν.map T = ρ) (c : X × Z → ℝ) (ε : ℝ) :
    cost μ ρ c ε = cost μ ν (c ∘ right X T) ε := by
  have ht' : ρ.map T.symm = ν := by rw [← ht, T.map_symm_map]
  have e : c ∘ right X T ∘ right X T.symm = c := by
    funext z
    simp
  apply congrArg sInf
  apply Set.Subset.antisymm _ (values_subset T ht c ε)
  have h := values_subset (μ := μ) T.symm ht' (c ∘ right X T) ε
  rw [Function.comp_assoc, e] at h
  exact h

end NonAffineSinkhorn
