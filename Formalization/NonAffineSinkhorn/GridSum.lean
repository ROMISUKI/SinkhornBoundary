module

public import Formalization.NonAffineSinkhorn.AmbientIteration

/-! Alternating normalizations with one representative per measurable cell.
All sums use the same partition, with separate weights for the two laws. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Function SinkhornBoundary
namespace NonAffineSinkhorn.Grid

variable {X : Type*} [MeasurableSpace X]

def weighted (P : SimpleFunc X X) (μ : Measure X) (k : X → ℝ) :=
  ∑ y ∈ P.range, μ.real (P ⁻¹' {y}) * k y

theorem integrable_comp (P : SimpleFunc X X) (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → ℝ) : Integrable (fun x => k (P x)) μ :=
  (P.map k).integrable_of_isFiniteMeasure

/-- The formula holds for arbitrary functions of the representatives,
including nonzero constants and repeated function values. -/
theorem weighted_eq_integral (P : SimpleFunc X X) (μ : Measure X) [IsFiniteMeasure μ]
    (k : X → ℝ) : weighted P μ k = ∫ x, k (P x) ∂μ := by
  classical
  let F (y : X) := (P ⁻¹' {y}).indicator (fun _ => k y)
  have hi (y : X) (_ : y ∈ P.range) : Integrable (F y) μ :=
    (integrable_const _).indicator (P.measurableSet_preimage _)
  have he (x : X) : (∑ y ∈ P.range, F y x) = k (P x) := by
    rw [Finset.sum_eq_single_of_mem (P x) (P.mem_range_self x)]
    · exact indicator_of_mem (show x ∈ P ⁻¹' {P x} from rfl) _
    intro y _ h
    exact indicator_of_notMem (show x ∉ P ⁻¹' {y} from h.symm) _
  have h := integral_finsetSum P.range (f := F) hi
  simp_rw [he] at h
  rw [weighted,h]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (integral_indicator_const (μ := μ) (k y) (P.measurableSet_preimage {y})).symm

def soft (P : SimpleFunc X X) (μ : Measure X) (D : X × X → ℝ) (ε : ℝ)
    (v : X → ℝ) (x : X) :=
  -log (weighted P μ fun y => exp (v y - D (x,y)/ε))

variable [MetricSpace X]

def alternate (P : SimpleFunc X X) (μ ν : Measure X) (ε : ℝ) (v : X → ℝ) :=
  soft P μ (Iteration.rev squaredDist) ε (soft P ν squaredDist ε v)

def potential (P : SimpleFunc X X) (μ ν : Measure X) (ε : ℝ) (n : ℕ) :=
  (alternate P μ ν ε)^[n] (fun _ => 0)

def value (P : SimpleFunc X X) (μ ν : Measure X) (ε : ℝ) :=
  let v := potential P μ ν ε (Iteration.rounds ε)
  ε * (weighted P μ (soft P ν squaredDist ε v) + weighted P ν v)

/-- The debiased finite sum before subtracting the unregularized cost. -/
def raw (P : SimpleFunc X X) (μ ν : Measure X) (ε : ℝ) :=
  value P μ ν ε - value P μ μ ε / 2 - value P ν ν ε / 2

end NonAffineSinkhorn.Grid
