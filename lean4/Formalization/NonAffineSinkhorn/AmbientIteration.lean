module

public import Formalization.NonAffineSinkhorn.KernelCriterion

/-! Alternating integration against the two original laws. A common compact
parameter space is needed only in the proof of the error estimate. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric SinkhornBoundary
open scoped Topology NNReal
namespace NonAffineSinkhorn.Iteration

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]

def alternate (μ ν : Measure Y) (ε : ℝ) (v : Y → ℝ) :=
  soft μ (rev squaredDist) ε (soft ν squaredDist ε v)

def potential (μ ν : Measure Y) (ε : ℝ) (n : ℕ) :=
  (alternate μ ν ε)^[n] (fun _ => 0)

def value (μ ν : Measure Y) (ε : ℝ) :=
  let v := potential μ ν ε (rounds ε)
  ε * ((∫ x, soft ν squaredDist ε v x ∂μ) + ∫ y, v y ∂ν)

/-- Finite approximation of the debiased value before subtracting W₂². -/
def raw (μ ν : Measure Y) (ε : ℝ) :=
  value μ ν ε - value μ μ ε / 2 - value ν ν ε / 2

section
variable {X : Type*} [MeasurableSpace X] {x y : X → Y}

def pull (x y : X → Y) (D : Y × Y → ℝ) (z : X × X) := D (x z.1,y z.2)

omit [MetricSpace Y] in
theorem soft_map (μ : Measure X) (x : X → Y) (hy : MeasurableEmbedding y)
    (D : Y × Y → ℝ) (ε : ℝ) (v : Y → ℝ) :
    soft (μ.map y) D ε v ∘ x = soft μ (pull x y D) ε (v ∘ y) := by
  funext t
  rw [comp_apply,soft,hy.integral_map]
  rfl

theorem potential_map (μ : Measure X) (hx : MeasurableEmbedding x) (hy : MeasurableEmbedding y)
    (ε : ℝ) (n : ℕ) :
    potential (μ.map x) (μ.map y) ε n ∘ y = pass μ (pull x y squaredDist) ε n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [potential,iterate_succ_apply',alternate,soft_map μ y hx,soft_map μ x hy]
    unfold potential at ih
    rw [ih]
    conv_rhs => rw [pass,iterate_succ_apply']
    rfl

theorem value_map (μ : Measure X) (hx : MeasurableEmbedding x) (hy : MeasurableEmbedding y)
    (ε : ℝ) :
    value (μ.map x) (μ.map y) ε = estimate μ (pull x y squaredDist) ε (rounds ε) := by
  let v := potential (μ.map x) (μ.map y) ε (rounds ε)
  change ε * ((∫ t, soft (μ.map y) squaredDist ε v t ∂μ.map x) +
    ∫ t, v t ∂μ.map y) = _
  rw [hx.integral_map,hy.integral_map]
  change ε * ((∫ t, (soft (μ.map y) squaredDist ε v ∘ x) t ∂μ) +
    ∫ t, (v ∘ y) t ∂μ) = _
  rw [soft_map μ x hy]
  unfold v
  rw [potential_map μ hx hy]
  rfl

variable [MetricSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Y] [SecondCountableTopology Y]

theorem value_error (μ : Measure X) [IsProbabilityMeasure μ]
    (hx : Continuous x) (hy : Continuous y) (hi : Injective x) (hj : Injective y)
    {A ε : ℝ} (hb : ∀ s t, dist (x s) (y t) ≤ A) (hε : 0 < ε) :
    let d := (euclideanCost ε (μ.map x) (μ.map y)).toReal - value (μ.map x) (μ.map y) ε
    0 ≤ d ∧ d ≤ 16*(A^2)^2*ε^3 := by
  have h₁ := (hx.isClosedEmbedding hi).measurableEmbedding
  have h₂ := (hy.isClosedEmbedding hj).measurableEmbedding
  have h := embedding_cost (μ := μ) h₁ h₂
    (F := squaredDist) (D := pull x y squaredDist)
    (by unfold squaredDist; fun_prop) (le_refl 0) (fun _ => sq_nonneg _)
    (fun _ _ => by rw [zero_add]; rfl) ε
  dsimp only
  rw [euclideanCost,h,ENNReal.ofReal_zero,zero_add,value_map μ h₁ h₂]
  exact error_at_rounds μ (D := pull x y squaredDist) (by unfold pull squaredDist; fun_prop)
    (fun _ => sq_nonneg _) (sq_nonneg _) (fun z =>
      pow_le_pow_left₀ dist_nonneg (hb z.1 z.2) 2) hε

end
end NonAffineSinkhorn.Iteration

namespace NonAffineSinkhorn
open Iteration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B ε : ℝ}

def rawBudget (U V : Set E) := 16 * (diam (closure U ∪ closure V)^2)^2

theorem raw_error (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) (hε : 0 < ε) :
    let μ := law volume U f
    let ν := law volume V g
    |euclideanBias ε μ ν + (euclideanW2Sq μ ν).toReal - raw μ ν ε| ≤ rawBudget U V * ε^3 := by
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  let := hf.prob
  let x := fun s : closure U => (s : E)
  let y := fun s : closure U => T s
  have hx : Continuous x := continuous_subtype_val
  have hy : Continuous y := continuousOn_iff_continuous_domRestrict.mp p.map_cont
  have hi : Injective x := Subtype.val_injective
  have hj : Injective y := fun s t h => Subtype.ext (p.inj s.property t.property h)
  have h₁ (s : closure U) : x s ∈ closure U ∪ closure V := Or.inl s.property
  have h₂ (s : closure U) : y s ∈ closure U ∪ closure V := by
    apply Or.inr
    rw [← hv]
    exact (mapsTo_image T U).closure_of_continuousOn p.map_cont s.property
  have hb := (hf.bounded.isCompact_closure.union hg.bounded.isCompact_closure).isBounded
  have h := value_error (liftedLaw U f) hx hy hi hj
    (fun s t => dist_le_diam_of_mem hb (h₁ s) (h₂ t)) hε
  have k := value_error (liftedLaw U f) hx hx hi hi
    (fun s t => dist_le_diam_of_mem hb (h₁ s) (h₁ t)) hε
  have l := value_error (liftedLaw U f) hy hy hj hj
    (fun s t => dist_le_diam_of_mem hb (h₂ s) (h₂ t)) hε
  have he : (liftedLaw U f).map y = law volume V g := (hf.push_lift p.map_cont).trans hp
  have he' : (liftedLaw U f).map x = law volume U f := map_liftedLaw U f
  simp only [he,he'] at h k l
  dsimp only [euclideanBias,raw,rawBudget]
  rw [abs_le]
  constructor <;> linarith only [h,k,l]

end NonAffineSinkhorn
