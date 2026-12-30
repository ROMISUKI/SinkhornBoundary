module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Boundary Terms in the Sinkhorn Divergence — Palomar Challenge Specification

Self-contained, pure-Mathlib formal statements of the smooth non-affine
second-order expansion (instantiated on the unit ball polynomial transport)
and the radial Lipschitz obstruction in every dimension `d = k + 2 ≥ 2`.
-/

@[expose] public noncomputable section

open MeasureTheory InformationTheory Real Set Filter Asymptotics Metric
open scoped Topology ENNReal NNReal

namespace SinkhornBoundaryPalomar

/-- A probability coupling of two measures `μ` and `ν` on `E`. -/
def IsCoupling {E : Type*} [MeasurableSpace E] (μ ν : Measure E) (γ : Measure (E × E)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν

/-- Entropic optimal transport cost with full squared Euclidean cost `‖x - y‖^2`
and entropy multiplier `t ≥ 0`. -/
def entropicCost {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (t : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : IsCoupling μ ν γ),
    (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ) + ENNReal.ofReal t * klDiv γ (μ.prod ν)

/-- The debiased Sinkhorn error `S_t(μ, ν) - W_2^2(μ, ν)`. -/
def sinkhornBias {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) (t : ℝ) : ℝ :=
  (entropicCost t μ ν).toReal - (entropicCost t μ μ).toReal / 2 - (entropicCost t ν ν).toReal / 2 -
    (⨅ (γ : Measure (E × E)) (_ : IsCoupling μ ν γ),
      ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ).toReal

/-- Smooth non-affine radial polynomial diffeomorphism of the unit ball in `ℝ^(k+2)`. -/
def radialMap (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  ((3 : ℝ) / 8 + (5 : ℝ) / 8 * ‖x‖ ^ 2) • x

/-- Raw radial density with slow boundary oscillation of amplitude `α`. -/
def radialRaw {k : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  let t := max (1 - ‖x‖) 0
  1 + α * (t * Real.sin (Real.log (1 + |Real.log t|)))

/-- Normalized radial probability density on the unit ball in `ℝ^(k+2)`. -/
def radialDensity (k : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) : ℝ :=
  radialRaw α x / ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, radialRaw α y

/-- Source probability measure supported on the open unit ball in `ℝ^(k+2)`. -/
def radialSourceLaw (k : ℕ) (α : ℝ) : Measure (EuclideanSpace ℝ (Fin (k + 2))) :=
  (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)).withDensity
    (fun x => ENNReal.ofReal (radialDensity k α x))

/-- Target probability measure pushed forward by `radialMap k`. -/
def radialTargetLaw (k : ℕ) (α : ℝ) : Measure (EuclideanSpace ℝ (Fin (k + 2))) :=
  (radialSourceLaw k α).map (radialMap k)

/-- For the smooth non-affine polynomial transport `radialMap k` with uniform source
density (`α = 0`) on the unit ball in `ℝ^(k+2)`, the Sinkhorn bias admits a two-term
small-regularization expansion `L t^(3/2) + B t^2 + o(t^2)` with strictly negative
leading coefficient `L < 0`. -/
theorem radial_flat_expansion (k : ℕ) :
    ∃ L : ℝ, L < 0 ∧ ∃ B : ℝ,
      (fun t => sinkhornBias (radialSourceLaw k 0) (radialTargetLaw k 0) t -
        L * t ^ ((3 : ℝ) / 2) - B * t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t => t ^ 2) := by
  sorry

/-- For the same smooth non-affine polynomial transport `radialMap k` in every dimension
`d = k + 2 ≥ 2`, the strictly positive Lipschitz radial density `radialDensity k (1/2)`
yields a strictly negative `t^(3/2)` leading term with `O(t^2)` remainder, yet admits
no constant second-order `t^2` coefficient for any choice of leading constant `A`. -/
theorem radial_lipschitz_obstruction (k : ℕ) :
    (¬ ∃ (A : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
        (b : EuclideanSpace ℝ (Fin (k + 2))),
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, radialMap k x = A x + b) ∧
    (∃ K : ℝ≥0, LipschitzOnWith K (radialDensity k (1 / 2))
        (closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1)) ∧
    (∃ L : ℝ, L < 0 ∧
      (fun t => sinkhornBias (radialSourceLaw k (1 / 2)) (radialTargetLaw k (1 / 2)) t -
        L * t ^ ((3 : ℝ) / 2)) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2)) ∧
    (∀ A B : ℝ,
      ¬ (fun t => sinkhornBias (radialSourceLaw k (1 / 2)) (radialTargetLaw k (1 / 2)) t -
        A * t ^ ((3 : ℝ) / 2) - B * t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t => t ^ 2)) := by
  sorry

end SinkhornBoundaryPalomar
