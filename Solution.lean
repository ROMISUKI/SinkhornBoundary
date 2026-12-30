module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Formalization.NonAffineSinkhorn

/-!
# Boundary Terms in the Sinkhorn Divergence — Palomar Solution Module

Connects the pure-Mathlib statements in `Challenge.lean` to the full 293-module
Lean 4 formalization in `Formalization.NonAffineSinkhorn`.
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

section Bridge

open SinkhornBoundary NonAffineSinkhorn NonAffineSinkhorn.Radial

private theorem isCoupling_iff {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) (γ : Measure (E × E)) :
    IsCoupling μ ν γ ↔ Coupling μ ν γ :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem entropicCost_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U V : Set E} {f g : E → ℝ} (t : ℝ) :
    entropicCost t (SinkhornBoundary.law volume U f) (SinkhornBoundary.law volume V g) =
      ⨅ (γ : Measure (E × E)) (_ : Coupling (SinkhornBoundary.law volume U f)
        (SinkhornBoundary.law volume V g) γ),
        (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ) +
          ENNReal.ofReal t * klDiv γ ((SinkhornBoundary.law volume U f).prod
            (SinkhornBoundary.law volume V g)) := by
  unfold entropicCost
  congr 1 with γ
  exact iInf_congr_Prop (isCoupling_iff _ _ γ) (fun _ => rfl)

private theorem sinkhornBias_eq_euclideanBias {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U V : Set E} {f g : E → ℝ} (hf : DomainDensity U f) (hg : DomainDensity V g) (t : ℝ) :
    sinkhornBias (SinkhornBoundary.law volume U f) (SinkhornBoundary.law volume V g) t =
      euclideanBias t (SinkhornBoundary.law volume U f) (SinkhornBoundary.law volume V g) := by
  have hW :
      (⨅ (γ : Measure (E × E)) (_ : IsCoupling (SinkhornBoundary.law volume U f)
        (SinkhornBoundary.law volume V g) γ),
        ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ) =
      (⨅ (γ : Measure (E × E)) (_ : Coupling (SinkhornBoundary.law volume U f)
        (SinkhornBoundary.law volume V g) γ),
        ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ) := by
    congr 1 with γ
    exact iInf_congr_Prop (isCoupling_iff _ _ γ) (fun _ => rfl)
  simp only [sinkhornBias, entropicCost_eq, hW,
    euclideanBias, (open_cost_eq_lintegral hf hg t).1, (open_cost_eq_lintegral hf hf t).1,
    (open_cost_eq_lintegral hg hg t).1, (open_cost_eq_lintegral hf hg t).2, dist_eq_norm]

private theorem radialDensity_eq_F (k : ℕ) (a : Param) :
    radialDensity k a.val = F (EuclideanSpace ℝ (Fin (k + 2))) a := by
  ext x
  have hnonneg : 0 ≤ Radial.raw a x / Radial.Z (EuclideanSpace ℝ (Fin (k + 2))) a :=
    div_nonneg (le_trans (by norm_num) (Radial.raw_range a x).1)
      (Radial.Z_pos (EuclideanSpace ℝ (Fin (k + 2))) a).le
  change radialRaw a.val x /
      ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) 1, radialRaw a.val y =
    1 * (√(Radial.raw a x / Radial.Z (EuclideanSpace ℝ (Fin (k + 2))) a)) ^ 2
  rw [one_mul, Real.sq_sqrt hnonneg]
  rfl

private theorem radialSourceLaw_eq (k : ℕ) (a : Param) :
    radialSourceLaw k a.val =
      SinkhornBoundary.law volume (interior (body (EuclideanSpace ℝ (Fin (k + 2)))))
        (F (EuclideanSpace ℝ (Fin (k + 2))) a) := by
  unfold radialSourceLaw SinkhornBoundary.law body
  rw [interior_closedBall _ one_ne_zero, radialDensity_eq_F k a]

private theorem radialMap_eq (k : ℕ) :
    radialMap k = (Radial.T : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))) :=
  rfl

end Bridge

open NonAffineSinkhorn in
/-- For the smooth non-affine polynomial transport `radialMap k` with uniform source
density (`α = 0`) on the unit ball in `ℝ^(k+2)`, the Sinkhorn bias admits a two-term
small-regularization expansion `L t^(3/2) + B t^2 + o(t^2)` with strictly negative
leading coefficient `L < 0`. -/
theorem radial_flat_expansion (k : ℕ) :
    ∃ L : ℝ, L < 0 ∧ ∃ B : ℝ,
      (fun t => sinkhornBias (radialSourceLaw k 0) (radialTargetLaw k 0) t -
        L * t ^ ((3 : ℝ) / 2) - B * t ^ 2) =o[𝓝[>] (0 : ℝ)] (fun t => t ^ 2) := by
  let X := EuclideanSpace ℝ (Fin (k + 2))
  let Ω := interior (Radial.body X)
  have hc : IsCompact (Radial.body X) := (Radial.unitBody X).compact
  have hv : Convex ℝ (Radial.body X) := (Radial.unitBody X).convex
  have hi : Ω.Nonempty := ⟨_, (Radial.unitBody X).center⟩
  obtain ⟨hm, hn', he⟩ := Radial.ambient_push X Radial.flat
  obtain ⟨hz, ⟨_, hf⟩, ⟨_, hg⟩⟩ := Radial.density_regular X Radial.flat
  have hu := NonAffineSinkhorn.domain_of_closed hc hv hi hf.continuousOn (fun x hx => (hz x hx).1) hm
  have ht := NonAffineSinkhorn.domain_of_closed hc hv hi hg.continuousOn (fun x hx => (hz x hx).2) hn'
  have hp : (SinkhornBoundary.law volume Ω (Radial.F X Radial.flat)).map Radial.T =
      SinkhornBoundary.law volume Ω (Radial.G X Radial.flat) := by
    rw [← NonAffineSinkhorn.open_law hc hv, ← NonAffineSinkhorn.open_law hc hv]
    exact he
  obtain ⟨hΩ, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Radial.lipschitz_obstruction X
  obtain ⟨_, _, p⟩ := (Radial.polynomial X).gradient_map
  have hΦ : NonAffineSinkhorn.ExtendsPotential Ω Radial.phi :=
    ⟨Radial.phi, fun _ _ => rfl, fun _ _ => Radial.smooth_phi.contDiffAt⟩
  refine ⟨SinkhornBoundary.surfaceCoefficient Ω (Radial.F X Radial.flat) (fderiv ℝ (Radial.polynomial X).T),
    Radial.leading_neg X Radial.flat,
    NonAffineSinkhorn.secondCoefficient Ω Ω (Radial.F X Radial.flat) (Radial.G X Radial.flat)
      (fderiv ℝ (Radial.polynomial X).T), ?_⟩
  have hsrc : radialSourceLaw k 0 = SinkhornBoundary.law volume Ω (Radial.F X Radial.flat) :=
    radialSourceLaw_eq k Radial.flat
  have htgt : radialTargetLaw k 0 = SinkhornBoundary.law volume Ω (Radial.G X Radial.flat) := by
    rw [radialTargetLaw, hsrc, radialMap_eq, hp]
  have hbias : (fun t => sinkhornBias (radialSourceLaw k 0) (radialTargetLaw k 0) t) =
      (fun t => SinkhornBoundary.euclideanBias t
        (SinkhornBoundary.law volume Ω (Radial.F X Radial.flat))
        (SinkhornBoundary.law volume Ω (Radial.G X Radial.flat))) := by
    funext t
    rw [hsrc, htgt]
    exact sinkhornBias_eq_euclideanBias hu ht t
  simpa only [hbias] using
    NonAffineSinkhorn.nonaffine_expansion hu ht hΩ hΩ p (Radial.open_image X) hp
      (Radial.smooth_flat X).1.contDiffOn hΦ

open NonAffineSinkhorn in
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
  let X := EuclideanSpace ℝ (Fin (k + 2))
  let Ω := interior (Radial.body X)
  obtain ⟨_, hw, hw', hlip, _, _, _, _, hpw, hna, hlead, hbound, hno⟩ :=
    Radial.lipschitz_obstruction X
  have hcl : closure Ω = closedBall (0 : X) 1 := (Radial.unitBody X).closure_int
  have hsrc : radialSourceLaw k (1 / 2) = SinkhornBoundary.law volume Ω (Radial.F X Radial.wave) :=
    radialSourceLaw_eq k Radial.wave
  have htgt : radialTargetLaw k (1 / 2) = SinkhornBoundary.law volume Ω (Radial.G X Radial.wave) := by
    rw [radialTargetLaw, hsrc, radialMap_eq, hpw]
  have hbias : (fun t => sinkhornBias (radialSourceLaw k (1 / 2)) (radialTargetLaw k (1 / 2)) t) =
      (fun t => SinkhornBoundary.euclideanBias t
        (SinkhornBoundary.law volume Ω (Radial.F X Radial.wave))
        (SinkhornBoundary.law volume Ω (Radial.G X Radial.wave))) := by
    funext t
    rw [hsrc, htgt]
    exact sinkhornBias_eq_euclideanBias hw hw' t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hcl, radialMap_eq]
    exact hna
  · change ∃ K, LipschitzOnWith K (radialDensity k Radial.wave.val) (closedBall (0 : X) 1)
    rw [radialDensity_eq_F k Radial.wave, ← hcl]
    exact hlip
  · refine ⟨SinkhornBoundary.surfaceCoefficient Ω (Radial.F X Radial.wave) (fderiv ℝ Radial.T),
      hlead, ?_⟩
    simpa only [hbias] using hbound
  · intro A B
    simpa only [hbias] using hno A B

end SinkhornBoundaryPalomar
