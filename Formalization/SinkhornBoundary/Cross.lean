module

public import Formalization.SinkhornBoundary.Common

/-! ## Proposition 4.1 for the original cross-cost -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped Topology ENNReal

namespace SinkhornBoundary

def crossCost (h L R : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :=
  let μ := shiftedLaw L f a
  let σ := shiftedLaw R g b
  ((entropicCost (h^2) μ σ).toReal - (wassersteinSq μ σ).toReal) / h^2 +
    log (h*√π) + (intervalEnt L f + intervalEnt R g)/2

def intervalBias (ε L R : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :=
  let μ := shiftedLaw L f a
  let σ := shiftedLaw R g b
  sinkhorn ε μ σ - (wassersteinSq μ σ).toReal

variable {L R M h : ℝ} {f g ρ p d : ℝ → ℝ} {X Y Z : ℝ ≃o ℝ}

theorem shifted_prob (hf : Density volume (seg L) f) (a : ℝ) :
    IsProbabilityMeasure (shiftedLaw L f a) := by
  let : IsProbabilityMeasure (intervalLaw L f) := hf.prob
  unfold shiftedLaw translate
  infer_instance

theorem shifted_self (hf : Density volume (seg L) f) (a ε : ℝ) :
    entropicCost ε (shiftedLaw L f a) (shiftedLaw L f a) =
      entropicCost ε (intervalLaw L f) (intervalLaw L f) := by
  let : IsProbabilityMeasure (intervalLaw L f) := hf.prob
  exact translated_self (μ := intervalLaw L f) isCompact_Icc hf.ae a ε

theorem bias_center (hf : Density volume (seg L) f) (hg : Density volume (seg R) g)
    (hh : 0 < h) (a b : ℝ) :
    intervalBias (h^2) L R f g a b =
      h^2*(crossCost h L R f g a b - selfCost h L f/2 - selfCost h R g/2) := by
  dsimp only [intervalBias,sinkhorn,crossCost,selfCost]
  rw [shifted_self hf,shifted_self hg]
  field_simp
  ring

namespace Common

variable (q : Quantile L f X) (r : Quantile R g Y)
  (c : Common (traceDensity f X) (traceDensity g Y) M ρ p Z)
include q r c

theorem gap (a b h : ℝ) : crossCost h L R f g a b - selfCost h M ρ = skewGap M h ρ p := by
  let : IsProbabilityMeasure (intervalLaw M ρ) := c.quant.density.prob
  let := shifted_prob q.density a
  let := shifted_prob r.density b
  have hw : wassersteinSq (shiftedLaw L f a) (shiftedLaw R g b) ≠ ∞ := by
    rw [← cost_zero]; exact transport_finite _ _ _ _
  dsimp only [crossCost,selfCost,skewGap]
  rw [c.reduction q r,ENNReal.toReal_add hw (transport_finite _ _ _ _),c.entropy q r]
  ring

theorem relative (a b : ℝ) (hh : 0 < h) (hd : GaussianScaling (seg M) h ρ d) :
    IsGLB (relativeValues (intervalLaw M ρ) (selfPlan M h d) (perturb (oriented p) p h))
      (crossCost h L R f g a b - selfCost h M ρ) := by
  have e := c.aligned q r a b
  rw [c.gap q r]
  exact hd.relative c.quant.density hh e.continuous (fun z _ => oriented_nonneg p z) e.cont

theorem skew (a b : ℝ) :
    (fun h => crossCost h L R f g a b - selfCost h M ρ -
      h^2/48*skewIntegral M ρ p) =O[𝓝[>] 0] (fun h => h^3) := by
  simp_rw [c.gap q r]
  exact skew_expansion (c.aligned q r a b) c.quant.density c.quant.smooth c.smooth

end Common

theorem cross_expansion (hL : 0 < L) (hR : 0 < R)
    (hf : Density volume (seg L) f) (hg : Density volume (seg R) g)
    (hdf : ContDiffOn ℝ 2 f (seg L)) (hdg : ContDiffOn ℝ 2 g (seg R)) :
    ∃ X Y M ρ p Z, Quantile L f X ∧ Quantile R g Y ∧
      Common (traceDensity f X) (traceDensity g Y) M ρ p Z ∧
      ∀ a b : ℝ, (fun h => crossCost h L R f g a b - selfCost h M ρ -
        h^2/48*skewIntegral M ρ p) =O[𝓝[>] 0] (fun h => h^3) := by
  obtain ⟨X,q⟩ := quantile_exists hL hf hdf
  obtain ⟨Y,r⟩ := quantile_exists hR hg hdg
  obtain ⟨M,ρ,p,Z,c⟩ := common_exists q r
  exact ⟨X,Y,M,ρ,p,Z,q,r,c,c.skew q r⟩

end SinkhornBoundary
