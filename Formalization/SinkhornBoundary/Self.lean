module

public import Formalization.SinkhornBoundary.ScalingError
public import Formalization.SinkhornBoundary.BoundaryTerm
public import Formalization.SinkhornBoundary.MassDefect

/-! ## Proposition 3.1: the centered self-cost on an interval -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped Topology ENNReal

namespace SinkhornBoundary

variable {ρ a : ℝ → ℝ} {L h : ℝ}

theorem self_decomposition (hp : Density volume (seg L) ρ) (hh : 0 < h)
    (ha : GaussianScaling (seg L) h ρ a) :
    selfCost h L ρ = layerTerm L h ρ + massDefect L h ρ + gain L h ρ a := by
  have hr : Integrable (fun x => ρ x * log (ρ x)) (dx L) :=
    (hp.cont.mul (hp.cont.log (fun x hx => (hp.pos x hx).ne'))).integrableOn_Icc
  have hl : Integrable (fun x => ρ x * log (layer profile L h x)) (dx L) :=
    (hp.cont.mul ((layer_cont isProfile_profile hh).log
      (fun _ hx => (layer_pos isProfile_profile hh hx).ne'))).integrableOn_Icc
  have ht : ∫ x, ρ x * log (trial profile ρ L h x) ∂dx L =
      intervalEnt L ρ / 2 + ∫ x, ρ x * log (layer profile L h x) ∂dx L := by
    unfold intervalEnt entropy
    rw [← integral_div, ← integral_add (hr.div_const 2) hl]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only [trial]
    rw [log_mul (root_pos hp hx).ne' (layer_pos isProfile_profile hh hx).ne',
      root, log_sqrt (hp.pos x hx).le]
    ring
  rw [(ha.value hh hp).2.2.2, gain, trialGain, ht, hp.mass, layerTerm, massDefect]
  unfold dx seg
  ring

theorem self_estimate (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 →
      |selfCost h L ρ - (2*C*h*endpointSum L ρ +
        h^2*(2*C₁*inwardSum L ρ + fisher L ρ/16))| ≤ D*h^3 := by
  obtain ⟨_, p⟩ := smooth_bounds hL hf
  obtain ⟨D, hd, hl⟩ := layer_expansion hL p
  obtain ⟨E, he, hm⟩ := mass_expansion hL hp hf
  obtain ⟨F, hf', hg⟩ := scaling_gain hL hp hf
  obtain ⟨_, _, _, _, hs⟩ := interval_scaling hL hp.cont hp.pos
  refine ⟨D+E+F, by positivity, fun h hh h₁ => ?_⟩
  obtain ⟨a, ha, _⟩ := hs h hh (le_min_iff.mp h₁).1
  have hl' := abs_le.mp (hl h hh)
  have hm' := abs_le.mp (hm h hh)
  have hg' := abs_le.mp (hg h hh h₁ a ha).2
  rw [self_decomposition hp hh ha, abs_le]
  constructor <;> linarith

/-- The cost here is the infimum over all probability couplings, with full
squared cost and relative entropy with respect to the product law. -/
theorem self_expansion (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    (fun h => selfCost h L ρ - (2*C*h*(ρ 0 + ρ L) +
      h^2*(2*C₁*(slope L ρ 0 - slope L ρ L) + fisher L ρ/16))) =O[𝓝[>] 0]
      (fun h : ℝ => h^3) := by
  obtain ⟨D, _, he⟩ := self_estimate hL hp hf
  refine isBigO_iff.mpr ⟨D, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min hL zero_lt_one)] with h hh
  simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 3)]
  exact he _ hh.1 hh.2

/-- Simultaneous control of the value, optimizer and trial errors with
constants independent of `h`; no choice of a scaling family is required. -/
theorem interval_self (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 →
      entropicCost (h^2) (intervalLaw L ρ) (intervalLaw L ρ) ≠ ∞ ∧
      |selfCost h L ρ - (2*C*h*(ρ 0 + ρ L) +
        h^2*(2*C₁*(slope L ρ 0 - slope L ρ L) + fisher L ρ/16))| ≤ D*h^3 ∧
      ∃ a, GaussianScaling (seg L) h ρ a ∧
        (∀ b, GaussianScaling (seg L) h ρ b → EqOn b a (seg L)) ∧
        √(∫ x, (a x - trial profile ρ L h x)^2 ∂dx L) ≤ D*h^((3:ℝ)/2) ∧
        (∫ x, |a x - root ρ x| ∂dx L) ≤ D*h := by
  obtain ⟨D, hd, he⟩ := self_estimate hL hp hf
  obtain ⟨M, hm, hn⟩ := scaling_norms hL hp hf
  obtain ⟨_, _, _, _, hs⟩ := interval_scaling hL hp.cont hp.pos
  refine ⟨max D M, by positivity, fun h hh h₁ => ?_⟩
  obtain ⟨a, ha, _, hu⟩ := hs h hh (le_min_iff.mp h₁).1
  obtain ⟨hi, hj⟩ := hn h hh h₁ a ha
  exact ⟨(ha.value hh hp).2.2.1, (he h hh h₁).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), a, ha, hu,
    hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
    hj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)⟩

end SinkhornBoundary
