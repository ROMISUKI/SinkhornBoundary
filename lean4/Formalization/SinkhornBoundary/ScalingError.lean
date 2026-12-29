module

public import Formalization.SinkhornBoundary.TrialError

/-! ## The two norm estimates in (3.2) -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

variable {ρ a : ℝ → ℝ} {L h : ℝ}

theorem layer_localization :
    ∃ c > 0, ∃ D ≥ 0, ∀ L h : ℝ, 0 < h → ∀ x ∈ seg L,
      |layer profile L h x - 1| ≤ D * stripWeight c L h x := by
  obtain ⟨c, hc, A, ha, he⟩ := isProfile_profile.decay
  obtain ⟨B, hb⟩ := isProfile_profile.abs_bound
  have hb₀ := (abs_nonneg _).trans (hb 0 le_rfl)
  refine ⟨c, hc, A*B+A, by positivity, fun L h hh x hx => ?_⟩
  have hs := div_nonneg hx.1 hh.le
  have ht := div_nonneg (sub_nonneg.mpr hx.2) hh.le
  rw [layer, show ∀ a b : ℝ, a*b-1 = (a-1)*b+(b-1) from fun a b => by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, stripWeight, mul_add]
  apply add_le_add
  · apply (mul_le_mul (he _ hs) (hb _ ht) (abs_nonneg _) (by positivity)).trans
    linarith only [mul_nonneg ha.le (exp_pos (-c*(x/h))).le]
  · exact (he _ ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (exp_pos _).le)

theorem trial_root_L1 (hL : 0 < L) (hp : Density volume (seg L) ρ) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h →
      (∫ x, |trial profile ρ L h x - root ρ x| ∂dx L) ≤ D*h := by
  obtain ⟨c, hc, D, hd, he⟩ := layer_localization
  obtain ⟨z, hz, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) (root_cont hp)
  have hz₀ := root_pos hp hz
  refine ⟨root ρ z*D*(2/c), by positivity, fun h hh => ?_⟩
  apply (le_abs_self _).trans
  apply le_trans (strip_integral hL.le hc hh (u := 0) (v := root ρ z*D)
    (by positivity) ?_) (le_of_eq (by ring))
  intro x hx
  rw [abs_abs, trial, ← mul_sub_one, abs_mul, abs_of_pos (root_pos hp hx), zero_add, mul_assoc]
  exact mul_le_mul (hm hx) (he L h hh x hx) (abs_nonneg _) hz₀.le

theorem scaling_gain (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 → ∀ a, GaussianScaling (seg L) h ρ a →
      (∫ x, (a x - trial profile ρ L h x)^2 ∂dx L) ≤ D*h^3 ∧ |gain L h ρ a| ≤ D*h^3 := by
  obtain ⟨M, hm, hs⟩ := trial_stability hL hp
  obtain ⟨R, hr, he⟩ := residual_squared hL hp hf
  refine ⟨M*R, by positivity, fun h hh h₁ a ha => ?_⟩
  obtain ⟨hi, hj⟩ := hs h hh (le_min_iff.mp h₁).1 a ha
  rw [mul_assoc M]
  have ht := mul_le_mul_of_nonneg_left (he h hh (le_min_iff.mp h₁).2) hm
  exact ⟨hi.trans ht, hj.trans ht⟩

theorem scaling_norms (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 → ∀ a, GaussianScaling (seg L) h ρ a →
      √(∫ x, (a x - trial profile ρ L h x)^2 ∂dx L) ≤ D*h^((3:ℝ)/2) ∧
      (∫ x, |a x - root ρ x| ∂dx L) ≤ D*h := by
  obtain ⟨M, hm, hs⟩ := scaling_gain hL hp hf
  obtain ⟨R, hr, he⟩ := trial_root_L1 hL hp
  refine ⟨√M + (L + M + R), by positivity, fun h hh h₁ a ha => ?_⟩
  have hi := (hs h hh h₁ a ha).1
  constructor
  · apply (Real.sqrt_le_sqrt hi).trans
    have hr : √(h^3) = h^((3:ℝ)/2) := by
      rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]
      norm_num
    rw [sqrt_mul hm, hr]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  let b := trial profile ρ L h
  have hb : ContinuousOn b (seg L) := trial_cont isProfile_profile hp hh
  have ia : Integrable (fun x => |a x-root ρ x|) (dx L) :=
    (ha.cont.sub (root_cont hp)).abs.integrableOn_Icc
  have ib : Integrable (fun x => |b x-root ρ x|) (dx L) :=
    (hb.sub (root_cont hp)).abs.integrableOn_Icc
  have ic : Integrable (fun x => (a x-b x)^2) (dx L) :=
    ((ha.cont.sub hb).pow 2).integrableOn_Icc
  have id' : Integrable (fun _ : ℝ => h) (dx L) := integrable_const _
  have hu : ∫ x, |a x-root ρ x| ∂dx L ≤
      ∫ x, h + (a x-b x)^2/h + |b x-root ρ x| ∂dx L := by
    apply integral_mono ia ((id'.add (ic.div_const h)).add ib)
    intro x
    apply (abs_sub_le (a x) (b x) (root ρ x)).trans
    apply add_le_add_left
    rw [Pi.add_apply, ← sub_le_iff_le_add', le_div_iff₀ hh]
    nlinarith [sq_abs (a x-b x), sq_nonneg (h-|a x-b x|)]
  rw [integral_add (id'.fun_add (ic.div_const h)) ib, integral_add id' (ic.div_const h),
    integral_div, seg_const hL.le] at hu
  have h₂ : (∫ x, (a x-b x)^2 ∂dx L)/h ≤ M*h := by
    rw [div_le_iff₀ hh]
    apply hi.trans
    linarith only [mul_le_mul_of_nonneg_left (le_min_iff.mp h₁).2 (show 0 ≤ M*h^2 by positivity)]
  have h₃ : (∫ x, |b x-root ρ x| ∂dx L) ≤ R*h := he h hh
  linarith only [hu, h₂, h₃, mul_nonneg (sqrt_nonneg M) hh.le]

end SinkhornBoundary
