module

public import Formalization.SinkhornBoundary.HalfLine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The oscillating normal trace obstruction. The integral uses the actual
half-line scaling of §2. This module makes no assertion about the OT remainder. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter SinkhornBoundary
open scoped Topology

namespace NonAffineSinkhorn.Trace

def phase (t : ℝ) := sin (log (1 + |log t|))
def osc (t : ℝ) := t * phase t

theorem phase_bound (x : ℝ) : |phase x| ≤ 1 := abs_sin_le_one _

theorem log_one_lip (x y : ℝ) :
    |log (1+|x|) - log (1+|y|)| ≤ |x-y| := by
  have h (a b : ℝ) : log (1+|a|) - log (1+|b|) ≤ |a-b| := by
    have ha : 0 < 1+|a| := by positivity
    have hb : 0 < 1+|b| := by positivity
    rw [← log_div ha.ne' hb.ne']
    refine (log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb]
    nlinarith [abs_sub_abs_le_abs_sub a b, mul_nonneg (abs_nonneg (a-b)) (abs_nonneg b)]
  rw [abs_le]
  have h' := h y x
  rw [abs_sub_comm] at h'
  exact ⟨by linarith, h x y⟩

theorem osc_bound {x : ℝ} (hx : 0 ≤ x) : |osc x| ≤ x := by
  rw [osc, abs_mul, abs_of_nonneg hx]
  exact mul_le_of_le_one_right hx (phase_bound x)

theorem osc_lip_ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |osc x - osc y| ≤ 2 * (y - x) := by
  rcases hx.eq_or_lt with rfl|h
  · simpa [osc] using (osc_bound hxy).trans (show y ≤ 2*(y-0) by linarith)
  have hy := h.trans_le hxy
  have h₁ : |phase x - phase y| ≤ log y - log x := by
    apply (abs_sin_sub_sin_le _ _).trans
    refine (log_one_lip _ _).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log h hxy))]
    linarith
  have h₂ : x * (log y - log x) ≤ y-x := by
    rw [← log_div hy.ne' h.ne']
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx).trans_eq
    field_simp
  rw [show osc x - osc y = x*(phase x-phase y)+(x-y)*phase y by unfold osc; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos h, abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hx,
    mul_le_mul_of_nonneg_left (phase_bound y) (neg_nonneg.mpr (sub_nonpos.mpr hxy))]

theorem osc_lipschitz : LipschitzOnWith 2 osc (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact osc_lip_ordered hx h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact osc_lip_ordered hy h

def angle (θ : ℝ) (n : ℕ) := θ + n * (2 * π)
def step (θ : ℝ) (n : ℕ) := exp (1 - exp (angle θ n))

theorem angle_top (θ : ℝ) : Tendsto (angle θ) atTop atTop :=
  tendsto_atTop.2 fun b =>
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((b-θ)/(2*π)))).mono
      fun n hn => by
        unfold angle
        linarith [(div_le_iff₀ (show 0 < 2 * π by positivity)).mp hn]

theorem step_zero (θ : ℝ) : Tendsto (step θ) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot.comp ?_, .of_forall fun n => exp_pos _⟩
  exact tendsto_atBot.2 fun b => ((tendsto_exp_atTop.comp (angle_top θ)).eventually
    (eventually_ge_atTop (1-b))).mono fun n hn => by
      change 1 - exp (angle θ n) ≤ b
      change 1-b ≤ exp (angle θ n) at hn
      linarith

theorem phase_limit (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => phase (step θ n * b)) atTop (𝓝 (sin θ)) := by
  have ht := tendsto_exp_atTop.comp (angle_top θ)
  have hr : Tendsto (fun n => 1 - log b / exp (angle θ n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := log b)).div_atTop ht)
  have hs := (Real.continuous_sin.tendsto _).comp
    ((tendsto_const_nhds (x := θ)).add (hr.log one_ne_zero))
  rw [log_one, add_zero] at hs
  apply hs.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop (1 + log b))] with n hn
  simp only [Function.comp_apply]
  change 1 + log b < exp (angle θ n) at hn
  rw [phase, step, log_mul (exp_pos _).ne' hb.ne', log_exp,
    abs_of_neg (by linarith : 1 - exp (angle θ n) + log b < 0)]
  have he : 1 + -(1 - exp (angle θ n) + log b) =
      exp (angle θ n) * (1 - log b / exp (angle θ n)) := by
    field_simp
    ring
  rw [he, log_mul (exp_pos _).ne' (by
    apply ne_of_gt
    rw [sub_pos, div_lt_iff₀ (exp_pos _)]
    linarith), log_exp, angle]
  rw [show θ + n * (2 * π) + log (1 - log b / exp (θ + n * (2*π))) =
    θ + log (1 - log b / exp (θ + n * (2*π))) + n * (2*π) by ring,
    sin_add_nat_mul_two_pi]

def moment (m : ℝ → ℝ) := ∫ s, s * log (m s) ∂ν

/-- The trace quotient for a normal dilation by `b`. One factor `b` comes
from the surface density and one from rescaling the normal displacement. -/
def layer (m : ℝ → ℝ) (b h : ℝ) :=
  b^2 * ∫ s, phase (h * (b*s)) * (s * log (m s)) ∂ν

theorem layer_limit {m : ℝ → ℝ} (hm : IsProfile m) (θ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => layer m b (step θ n)) atTop (𝓝 (b^2 * (sin θ * moment m))) := by
  have hi : Integrable (fun s => s * log (m s)) ν := by
    simpa [ν, ray, IntegrableOn] using hm.log_moment_integrable 1
  unfold layer moment
  rw [← integral_const_mul]
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (fun s => ‖s * log (m s)‖) ?_ hi.norm ?_ ?_
  · intro n
    have h : Measurable (fun s => phase (step θ n * (b*s))) := by
      unfold phase
      fun_prop
    exact h.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · intro n
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (phase_bound _)
  · filter_upwards [ae_ray] with s hs
    rcases hs.eq_or_lt with he|hp
    · simp [← he]
    · exact (phase_limit θ (mul_pos hb hp)).mul_const _

def difference (m : ℝ → ℝ) (b h : ℝ) :=
  layer m b h - layer m 1 h / 2 - layer m (b^2) h / 2

theorem difference_limit {m : ℝ → ℝ} (hm : IsProfile m) (θ : ℝ) {b : ℝ}
    (hb : 0 < b) :
    Tendsto (fun n => difference m b (step θ n)) atTop
      (𝓝 (-(1-b^2)^2 / 2 * (sin θ * moment m))) := by
  convert! ((layer_limit hm θ hb).sub ((layer_limit hm θ zero_lt_one).div_const 2)).sub
    ((layer_limit hm θ (pow_pos hb 2)).div_const 2) using 2
  ring

theorem difference_no_limit {m : ℝ → ℝ} (hm : IsProfile m) {b : ℝ} (hb : 0 < b)
    (hne : b ≠ 1) (L : ℝ) : ¬ Tendsto (difference m b) (𝓝[>] 0) (𝓝 L) := by
  intro hl
  have hu (θ : ℝ) := tendsto_nhds_unique (hl.comp (step_zero θ)) (difference_limit hm θ hb)
  have e := (hu (π/2)).symm.trans (hu (-(π/2)))
  rw [sin_neg, sin_pi_div_two] at e
  have hc : 0 < moment m := lt_trans (by norm_num : (0:ℝ) < 1/32) hm.strict_moments.2
  have hsq : 1-b^2 ≠ 0 := by
    intro h
    apply hne
    nlinarith
  linarith only [e, mul_pos (sq_pos_of_ne_zero hsq) hc]

theorem actual_profile_obstruction :
    ∃ m, IsProfile m ∧ LipschitzOnWith 2 osc (Ici 0) ∧
      ∀ b : ℝ, 0 < b → b ≠ 1 → ∀ L, ¬ Tendsto (difference m b) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨m, hm, _⟩ := half_line_profile
  exact ⟨m, hm, osc_lipschitz, fun _ hb hne => difference_no_limit hm hb hne⟩

end NonAffineSinkhorn.Trace
