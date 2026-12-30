module

public import Formalization.SinkhornBoundary.LostMass

/-! ## The strict moment bounds in Proposition 2.3

We integrate the relative entropy density with first-coordinate weight
`w`. For the constant and linear weights this gives both identities by
one Fubini argument. All cancellations are between integrable terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace SinkhornBoundary

def planRay (m : ℝ → ℝ) (x y : ℝ) := m x * G (x-y) * m y

def entropyDensity (m : ℝ → ℝ) (z : ℝ × ℝ) :=
  G (z.1-z.2) * (m z.1*m z.2 * (log (m z.1) + log (m z.2)) - m z.1*m z.2 + 1)

def weightedDefect (m w : ℝ → ℝ) (z : ℝ × ℝ) :=
  w z.1 * ((m z.1*m z.2-1) * G (z.1-z.2))

def weightedLog (m w : ℝ → ℝ) (z : ℝ × ℝ) :=
  w z.1 * log (m z.1) * planRay m z.1 z.2

def logFlux (m : ℝ → ℝ) (z : ℝ × ℝ) :=
  log (m z.1) * m z.1 * Gd z.1 z.2 * m z.2

theorem entropy_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a*b * (log a + log b) - a*b + 1 := by
  have hp := mul_pos ha hb
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hp.ne', log_mul ha.ne' hb.ne'] at h
  linarith

theorem entropy_pos {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    0 < a*b * (log a + log b) - a*b + 1 := by
  have hp := one_lt_mul_of_lt_of_le ha hb.le
  have hp₀ := zero_lt_one.trans hp
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (inv_pos.mpr hp₀)
    (inv_ne_one.mpr hp.ne')) hp₀
  rw [log_inv, mul_sub, mul_inv_cancel₀ hp₀.ne',
    log_mul (zero_lt_one.trans ha).ne' (zero_lt_one.trans hb).ne'] at h
  linarith

namespace IsProfile

variable {m w : ℝ → ℝ} {b : ℝ}

theorem entropy_strict (hm : IsProfile m) (hw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (hp : ∀ x, 0 < x → 0 < w x)
    (hi : Integrable (fun z => w z.1 * entropyDensity m z) quadrant) :
    0 < ∫ z, w z.1 * entropyDensity m z ∂quadrant := by
  have hn : 0 ≤ᵐ[quadrant] (fun z => w z.1 * entropyDensity m z) := by
    filter_upwards [ae_quadrant] with z hz
    exact mul_nonneg (hw _ hz.1) (mul_nonneg (G_pos _).le
      (entropy_nonneg (hm.pos _ hz.1) (hm.pos _ hz.2)))
  have h₀ : 1 < m 0 := (one_lt_exp_iff.mpr (show 0 < log (m 0) by rw [hm.log_zero]; norm_num))
    |>.trans_eq (exp_log (hm.pos 0 le_rfl))
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), 1 < m x :=
    ((hm.cont 0 le_rfl).mono Ioi_subset_Ici_self).eventually (lt_mem_nhds h₀)
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hv : 0 < ν (Ioo 0 u) := by
    rw [ν, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 u ⊆ ray from fun _ hx => hx.1.le)]
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hu
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  refine lt_of_lt_of_le (a := 0) (b := quadrant (Ioo 0 u ×ˢ Ioo 0 u))
    (by rw [quadrant, Measure.prod_prod]; exact ENNReal.mul_pos hv.ne' hv.ne')
    (measure_mono ?_)
  intro z hz
  exact (mul_pos (hp _ hz.1.1) (mul_pos (G_pos _) (entropy_pos (h hz.1) (h hz.2)))).ne'

theorem log_int (hm : IsProfile m) : Integrable (fun x => log (m x)) ν := by
  simpa [ν, ray, IntegrableOn] using hm.log_moment_integrable 0

theorem logFlux_int (hm : IsProfile m) : Integrable (logFlux m) quadrant :=
  hm.mul_second (Gd_kernel_integrable (hm.mul_m hm.log_int))

theorem integral_logFlux (hm : IsProfile m) : ∫ z, logFlux m z ∂quadrant = 1/8 := by
  have he (x : ℝ) : ∫ y, logFlux m (x,y) ∂ν = log (m x)*flux m x := by
    unfold logFlux flux row
    dsimp
    simp_rw [mul_assoc, integral_const_mul]
  have hi := hm.logFlux_int.integral_prod_left
  simp_rw [he] at hi
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => log (m x)^2)
      ((-2) * (log (m x) * flux m x)) x := by
    convert (hm.log_deriv x hx).pow 2 using 1
    norm_num
    ring
  have ht : Tendsto (fun x => log (m x)^2) atTop (𝓝 0) := by simpa using hm.log_tendsto.pow 2
  have hq := integral_ray_deriv (hm.log_cont.pow 2) hd (hi.const_mul _) ht
  rw [integral_const_mul, Pi.pow_apply, hm.log_zero] at hq
  rw [integral_prod _ hm.logFlux_int]
  simp_rw [he]
  linarith

theorem weightedLog_int (hm : IsProfile m) (hl : Integrable (fun x => w x * log (m x)) ν) :
    Integrable (weightedLog m w) quadrant := by
  apply (hm.mul_second (G_kernel_integrable (hm.mul_m hl))).congr
  filter_upwards with z
  unfold weightedLog planRay
  ring

theorem integral_weightedLog (hm : IsProfile m) (hl : Integrable (fun x => w x * log (m x)) ν) :
    ∫ z, weightedLog m w z ∂quadrant = ∫ x, w x * log (m x) ∂ν := by
  rw [integral_prod _ (hm.weightedLog_int hl)]
  apply integral_congr_ae
  filter_upwards [ae_ray] with x hx
  unfold weightedLog planRay
  dsimp
  rw [integral_const_mul]
  simp_rw [mul_assoc (m x), integral_const_mul]
  rw [show m x * (∫ y, G (x-y)*m y ∂ν) = 1 from hm.eq x hx, mul_one]

theorem weightedDefect_int (hm : IsProfile m) (hw : ∀ x y, w y - w x = b*(y-x))
    (hi : Integrable (fun x => w x * (m x-1)) ν) :
    Integrable (weightedDefect m w) quadrant := by
  have h₁ := hm.mul_second (G_kernel_integrable hi)
  have h₂ := G_kernel_integrable hi
  have h₃ := (Gd_kernel_integrable hm.diff_int).const_mul (b/2)
  apply (h₁.add (h₂.add h₃).swap).congr
  filter_upwards with z
  simp only [weightedDefect, Pi.add_apply, Function.comp_apply, Prod.fst_swap,
    Prod.snd_swap, Gd, G_swap z.1 z.2]
  linear_combination (m z.2-1)*G (z.1-z.2) * (hw z.1 z.2)

theorem integral_weightedDefect (hm : IsProfile m) (hw : ∀ x y, w y - w x = b*(y-x))
    (hi : Integrable (fun x => w x * (m x-1)) ν) :
    ∫ z, weightedDefect m w z ∂quadrant = ∫ x, w x * missing x ∂ν := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  rw [integral_prod _ (hm.weightedDefect_int hw hi)]
  apply integral_congr_ae
  filter_upwards [ae_ray] with x hx
  have he (y : ℝ) : weightedDefect m w (x,y) =
      w x * (m x * (G (x-y)*m y) - G (x-y)) := by unfold weightedDefect; dsimp; ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub ((G_int_mul hm.cont hb x).const_mul _)
    (G_shift_int x).integrableOn, integral_const_mul,
    show m x * (∫ y, G (x-y)*m y ∂ν) = 1 from hm.eq x hx]
  rfl

theorem moment_inequality (hm : IsProfile m) (hw : ∀ x y, w y - w x = b*(y-x))
    (hn : ∀ x, 0 ≤ x → 0 ≤ w x) (hp : ∀ x, 0 < x → 0 < w x)
    (hi : Integrable (fun x => w x * (m x-1)) ν) (hl : Integrable (fun x => w x * log (m x)) ν) :
    0 < 2 * (∫ x, w x * log (m x) ∂ν) + b/16 - ∫ x, w x * missing x ∂ν := by
  let F := fun z => weightedLog m w z + b/2 * logFlux m z
  have he : (fun z => w z.1 * entropyDensity m z) = fun z =>
      (weightedLog m w z + F z.swap) - weightedDefect m w z := by
    funext z
    simp only [entropyDensity, F, weightedLog, weightedDefect, logFlux, Gd, planRay,
      Prod.fst_swap, Prod.snd_swap, G_swap z.1 z.2]
    linear_combination -(m z.1*m z.2*G (z.1-z.2)*log (m z.2)) * (hw z.1 z.2)
  have h₁ := hm.weightedLog_int hl
  have h₂ := hm.weightedDefect_int hw hi
  have hF : Integrable F quadrant := h₁.add (hm.logFlux_int.const_mul _)
  have h := hm.entropy_strict hn hp (by rw [he]; exact (h₁.add hF.swap).sub h₂)
  have hS : Integrable (fun z => F z.swap) quadrant := hF.swap
  have hT : Integrable (fun z => weightedLog m w z + F z.swap) quadrant := h₁.add hS
  rw [he, integral_sub hT h₂, integral_add h₁ hS,
    integral_prod_swap F, hm.integral_weightedLog hl, hm.integral_weightedDefect hw hi] at h
  unfold F at h
  rw [integral_add h₁ (hm.logFlux_int.const_mul _), integral_const_mul,
    hm.integral_weightedLog hl, hm.integral_logFlux] at h
  linarith

theorem strict_moments (hm : IsProfile m) :
    1/(4*√π) < ∫ x, log (m x) ∂ν ∧ 1/32 < ∫ x, x * log (m x) ∂ν := by
  have h₀ := hm.moment_inequality (w := fun _ => 1) (b := 0) (by intros; ring)
    (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one)
    (by simpa using hm.diff_int) (by simpa using hm.log_int)
  obtain ⟨c, hc, A, _, h⟩ := hm.decay
  have hi := (moment_of_decay hc (hm.cont.sub continuousOn_const) h 1).1
  have h₁ := hm.moment_inequality (w := fun x => x) (b := 1) (by intros; ring)
    (fun _ hx => hx) (fun _ hx => hx) (by simpa using hi)
    (by simpa [ν, ray, IntegrableOn] using hm.log_moment_integrable 1)
  simp only [one_mul, missing_mass] at h₀
  rw [missing_first] at h₁
  rw [show (1:ℝ)/(4*√π) = (1/(2*√π))/2 by ring]
  constructor <;> linarith

end IsProfile

theorem strict_constants : 1/(4*√π) < C ∧ 1/32 < C₁ := by
  simpa [C, C₁, logMoment, ray, ν] using isProfile_profile.strict_moments

end SinkhornBoundary
