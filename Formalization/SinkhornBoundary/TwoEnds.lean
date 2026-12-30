module

public import Formalization.SinkhornBoundary.HalfLine

/-! ## Interaction of the two boundary layers (§3)

In displacement coordinates the two single-wall factors each have mass
one. Thus the row defect is exactly the integral of the **product** of
their deviations from one. Exponential localization then controls the
interaction without partitioning the physical interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def layer (m : ℝ → ℝ) (L h x : ℝ) := m (x/h) * m ((L-x)/h)
def J (m : ℝ → ℝ) (L h x y : ℝ) := layer m L h x * gaussian h x y * layer m L h y

def wall (m : ℝ → ℝ) (s r : ℝ) := m s * ray.indicator m (s-r)
def bridge (m : ℝ → ℝ) (s t r : ℝ) := wall m s r * wall m t (-r)
def envelope (c r : ℝ) := 1 + exp (c*r) + exp (-c*r)

variable {m : ℝ → ℝ} {s t x h L c B : ℝ}

theorem G_even (r : ℝ) : G (-r) = G r := by simp [G]

theorem G_abs_int (n : ℕ) : Integrable (fun r => |r|^n * G r) := by
  have hs : (-1:ℝ) < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi := integrable_rpow_mul_exp_neg_mul_sq zero_lt_one hs
  simp only [Real.rpow_natCast, neg_one_mul] at hi
  have hj := hi.norm.div_const (√π)
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _),
    G, mul_div_assoc] using hj

theorem G_exp_abs_int (n : ℕ) (c : ℝ) :
    Integrable (fun r => |r|^n * G r * exp (c*r)) := by
  have hs : (-1:ℝ) < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2) hs
  simp only [Real.rpow_natCast] at hi
  refine (hi.norm.mul_const (exp (c^2/2) / √π)).mono'
    (by unfold G; fun_prop) ?_
  filter_upwards with r
  have he : exp (-(r^2)) * exp (c*r) ≤ exp (-(1/2)*r^2) * exp (c^2/2) := by
    rw [← exp_add, ← exp_add, exp_le_exp]; nlinarith [sq_nonneg (c-r)]
  simp only [G, Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_abs,
    abs_of_pos (exp_pos _), abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
  have hv := mul_le_mul_of_nonneg_left he (show 0 ≤ |r|^n by positivity)
  calc
    _ = |r|^n * (exp (-(r^2))*exp (c*r)) / √π := by ring
    _ ≤ |r|^n * (exp (-(1/2)*r^2)*exp (c^2/2)) / √π :=
      div_le_div_of_nonneg_right hv (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem envelope_int (n : ℕ) (c : ℝ) :
    Integrable (fun r => |r|^n * G r * envelope c r) := by
  have hi := ((G_abs_int n).add (G_exp_abs_int n c)).add (G_exp_abs_int n (-c))
  apply hi.congr
  filter_upwards with r
  simp only [Pi.add_apply, envelope]
  ring

theorem envelope_pos (c r : ℝ) : 0 < envelope c r := by unfold envelope; positivity

theorem integral_change_scale (f : ℝ → ℝ) (x : ℝ) (hh : 0 < h) :
    ∫ y, f y = h * ∫ r, f (x-h*r) := by
  have he := Measure.integral_comp_mul_left (fun y => f (x-y)) h
  rw [integral_sub_left_eq_self, smul_eq_mul, abs_of_pos (inv_pos.mpr hh)] at he
  rw [he, mul_inv_cancel_left₀ hh.ne']

theorem bridge_eq (m : ℝ → ℝ) (hh : 0 < h) (L x r : ℝ) :
    bridge m (x/h) ((L-x)/h) r =
      (Icc 0 L).indicator (fun y => layer m L h x * layer m L h y) (x-h*r) := by
  have h₁ : x/h-r = (x-h*r)/h := by field_simp
  have h₂ : (L-x)/h - -r = (L-(x-h*r))/h := by field_simp; ring
  unfold bridge wall
  rw [h₁, h₂]
  by_cases hz : x-h*r ∈ Icc 0 L
  · rw [indicator_of_mem hz, indicator_of_mem (show (x-h*r)/h ∈ ray from div_nonneg hz.1 hh.le),
      indicator_of_mem (show (L-(x-h*r))/h ∈ ray from div_nonneg (sub_nonneg.mpr hz.2) hh.le)]
    unfold layer
    ring
  rw [indicator_of_notMem hz]
  simp only [mem_Icc, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · rw [indicator_of_notMem (show (x-h*r)/h ∉ ray from
      not_le.mpr (div_neg_of_neg_of_pos hz hh))]
    ring
  · rw [indicator_of_notMem (show (L-(x-h*r))/h ∉ ray from
      not_le.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hz) hh))]
    ring

theorem J_scale (m : ℝ → ℝ) (hh : 0 < h) (L x : ℝ) (f : ℝ → ℝ) :
    ∫ y in Icc 0 L, J m L h x y * f y =
      ∫ r, G r * bridge m (x/h) ((L-x)/h) r * f (x-h*r) := by
  rw [← integral_indicator measurableSet_Icc, integral_change_scale _ x hh, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [bridge_eq m hh]
  by_cases hz : x-h*r ∈ Icc 0 L
  · rw [indicator_of_mem hz, indicator_of_mem hz, J, gaussian,
      show (x-(x-h*r))/h = r by field_simp; ring]
    field_simp
  · simp only [indicator_of_notMem hz, mul_zero, zero_mul]

namespace IsProfile

theorem wall_mass (hm : IsProfile m) (hs : 0 ≤ s) :
    ∫ r, G r * wall m s r = 1 := by
  rw [← integral_sub_left_eq_self _ volume s]
  have he (y : ℝ) : G (s-y) * wall m s (s-y) =
      m s * ray.indicator (fun y => G (s-y)*m y) y := by
    rw [wall, sub_sub_cancel]
    by_cases hy : y ∈ ray
    · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
    · simp [hy]
  simp_rw [he, integral_const_mul, integral_indicator measurableSet_Ici]
  exact hm.eq s hs

theorem wall_meas (hm : IsProfile m) (s : ℝ) : Measurable (wall m s) := by
  have hi : Measurable (ray.indicator m) := by
    classical
    exact hm.cont.measurable_piecewise continuousOn_const measurableSet_Ici
  exact measurable_const.mul (hi.comp (measurable_const.sub measurable_id))

theorem wall_bounds (hm : IsProfile m) :
    ∃ c > 0, ∃ B ≥ 1, ∀ s, 0 ≤ s → ∀ r, |wall m s r| ≤ B ∧
      |wall m s r - 1| ≤ B * exp (-c*s) * (1 + exp (c*r)) := by
  obtain ⟨c, hc, A, hA, hd⟩ := hm.decay
  obtain ⟨M, hM⟩ := hm.abs_bound
  have hM₀ := (abs_nonneg _).trans (hM 0 le_rfl)
  let B := 1 + M*M + A + M*A
  have hB : 1 ≤ B := by unfold B; nlinarith
  have hBA : A ≤ B := by unfold B; nlinarith
  have hBM : M*A ≤ B := by unfold B; nlinarith
  refine ⟨c, hc, B, hB, fun s hs r => ?_⟩
  have he : exp (-c*s) * exp (c*r) = exp (-c*(s-r)) := by rw [← exp_add]; ring_nf
  unfold wall
  rw [mul_add, mul_one, mul_assoc B, he]
  by_cases hy : 0 ≤ s-r
  · rw [indicator_of_mem (show s-r ∈ ray from hy), abs_mul]
    refine ⟨(mul_le_mul (hM s hs) (hM _ hy) (abs_nonneg _) hM₀).trans ?_, ?_⟩
    · unfold B; nlinarith
    · rw [show m s*m (s-r)-1 = (m s-1) + m s*(m (s-r)-1) by ring]
      refine (abs_add_le _ _).trans (add_le_add
        ((hd _ hs).trans (mul_le_mul_of_nonneg_right hBA (exp_pos _).le)) ?_)
      rw [abs_mul]
      exact (mul_le_mul (hM s hs) (hd _ hy) (abs_nonneg _) hM₀).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBM (exp_pos _).le)
  · rw [indicator_of_notMem (show s-r ∉ ray from hy), mul_zero, abs_zero, zero_sub,
      abs_neg, abs_one]
    have he' := one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le)
      (le_of_not_ge hy))
    exact ⟨zero_le_one.trans hB, le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hB)
      (exp_pos _).le) (one_le_mul_of_one_le_of_one_le hB he')⟩

end IsProfile

structure WallBounds (m : ℝ → ℝ) (c B : ℝ) : Prop where
  profile : IsProfile m
  pos : 0 < c
  size : 1 ≤ B
  bound : ∀ s, 0 ≤ s → ∀ r, |wall m s r| ≤ B ∧
    |wall m s r - 1| ≤ B * exp (-c*s) * (1 + exp (c*r))

namespace WallBounds

variable (p : WallBounds m c B)
include p

theorem bridge_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    |bridge m s t r - 1| ≤ B^2 * (exp (-c*s)+exp (-c*t)) * envelope c r := by
  have h₁ := p.bound _ hs r
  have h₂ := p.bound _ ht (-r)
  have hb : 0 ≤ B := zero_le_one.trans p.size
  have he₁ : 1 + exp (c*r) ≤ envelope c r := le_add_of_nonneg_right (exp_pos _).le
  have he₂ : 1 + exp (c*(-r)) ≤ envelope c r := by
    unfold envelope; rw [mul_neg, neg_mul]; linarith [exp_pos (c*r)]
  rw [bridge, show ∀ a b : ℝ, a*b-1 = (a-1)*b+(b-1) from fun a b => by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h₃ := mul_le_mul (h₁.2.trans (mul_le_mul_of_nonneg_left he₁ (by positivity))) h₂.1
    (abs_nonneg _) (mul_nonneg (by positivity) (envelope_pos _ _).le)
  have h₄ := h₂.2.trans (mul_le_mul_of_nonneg_left he₂ (by positivity))
  have h₅ := mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith [p.size])
    (mul_nonneg (exp_pos (-c*t)).le (envelope_pos c r).le)
  linarith only [h₃, h₄, h₅]

theorem interaction_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    |(wall m s r - 1) * (wall m t (-r) - 1)| ≤
      2 * B^2 * exp (-c*(s+t)) * envelope c r := by
  rw [abs_mul]
  apply (mul_le_mul (p.bound _ hs r).2 (p.bound _ ht (-r)).2
    (abs_nonneg _) ((abs_nonneg _).trans (p.bound _ hs r).2)).trans
  have he : (1+exp (c*r))*(1+exp (c*(-r))) ≤ 2*envelope c r := by
    have he' : exp (c*r)*exp (c*(-r)) = 1 := by rw [← exp_add, mul_neg, add_neg_cancel, exp_zero]
    unfold envelope
    rw [show -c*r = c*(-r) by ring]
    linarith [exp_pos (c*r), exp_pos (c*(-r))]
  rw [mul_add (-c) s t, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ B^2*exp (-c*s)*exp (-c*t) by positivity)]

end WallBounds
end SinkhornBoundary
