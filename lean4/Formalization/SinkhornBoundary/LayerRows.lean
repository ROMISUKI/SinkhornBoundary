module

public import Formalization.SinkhornBoundary.TwoEnds

/-! ## Exponentially small row defect and Gaussian moment errors -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def envelopeMoment (c : ℝ) (n : ℕ) := ∫ r, |r|^n * G r * envelope c r
def stripWeight (c L h x : ℝ) := exp (-c*(x/h)) + exp (-c*((L-x)/h))

theorem envelopeMoment_nn (c : ℝ) (n : ℕ) : 0 ≤ envelopeMoment c n :=
  integral_nonneg fun r => mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg r) _) (G_pos r).le)
    (envelope_pos _ _).le

theorem stripWeight_pos (c L h x : ℝ) : 0 < stripWeight c L h x := by
  unfold stripWeight; positivity

variable {m : ℝ → ℝ} {s t x h L c B : ℝ}

theorem IsProfile.bounds_data (hm : IsProfile m) : ∃ c B, WallBounds m c B := by
  obtain ⟨c, hc, B, hb, h⟩ := hm.wall_bounds
  exact ⟨c, B, hm, hc, hb, h⟩

theorem IsProfile.bridge_meas (hm : IsProfile m) (s t : ℝ) : Measurable (bridge m s t) :=
  (hm.wall_meas s).mul ((hm.wall_meas t).comp measurable_neg)

namespace WallBounds

variable (p : WallBounds m c B)
include p

theorem gb_int (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun r => G r * bridge m s t r) := by
  refine G_int.mul_bdd (c := B*B) (p.profile.bridge_meas _ _).aestronglyMeasurable
    (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, bridge, abs_mul]
  exact mul_le_mul (p.bound _ hs r).1 (p.bound _ ht (-r)).1 (abs_nonneg _)
    (zero_le_one.trans p.size)

theorem cancel (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ r, G r * bridge m s t r) - 1 =
      ∫ r, G r * ((wall m s r-1)*(wall m t (-r)-1)) := by
  have hi := p.gb_int hs ht
  have h₁ := G_int.mul_bdd (c := B) (p.profile.wall_meas s).aestronglyMeasurable
    (.of_forall fun r => (p.bound _ hs r).1)
  have h₂ : Integrable (fun r => G r * wall m t (-r)) :=
    G_int.mul_bdd (c := B) ((p.profile.wall_meas t).comp measurable_neg).aestronglyMeasurable
      (.of_forall fun r => (p.bound _ ht (-r)).1)
  have he : ∫ r, G r * wall m t (-r) = 1 := by
    rw [← integral_neg_eq_self (fun r => G r * wall m t (-r))]
    simp_rw [G_even, neg_neg, p.profile.wall_mass ht]
  have h₃ : Integrable (fun r => G r * bridge m s t r - G r * wall m s r) := hi.sub h₁
  have h₄ : Integrable (fun r => G r * bridge m s t r - G r * wall m s r -
      G r * wall m t (-r)) := h₃.sub h₂
  have he' (r : ℝ) : G r * ((wall m s r-1)*(wall m t (-r)-1)) =
      G r * bridge m s t r - G r * wall m s r - G r * wall m t (-r) + G r := by
    unfold bridge; ring
  simp_rw [he']
  rw [integral_add h₄ G_int, integral_sub h₃ h₂, integral_sub hi h₁, he,
    p.profile.wall_mass hs, G_mass]
  ring

theorem normalized_row (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(∫ r, G r * bridge m s t r) - 1| ≤
      2 * B^2 * exp (-c*(s+t)) * envelopeMoment c 0 := by
  have hi := envelope_int 0 c
  have h₀ : Integrable (fun r => G r * envelope c r) := by simpa using hi
  rw [p.cancel hs ht, ← Real.norm_eq_abs]
  unfold envelopeMoment
  simp only [pow_zero, one_mul]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (h₀.const_mul _)
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G_pos r)]
  linarith only [mul_le_mul_of_nonneg_left (p.interaction_bound hs ht r) (G_pos r).le]

theorem row_error (hh : 0 < h) (hx : x ∈ Icc 0 L) :
    |(∫ y in Icc 0 L, J m L h x y) - 1| ≤
      (2 * B^2 * envelopeMoment c 0) * exp (-(c*L)/h) := by
  have he := J_scale m hh L x (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  have ha := p.normalized_row (div_nonneg hx.1 hh.le)
    (div_nonneg (sub_nonneg.mpr hx.2) hh.le)
  rw [show -c*(x/h+(L-x)/h) = -(c*L)/h by ring] at ha
  linarith

theorem moment_error (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    ∫ r, |r|^n * G r * |bridge m s t r - 1| ≤
      B^2 * (exp (-c*s)+exp (-c*t)) * envelopeMoment c n := by
  let R := B^2 * (exp (-c*s)+exp (-c*t))
  have h₁ := (envelope_int n c).const_mul R
  have h₂ (r : ℝ) : |r|^n * G r * |bridge m s t r - 1| ≤
      R * (|r|^n * G r * envelope c r) := by
    rw [mul_left_comm R]
    exact mul_le_mul_of_nonneg_left (p.bridge_bound hs ht r)
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (G_pos r).le)
  unfold envelopeMoment
  rw [← integral_const_mul]
  apply integral_mono _ h₁ h₂
  have hmeas := p.profile.bridge_meas s t
  refine h₁.mono' (by unfold G; fun_prop) (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (mul_nonneg (pow_nonneg (abs_nonneg _) _) (G_pos _).le) (abs_nonneg _))]
  exact h₂ r

end WallBounds

theorem two_ended_row (hm : IsProfile m) :
    ∃ c > 0, ∃ D ≥ 0, ∀ L h : ℝ, 0 < h → ∀ x ∈ Icc 0 L,
      |(∫ y in Icc 0 L, J m L h x y) - 1| ≤ D * exp (-(c*L)/h) := by
  obtain ⟨c, B, p⟩ := hm.bounds_data
  exact ⟨c, p.pos, 2*B^2*envelopeMoment c 0,
    mul_nonneg (by positivity) (envelopeMoment_nn _ _), fun _ _ hh _ hx => p.row_error hh hx⟩

theorem two_ended_moment (hm : IsProfile m) :
    ∃ c > 0, ∀ n : ℕ, ∃ D ≥ 0, ∀ L h : ℝ, 0 < h → ∀ x ∈ Icc 0 L,
      ∫ r, |r|^n * G r *
        |(Icc 0 L).indicator (fun y => layer m L h x * layer m L h y) (x-h*r) - 1| ≤
          D * exp (-c*(min x (L-x)/h)) := by
  obtain ⟨c, B, p⟩ := hm.bounds_data
  refine ⟨c, p.pos, fun n => ⟨2*B^2*envelopeMoment c n,
    mul_nonneg (by positivity) (envelopeMoment_nn _ _), ?_⟩⟩
  intro L h hh x hx
  simp_rw [← bridge_eq m hh]
  apply (p.moment_error (div_nonneg hx.1 hh.le) (div_nonneg (sub_nonneg.mpr hx.2) hh.le) n).trans
  have hc := p.pos
  have h₁ : exp (-c*(x/h)) ≤ exp (-c*(min x (L-x)/h)) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right (min_le_left _ _) hh.le)
      (neg_nonpos.mpr hc.le))
  have h₂ : exp (-c*((L-x)/h)) ≤ exp (-c*(min x (L-x)/h)) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right (min_le_right _ _) hh.le)
      (neg_nonpos.mpr hc.le))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (mul_nonneg (sq_nonneg B) (envelopeMoment_nn c n))]

end SinkhornBoundary
