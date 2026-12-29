module

public import Formalization.SinkhornBoundary.Envelopes

/-! ## An explicit smooth damping of the Hermite primitive

Dividing by `1 + b (1+r²)³` controls all three ratios to the Gaussian.
With `b` proportional to `h` the second derivative changes by at most
`O(h)` times a fixed polynomial times `G`, including in the tails.
-/

@[expose] public section
noncomputable section

open Real

namespace SinkhornBoundary

def poly3 (r : ℝ) := radius r ^ 3
def damp (b r : ℝ) := 1 + b * poly3 r
def damp₁ (b r : ℝ) := 6*b * radius r ^ 2 * r
def damp₂ (b r : ℝ) := 24*b * radius r * r^2 + 6*b * radius r ^ 2
def φ (b r : ℝ) := ψ r / damp b r
def φ₁ (b r : ℝ) := (ψ₁ r - φ b r * damp₁ b r) / damp b r
def φ₂ (b r : ℝ) :=
  (H r * G r - 2 * φ₁ b r * damp₁ b r - φ b r * damp₂ b r) / damp b r

theorem poly_weight : Weight poly3 := Weight.rad.pow 3
theorem poly_one (r : ℝ) : 1 ≤ poly3 r := one_le_pow₀ (radius_one r)
theorem poly_pos (r : ℝ) : 0 < poly3 r := zero_lt_one.trans_le (poly_one r)

variable {b : ℝ}

theorem damp_one (hb : 0 ≤ b) (r : ℝ) : 1 ≤ damp b r :=
  le_add_of_nonneg_right (mul_nonneg hb (poly_pos r).le)

theorem damp_pos (hb : 0 ≤ b) (r : ℝ) : 0 < damp b r :=
  zero_lt_one.trans_le (damp_one hb r)

theorem damp_deriv (b r : ℝ) : HasDerivAt (damp b) (damp₁ b r) r := by
  have hd := (((((hasDerivAt_id' r).pow 2).const_add 1).pow 3).const_mul b).const_add 1
  convert hd using 1
  · rfl
  unfold damp₁ radius
  norm_num
  ring

theorem damp_deriv₂ (b r : ℝ) : HasDerivAt (damp₁ b) (damp₂ b r) r := by
  have hd := ((((hasDerivAt_id' r).pow 2).const_add 1).pow 2).const_mul (6*b)
  convert hd.mul (hasDerivAt_id' r) using 1
  · rfl
  unfold damp₂ radius
  norm_num
  ring

theorem φ_deriv (hb : 0 ≤ b) (r : ℝ) : HasDerivAt (φ b) (φ₁ b r) r := by
  have hd := damp_pos hb r
  convert (ψ_deriv r).fun_div (damp_deriv b r) hd.ne' using 1
  · rfl
  unfold φ₁ φ
  field_simp

theorem φ_deriv₂ (hb : 0 ≤ b) (r : ℝ) : HasDerivAt (φ₁ b) (φ₂ b r) r := by
  have hd := damp_pos hb r
  have hi := (ψ_deriv₂ r).sub ((φ_deriv hb r).mul (damp_deriv₂ b r))
  convert hi.fun_div (damp_deriv b r) hd.ne' using 1
  · rfl
  simp only [φ₂, φ₁, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem damped_primitive (hb : 0 ≤ b) : StreamPrimitive (φ b) (φ₁ b) (φ₂ b) := by
  have hd : Continuous (damp b) := continuous_iff_continuousAt.mpr fun r =>
    (damp_deriv b r).continuousAt
  have he : Continuous (damp₁ b) := continuous_iff_continuousAt.mpr fun r =>
    (damp_deriv₂ b r).continuousAt
  have hu : Continuous (φ b) := continuous_iff_continuousAt.mpr fun r =>
    (φ_deriv hb r).continuousAt
  have hv : Continuous (φ₁ b) := continuous_iff_continuousAt.mpr fun r =>
    (φ_deriv₂ hb r).continuousAt
  refine ⟨φ_deriv hb, φ_deriv₂ hb, Continuous.div ?_ hd (fun r => (damp_pos hb r).ne')⟩
  unfold H G damp₂ radius
  fun_prop

theorem hermite_bound (r : ℝ) : |H r| ≤ poly3 r := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (radius_abs r) 3
  have h₂ := (radius_abs r).trans (le_self_pow₀ (radius_one r) (by decide : (3:ℕ) ≠ 0))
  unfold H poly3
  apply (abs_sub _ _).trans
  rw [abs_div, abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<3),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg r]

theorem primitive_bound (r : ℝ) :
    |ψ r| ≤ poly3 r * G r ∧ |ψ₁ r| ≤ poly3 r * G r ∧ |H r * G r| ≤ poly3 r * G r := by
  have hu : radius r ≤ poly3 r := le_self_pow₀ (radius_one r) (by decide : (3:ℕ) ≠ 0)
  have hp := poly_pos r
  have hg := G_pos r
  simp only [ψ,ψ₁,abs_div,abs_mul,abs_of_pos hg, abs_of_pos (by norm_num : (0:ℝ)<12)]
  refine ⟨?_,?_,mul_le_mul_of_nonneg_right (hermite_bound r) hg.le⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<12), mul_right_comm (poly3 r)]
    exact mul_le_mul_of_nonneg_right (by linarith [radius_abs r]) hg.le
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<12), mul_right_comm (poly3 r)]
  apply mul_le_mul_of_nonneg_right _ hg.le
  unfold radius at hu
  rw [abs_le]
  constructor <;> linarith [sq_nonneg r]

theorem damp_bounds (hb : 0 ≤ b) (r : ℝ) :
    |damp₁ b r| ≤ 6*(b * poly3 r) ∧ |damp₂ b r| ≤ 30*(b * poly3 r) := by
  have ht := radius_pos r
  have h₁ := mul_le_mul_of_nonneg_left (radius_abs r)
    (show 0 ≤ 6*b*radius r^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show r^2 ≤ radius r by unfold radius; linarith)
    (show 0 ≤ 24*b*radius r by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (radius_one r)
    (show 0 ≤ 30*b*radius r^2 by positivity)
  unfold damp₁ damp₂ poly3
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 6*b*radius r^2 by positivity),
    abs_of_nonneg (show 0 ≤ 24*b*radius r*r^2 + 6*b*radius r^2 by positivity)]
  constructor <;> linarith only [h₁,h₂,h₃]

theorem damped_bounds (hb : 0 ≤ b) (r : ℝ) :
    |φ b r| * damp b r ≤ poly3 r * G r ∧
    |φ₁ b r| * damp b r ≤ 7*(poly3 r * G r) ∧
    |φ₂ b r| * damp b r ≤ 115*(poly3 r * G r) ∧
    |φ₂ b r - H r * G r| ≤ 229*b*poly3 r^2 * G r := by
  have hd := damp_pos hb r
  have ho := damp_one hb r
  have hg := G_pos r
  have ht := poly_pos r
  obtain ⟨h₀,h₁,h₂⟩ := primitive_bound r
  obtain ⟨hs,hu⟩ := damp_bounds hb r
  have ht' : b * poly3 r ≤ damp b r := le_add_of_nonneg_left zero_le_one
  have e₀ : |φ b r| * damp b r ≤ poly3 r * G r := by
    rw [φ, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
    exact h₀
  have e₁ : |φ₁ b r| * damp b r ≤ 7*(poly3 r * G r) := by
    rw [φ₁, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left (hs.trans
      (mul_le_mul_of_nonneg_left ht' (by norm_num))) (abs_nonneg (φ b r))
    linarith only [h₁, e₀, h]
  have e₂ : |φ₂ b r| * damp b r ≤ 115*(poly3 r * G r) := by
    rw [φ₂, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul_of_nonneg_left (hs.trans
      (mul_le_mul_of_nonneg_left ht' (by norm_num))) (abs_nonneg (φ₁ b r))
    have k := mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left ht' (by norm_num))) (abs_nonneg (φ b r))
    rw [abs_mul] at h₂
    linarith only [h₂, e₀, e₁, h, k]
  refine ⟨e₀,e₁,e₂,?_⟩
  have he : φ₂ b r - H r*G r =
      -(2 * φ₁ b r * damp₁ b r) - φ b r * damp₂ b r - φ₂ b r * (b * poly3 r) := by
    have hf : φ₂ b r * damp b r = H r * G r - 2 * φ₁ b r * damp₁ b r - φ b r * damp₂ b r :=
      div_mul_cancel₀ _ hd.ne'
    unfold damp at hf
    linarith
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  simp only [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg hb, abs_of_pos ht]
  have bound (x y : ℝ) (e : |x| * damp b r ≤ y) : |x| ≤ y :=
    (le_mul_of_one_le_right (abs_nonneg _) ho).trans e
  have t₀ := mul_le_mul (bound _ _ e₀) hu (abs_nonneg _) (by positivity)
  have t₁ := mul_le_mul (bound _ _ e₁) hs (abs_nonneg _) (by positivity)
  have t₂ := mul_le_mul_of_nonneg_right (bound _ _ e₂) (show 0 ≤ b * poly3 r by positivity)
  linarith only [t₀,t₁,t₂]

end SinkhornBoundary
