module

public import Formalization.SinkhornBoundary.Jets

/-! ## Scalar error bounds for the two sides of the variational principle -/

@[expose] public section
noncomputable section

open Real

namespace SinkhornBoundary

theorem exp_cubic (w : ℝ) :
    |1-exp (-w) - (w-w^2/2)| ≤ |w|^3 * (4 + exp (-w)) := by
  by_cases hw : w ≤ 0
  · have h := exp_quadratic (-w)
    rw [abs_neg, neg_sq, abs_of_nonpos hw] at h
    rw [abs_of_nonpos hw, abs_le]
    rw [abs_le] at h
    constructor <;> linarith [pow_nonneg (neg_nonneg.mpr hw) 3]
  have hp := le_of_not_ge hw
  rw [abs_of_nonneg hp, abs_le]
  rcases le_total w 1 with h | h
  · have he := exp_bound (x := -w) (by rwa [abs_neg, abs_of_nonneg hp]) (n := 3) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hp] at he
    rw [abs_le] at he
    constructor <;> linarith [pow_nonneg hp 3, mul_nonneg (pow_nonneg hp 3) (exp_pos (-w)).le]
  · have h₁ := le_self_pow₀ h (by decide : (3:ℕ) ≠ 0)
    have h₂ := pow_le_pow_right₀ h (by decide : (2:ℕ) ≤ 3)
    have h₃ := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
    constructor <;> linarith [sq_nonneg w,exp_pos (-w), mul_nonneg (pow_nonneg hp 3) (exp_pos (-w)).le]

theorem entropy_cubic {s : ℝ} (hs : |s| ≤ 1/2) :
    |(1+s)*log (1+s) - (s+s^2/2)| ≤ 4*|s|^3 := by
  have hp := abs_le.mp hs
  have ht := abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at ht
  have he := ht.trans (show |s|^3/(1-|s|) ≤ 2*|s|^3 by
    rw [div_le_iff₀ (by linarith : 0 < 1-|s|)]
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ |s|^3 by positivity)])
  have h := mul_le_mul (show |1+s| ≤ 3/2 by rw [abs_le]; constructor <;> linarith)
    he (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at h
  have hc := abs_le.mp (le_of_eq (abs_pow s 3))
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ |s|^3 by positivity]

structure JetEstimate (h R u v m y : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1
  nn : 0 ≤ R
  errU : |u-m| ≤ h^3*R
  errV : |v-y| ≤ h^2*R
  sizeU : |u| ≤ h^2*R
  sizeV : |v| ≤ h*R
  sizeY : |y| ≤ h*R
  sizeW : |u+v| ≤ h*R

def cubicBound (R : ℝ) := R + 3*R^2 + 4*R^3

namespace JetEstimate

variable {h R u v m y s t : ℝ} (e : JetEstimate h R u v m y)
include e

theorem lower :
    |1-exp (-(u+v))-v - (m-y^2/2)| ≤ h^3 * (cubicBound R + R^3 * exp (-(u+v))) := by
  have hh := e.pos
  have hr := e.nn
  have h₁ : |u+v-y| ≤ 2*h^2*R := by
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add e.sizeU e.errV).trans_eq (by ring))
  have h₂ : |u+v+y| ≤ 2*h*R :=
    (abs_add_le _ _).trans ((add_le_add e.sizeW e.sizeY).trans_eq (by ring))
  have hs := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
  rw [← abs_mul, ← sq_sub_sq, abs_le] at hs
  have he := (exp_cubic (u+v)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) e.sizeW _) (by positivity))
  rw [abs_le] at he ⊢
  unfold cubicBound
  constructor <;> linarith only [he,hs,abs_le.mp e.errU,show 0 ≤ h^3*R^2 by positivity]

theorem square (ht : h ≤ t) (hs : |s| ≤ h*R) (hm : |s+y| ≤ h*t*R) :
    (s+v)^2 ≤ h^2*t*(4*R^2) := by
  have hh := e.pos
  have hr := e.nn
  have h₁ := (abs_add_le s v).trans (add_le_add hs e.sizeV)
  have h₂ : |s+v| ≤ 2*h*t*R := by
    rw [show s+v = s+y+(v-y) by ring]
    apply ((abs_add_le _ _).trans (add_le_add hm e.errV)).trans
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ h*R by positivity)]
  rw [← sq_abs, sq]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem upper (ht : h ≤ t) (hs : |s| ≤ h*R) (hm : |s+y| ≤ h*t*R) (hsmall : |s| ≤ 1/2) :
    |(1+s)*(log (1+s)+(u+v))-(s+v) - (m-y^2/2)| ≤ h^2*t*cubicBound R := by
  have hh := e.pos
  have hr := e.nn
  have h₁ := (entropy_cubic hsmall).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hs _) (by norm_num))
  have h₂ := mul_le_mul hs e.sizeU (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul hs e.errV (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul ((abs_add_le s y).trans (add_le_add hs e.sizeY)) hm
    (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_le] at h₂ h₃
  rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)] at h₄
  rw [abs_le] at h₁ ⊢
  have h₅ := mul_le_mul_of_nonneg_right ht (show 0 ≤ h^2*(R+2*R^2+4*R^3) by positivity)
  unfold cubicBound
  constructor <;> linarith only [abs_le.mp e.errU,h₁,h₂,h₃,h₄,h₅,sq_nonneg (s+y),
    show 0 ≤ h^2*t*R^2 from mul_nonneg (mul_nonneg (sq_nonneg _) (hh.le.trans ht)) (sq_nonneg _)]

end JetEstimate
end SinkhornBoundary
