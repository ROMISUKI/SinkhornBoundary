module

public import Formalization.SinkhornBoundary.ChordEnergy
public import Formalization.SinkhornBoundary.FrozenRow

/-! ## Endpoint averaging and the scalar exponential remainder -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

theorem exp_support (a b : ℝ) : exp (-b)*(b-a) ≤ exp (-a)-exp (-b) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos (-b)).le
  rw [← exp_add,show -b+(b-a) = -a by ring] at h
  linarith only [h]

theorem exp_compare {a b g δ : ℝ} (ha : exp (-a) ≤ g) (hb : exp (-b) ≤ g)
    (hd : |b-a| ≤ δ) :
    |exp (-a)-exp (-b)| ≤ δ*g ∧
    |exp (-a)-exp (-b)-exp (-b)*(b-a)| ≤ δ^2*g := by
  have h₀ := exp_support a b
  have h₁ := exp_support b a
  have hn := (abs_nonneg _).trans hd
  have h₂ : |exp (-a)-exp (-b)| ≤ δ*g := by
    have hx := mul_le_mul_of_nonneg_left (abs_le.mp hd).1 (exp_pos (-b)).le
    have hy := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 (exp_pos (-a)).le
    rw [abs_le]
    constructor <;> linarith only [hx,hy,h₀,h₁,mul_le_mul_of_nonneg_left ha hn,
      mul_le_mul_of_nonneg_left hb hn]
  refine ⟨h₂,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
  have he := mul_le_mul hd h₂ (abs_nonneg _) hn
  rw [← abs_mul] at he
  linarith only [h₁,(abs_le.mp he).2]

def leftWeight (x a : ℝ) := x^2 * exp (-a)

def mixedWeight (x y e : ℝ) := x*y * exp (-e)

theorem weight_difference {a b x y g δ N : ℝ}
    (hx : |x| ≤ N) (hy : |y| ≤ N) (ha : exp (-a) ≤ g) (hb : exp (-b) ≤ g)
    (hd : |b-a| ≤ δ) (hl : |x-y| ≤ δ) :
    |leftWeight x a - leftWeight y b| ≤ (N^2+2*N)*δ*g := by
  have hn := (abs_nonneg _).trans hx
  have H := (exp_compare ha hb hd).1
  have h₁ := mul_le_mul (show |x^2| ≤ N^2 by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2)
    H (abs_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul (mul_le_mul hl ((abs_add_le x y).trans (add_le_add hx hy))
    (abs_nonneg _) ((abs_nonneg _).trans hl)) hb (exp_pos _).le (by have := (abs_nonneg _).trans hl; positivity)
  rw [← abs_mul] at h₁
  rw [← abs_mul,← abs_of_pos (exp_pos (-b))] at h₂
  rw [← abs_mul] at h₂
  unfold leftWeight
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem mixed_difference {a e x y g δ N : ℝ}
    (hx : |x| ≤ N) (ha : exp (-a) ≤ g) (he : exp (-e) ≤ g)
    (hd : |a-e| ≤ δ) (hl : |y-x| ≤ δ) :
    |mixedWeight x y e - leftWeight x a| ≤ (N^2+N)*δ*g := by
  have hn := (abs_nonneg _).trans hx
  have hp := (abs_nonneg _).trans hl
  have h₁ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (exp_compare he ha hd).1 (abs_nonneg _) (sq_nonneg _)
  rw [sq_abs,← abs_of_nonneg (sq_nonneg x),← abs_mul] at h₁
  have h₂ := mul_le_mul (mul_le_mul hx hl (abs_nonneg _) hn) (show |exp (-e)| ≤ g by
    rw [abs_of_pos (exp_pos _)]; exact he) (abs_nonneg _) (by positivity)
  rw [← abs_mul,← abs_mul] at h₂
  unfold mixedWeight leftWeight
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem averaged_difference {a b e x y g δ N : ℝ}
    (hx : |x| ≤ N) (hy : |y| ≤ N) (ha : exp (-a) ≤ g) (hb : exp (-b) ≤ g) (he : exp (-e) ≤ g)
    (hd : |a-e| ≤ δ) (hd' : |b-e| ≤ δ) (hab : |b-a| ≤ δ) (hl : |x-y| ≤ δ) :
    |mixedWeight x y e - (leftWeight x a + leftWeight y b)/2 +
      leftWeight x a * (e-(a+b)/2)| ≤ (1 + 2*N^2 + 2*N)*δ^2*g := by
  have hn := (abs_nonneg _).trans hx
  have hp := (abs_nonneg _).trans hl
  have h₁ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx 2)
    (exp_compare he ha hd).2 (abs_nonneg _) (sq_nonneg _)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    (exp_compare he hb hd').2 (abs_nonneg _) (sq_nonneg _)
  have h₃ := mul_le_mul (weight_difference hx hy ha hb hab hl) hd' (abs_nonneg _) (by
    have := (exp_pos _).trans_le he; positivity)
  have h₄ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl 2) he (exp_pos _).le (sq_nonneg _)
  rw [sq_abs,← abs_of_nonneg (sq_nonneg x),← abs_mul] at h₁
  rw [sq_abs,← abs_of_nonneg (sq_nonneg y),← abs_mul] at h₂
  rw [← abs_mul] at h₃
  rw [sq_abs] at h₄
  unfold leftWeight at h₃
  unfold mixedWeight leftWeight
  have h₅ := mul_nonneg (sq_nonneg (x-y)) (exp_pos (-e)).le
  have h₆ := mul_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn))
    (sq_nonneg δ)) ((exp_pos _).le.trans he)
  have h₇ := mul_nonneg (mul_nonneg (sq_nonneg N) (sq_nonneg δ)) ((exp_pos _).le.trans he)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄,h₅,h₆,h₇]

end SinkhornBoundary
