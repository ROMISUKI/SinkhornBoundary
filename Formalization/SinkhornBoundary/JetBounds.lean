module

public import Formalization.SinkhornBoundary.IntervalData

/-! ## Uniform Taylor estimates for the triangle integrands -/

@[expose] public section
noncomputable section

open Real Set
open scoped Interval

namespace SinkhornBoundary

theorem exp_remainder (v : ℝ) (n : ℕ) :
    |exp v - ∑ i ∈ Finset.range n, v^i/(i.factorial:ℝ)| ≤ |v|^n * exp |v| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    Complex.norm_exp_sub_sum_le_norm_mul_exp (v:ℂ) n

theorem exp_linear (v : ℝ) :
    |exp v - (1+v)| ≤ |v|^2 * exp |v| := by
  simpa [Finset.sum_range_succ] using exp_remainder v 2

theorem exp_quadratic (v : ℝ) :
    |exp v - (1+v+v^2/2)| ≤ |v|^3 * exp |v| := by
  simpa [Finset.sum_range_succ, Nat.factorial] using exp_remainder v 3

theorem jet_symmetric_point {v u A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hv : |v| ≤ A*r) (hu : |u| ≤ A*r) (hb : |v| ≤ 2*A) (ht : |v-u| ≤ 2*A*r^2) :
    |exp v + exp (-v) - (2+u^2)| ≤ (2*A^3*exp (2*A)+4*A^2)*r^3 := by
  have h₁ := exp_quadratic v
  have h₂ := exp_quadratic (-v)
  rw [abs_neg, neg_sq] at h₂
  have h₃ : |v^2-u^2| ≤ 4*A^2*r^3 := by
    rw [sq_sub_sq, abs_mul]
    have ht' := (abs_add_le v u).trans (add_le_add hv hu)
    exact (mul_le_mul ht' ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 3) (exp_le_exp.mpr hb)
    (exp_pos _).le (by positivity)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

theorem jet_skew_point {v u A r : ℝ}
    (hv : |v| ≤ A*r) (hb : |v| ≤ 2*A) (ht : |v-u| ≤ 2*A*r^2) :
    |exp v - exp (-v) - 2*u| ≤ (2*A^2*exp (2*A)+4*A)*r^2 := by
  have h₁ := exp_linear v
  have h₂ := exp_linear (-v)
  rw [abs_neg] at h₂
  have he := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) (exp_le_exp.mpr hb)
    (exp_pos _).le (by positivity)
  rw [abs_le] at h₁ h₂ ht ⊢
  constructor <;> linarith

variable {L A z w a b : ℝ} {p : ℝ → ℝ}

theorem SmoothBounds.chord (q : SmoothBounds L p A) (hz : z ∈ seg L) (hw : w ∈ seg L)
    (ha : a ∈ uIcc w z) (hb : b ∈ uIcc w z) :
    |p a-p b| ≤ A*|z-w| ∧ |slope L p z * (a-b)| ≤ A*|z-w| ∧
    |p a-p b| ≤ 2*A ∧ |p a-p b - slope L p z * (a-b)| ≤ 2*A*|z-w|^2 := by
  have hi := uIcc_subset_Icc hw hz
  have hdist {x y : ℝ} (hx : x ∈ uIcc w z) (hy : y ∈ uIcc w z) : |x-y| ≤ |z-w| := by
    rw [← Real.dist_eq, ← Real.dist_eq, dist_comm z w]
    exact Real.dist_le_of_mem_uIcc hx hy
  have h₁ := (q.lip _ (hi hb) _ (hi ha)).trans (mul_le_mul_of_nonneg_left (hdist ha hb) q.pos.le)
  have h₂ := mul_le_mul (q.slope_size z hz) (hdist ha hb) (abs_nonneg _) q.pos.le
  have h₃ : |p a-p b| ≤ 2*A := by
    exact (abs_sub _ _).trans ((add_le_add (q.size a (hi ha)) (q.size b (hi hb))).trans_eq
      (by ring))
  rw [← abs_mul] at h₂
  refine ⟨h₁,h₂,h₃,?_⟩
  have ht (x : ℝ) (hx : x ∈ uIcc w z) :
      |p x-p z-slope L p z*(x-z)| ≤ A*|z-w|^2 := by
    apply (q.taylor _ hz _ (hi hx)).trans
    rw [← sq_abs (x-z)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (hdist hx right_mem_uIcc) _) q.pos.le
  have h₄ := abs_le.mp (ht _ ha)
  have h₅ := abs_le.mp (ht _ hb)
  rw [abs_le]
  constructor <;> linarith

end SinkhornBoundary
