module

public import Formalization.SinkhornBoundary.LayerMoments

/-! ## Gaussian moments and the odd Hermite correction in §4 -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def H (r : ℝ) := r^3/3 - r/2
def ψ (r : ℝ) := r*G r/12
def ψ₁ (r : ℝ) := (1-2*r^2)*G r/12

theorem G_derivative (r : ℝ) : HasDerivAt G (-2*(r*G r)) r := by
  simpa [Gd, mul_assoc] using G_deriv r 0

theorem ψ_deriv (r : ℝ) : HasDerivAt ψ (ψ₁ r) r := by
  convert ((hasDerivAt_id' r).mul (G_derivative r)).div_const 12 using 1
  · rfl
  unfold ψ₁
  ring

theorem ψ_deriv₂ (r : ℝ) : HasDerivAt ψ₁ (H r * G r) r := by
  convert ((((hasDerivAt_id' r).pow 2).const_mul 2).const_sub 1 |>.mul
    (G_derivative r)).div_const 12 using 1
  · rfl
  unfold H
  norm_num
  ring

theorem G_recurrence (n : ℕ) :
    ((n:ℝ)+1) * (∫ r, r^n * G r ∂ν) = 2 * ∫ r, r^(n+2) * G r ∂ν := by
  have hd (r : ℝ) (_ : 0 < r) : HasDerivAt (fun x => x^(n+1)*G x)
      (((n:ℝ)+1)*(r^n * G r) - 2*(r^(n+2)*G r)) r := by
    convert ((hasDerivAt_id' r).pow (n+1)).mul (G_derivative r) using 1
    simp
    ring
  have hi := (G_moment n).1.const_mul ((n:ℝ)+1)
  have hj := (G_moment (n+2)).1.const_mul 2
  have he := integral_ray_deriv ((continuous_id.pow (n+1)).mul G_cont).continuousOn
    hd (hi.sub hj) (G_moment (n+1)).2
  simp only [Pi.mul_apply, Pi.pow_apply, id, zero_pow (Nat.succ_ne_zero n), zero_mul, neg_zero] at he
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul] at he
  exact sub_eq_zero.mp he

theorem G_even_integral (n : ℕ) :
    ∫ r, r^(2*n)*G r = 2 * ∫ r, r^(2*n)*G r ∂ν := by
  have h := integral_comp_abs (f := fun r => r^(2*n) * G r)
  have he (r : ℝ) : G |r| = G r := by simp [G]
  simpa only [he, pow_mul, sq_abs, ← integral_Ici_eq_integral_Ioi, ν, ray] using h

theorem full_fourth : ∫ r, r^4 * G r = 3/4 := by
  have h := G_recurrence 2
  rw [G_second] at h
  norm_num at h
  have he := G_even_integral 2
  norm_num at he
  linarith

theorem full_sixth : ∫ r, r^6 * G r = 15/8 := by
  have h := G_recurrence 4
  have he := G_even_integral 2
  have hf := G_even_integral 3
  norm_num at h he hf
  linarith [full_fourth]

theorem hermite_orthogonal : ∫ r, r * H r * G r = 0 := by
  have h (r : ℝ) : r * H r * G r = (r^4*G r)/3 - (r^2*G r)/2 := by unfold H; ring
  simp_rw [h]
  rw [integral_sub ((G_pow_int 4).div_const _) ((G_pow_int 2).div_const _),
    integral_div, integral_div, full_fourth, full_second]
  norm_num

theorem hermite_variance : ∫ r, H r ^ 2 * G r = 1/12 := by
  have h (r : ℝ) : H r ^ 2 * G r = (r^6*G r)/9 - (r^4*G r)/3 + (r^2*G r)/4 := by
    unfold H; ring
  simp_rw [h]
  have hi : Integrable (fun r => (r^6*G r)/9) := (G_pow_int 6).div_const 9
  have hj : Integrable (fun r => (r^4*G r)/3) := (G_pow_int 4).div_const 3
  have hk : Integrable (fun r => (r^6*G r)/9 - (r^4*G r)/3) := hi.sub hj
  rw [integral_add hk ((G_pow_int 2).div_const _), integral_sub hi hj,
    integral_div, integral_div, integral_div, full_sixth, full_fourth, full_second]
  norm_num

theorem skew_gaussian_coefficient :
    (∫ r, r^4 * G r)/12 - (∫ r, H r ^ 2 * G r)/2 = 1/48 := by
  rw [full_fourth, hermite_variance]; norm_num

end SinkhornBoundary
