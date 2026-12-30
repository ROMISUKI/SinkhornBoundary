module

public import Formalization.NonAffineSinkhorn.Stream
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Mixed moments under genuine Euclidean Gaussian volume. Integration by
parts gives the Wick recurrence without assuming any moment identities. -/
@[expose] public noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace

namespace NonAffineSinkhorn.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mon (u v : E) (n m : ℕ) (x : E) : ℝ :=
  ⟪u,x⟫^n * ⟪v,x⟫^m * exp (-‖x‖^2)

theorem norm_power_bound (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    r^n * exp (-r^2) ≤ (n.factorial : ℝ) * exp 1 * exp (-(1/2)*r^2) := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp r hr n)
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [mul_comm (exp r), mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (r-1)]

theorem mon_deriv (u v x : E) (n m : ℕ) :
    HasLineDerivAt ℝ (mon u v n m)
      (n * ⟪u,u⟫ * mon u v (n-1) m x + m * ⟪v,u⟫ * mon u v n (m-1) x -
        2 * mon u v (n+1) m x) x u := by
  have dl (w : E) : HasDerivAt (fun t : ℝ => ⟪w,x+t • u⟫) ⟪w,u⟫ 0 := by
    simp_rw [inner_add_right, real_inner_smul_right]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪w,u⟫).const_add ⟪w,x⟫
  have dg : HasDerivAt (fun t : ℝ => exp (-‖x+t • u‖^2))
      (-2 * ⟪u,x⟫ * exp (-‖x‖^2)) 0 := by
    simp_rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    convert! ((((hasDerivAt_const (0:ℝ) (‖x‖^2)).add
      (((hasDerivAt_id' (0:ℝ)).mul_const ⟪x,u⟫).const_mul 2)).add
        (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖u‖^2))).neg.exp) using 1
    simp [real_inner_comm x u]
    ring
  unfold HasLineDerivAt mon
  convert! (((dl u).pow n).mul ((dl v).pow m)).mul dg using 1
  simp only [Pi.mul_apply, Pi.pow_apply, zero_smul, add_zero, pow_succ]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def moment (u v : E) (n m : ℕ) := ∫ x, mon u v n m x
def mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ℝ := π ^ ((Module.finrank ℝ E : ℝ) / 2)

theorem gauss_int {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => exp (-b * ‖x‖^2)) := by
  by_contra h
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  rw [integral_undef h] at he
  exact (by positivity : 0 < (π / b) ^ ((Module.finrank ℝ E : ℝ) / 2)).ne he

theorem mon_int (u v : E) (n m : ℕ) : Integrable (mon u v n m) := by
  have i := (gauss_int (E := E) (by norm_num : (0:ℝ) < 1/2)).const_mul
    ((‖u‖^n * ‖v‖^m) * ((↑(n+m).factorial : ℝ) * exp 1))
  refine i.mono' (by unfold mon; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, mon, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (exp_pos _)]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) n
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) m
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (exp_pos _).le).trans
  rw [mul_pow, mul_pow]
  convert! mul_le_mul_of_nonneg_left (norm_power_bound ‖x‖ (norm_nonneg _) (n+m))
    (show 0 ≤ ‖u‖^n * ‖v‖^m by positivity) using 1
  · rw [pow_add]
    ring
  · ring

theorem recurrence (u v : E) (n m : ℕ) :
    2 * moment u v (n+1) m =
    n * ⟪u,u⟫ * moment u v (n-1) m + m * ⟪v,u⟫ * moment u v n (m-1) := by
  have i := (mon_int u v (n-1) m).const_mul (n * ⟪u,u⟫)
  have j := (mon_int u v n (m-1)).const_mul (m * ⟪v,u⟫)
  have k := (mon_int u v (n+1) m).const_mul 2
  have eq := Stream.integral_directional_zero (mon_int u v n m)
    ((i.add j).sub k) (fun x => mon_deriv u v x n m)
  simp only [Pi.sub_apply, Pi.add_apply] at eq
  erw [integral_sub (i.add j) k, integral_add i j, integral_const_mul, integral_const_mul,
    integral_const_mul] at eq
  exact (sub_eq_zero.mp eq).symm

theorem swap (u v : E) (n m : ℕ) : moment u v n m = moment v u m n := by
  unfold moment mon
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm (⟪u,x⟫^n)]

theorem m00 (u v : E) : moment u v 0 0 = mass E := by
  simpa [moment, mon, mass] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) zero_lt_one

theorem m11 (u v : E) : moment u v 1 1 = ⟪u,v⟫/2 * mass E := by
  have h := recurrence u v 0 1
  norm_num [m00, real_inner_comm u v] at h
  linarith

theorem m20 (u v : E) : moment u v 2 0 = ⟪u,u⟫/2 * mass E := by
  have h := recurrence u v 1 0
  norm_num [m00] at h
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem m22 (u v : E) :
    moment u v 2 2 = (⟪u,u⟫ * ⟪v,v⟫ + 2*⟪u,v⟫^2)/4 * mass E := by
  have h := recurrence u v 1 2
  norm_num [m11, real_inner_comm u v] at h
  rw [swap u v 0 2, m20] at h
  rw [real_inner_self_eq_norm_sq u]
  linarith

theorem m31 (u v : E) : moment u v 3 1 = 3*⟪u,u⟫*⟪u,v⟫/4 * mass E := by
  have h := recurrence u v 2 1
  norm_num [m11, m20, real_inner_comm u v] at h
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem m13 (u v : E) : moment u v 1 3 = 3*⟪v,v⟫*⟪u,v⟫/4 * mass E := by
  rw [swap, m31, real_inner_comm u v]

theorem m33 (u v : E) :
    moment u v 3 3 =
      (9*⟪u,u⟫*⟪v,v⟫*⟪u,v⟫ + 6*⟪u,v⟫^3)/8 * mass E := by
  have h := recurrence u v 2 3
  norm_num [m13, m22, real_inner_comm u v] at h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith

end NonAffineSinkhorn.Gaussian
