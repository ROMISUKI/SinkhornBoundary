module

public import Formalization.SinkhornBoundary.Endpoint

/-! ## Moments of the mass lost by the truncated Gaussian -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

def missing (x : ℝ) := 1 - ∫ y, G (x-y) ∂ν

theorem missing_deriv (x : ℝ) : HasDerivAt missing (-G x) x := by
  have h := row_deriv (a := fun _ => 1) continuousOn_const
    (B := 1) (fun _ _ => by norm_num) x
  simp only [mul_one, row, Gd_mass] at h
  exact h.const_sub 1

theorem missing_cont : Continuous missing :=
  continuous_iff_continuousAt.mpr fun x => (missing_deriv x).continuousAt

theorem missing_decay (x : ℝ) : |missing x| ≤ exp (1/4) * exp (-1*x) := by
  have h := row_weight_bound (φ := fun _ => 1) (x := x) zero_le_one le_rfl
    (G_int_mul continuousOn_const (B := 1) (fun _ _ => by norm_num) x)
    (fun y _ => by simp; positivity)
  unfold missing
  rw [abs_sub_comm]
  simpa only [ν, ray, mul_one, one_mul, one_pow] using h

theorem moment_of_decay {f : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f ray) (h : ∀ x, 0 ≤ x → |f x| ≤ A * exp (-c*x)) (n : ℕ) :
    Integrable (fun x => x^n * f x) ν ∧ Tendsto (fun x => x^n * f x) atTop (𝓝 0) := by
  have h₁ (x : ℝ) (hx : 0 ≤ x) : ‖x^n*f x‖ ≤ A*(x^n * exp (-c*x)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx _), mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg hx _)
  constructor
  · have hs : (-1:ℝ) < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : IntegrableOn (fun x : ℝ => x^n * exp (-c*x)) ray := by
      rw [ray, integrableOn_Ici_iff_integrableOn_Ioi]
      simpa only [Real.rpow_one, Real.rpow_natCast] using
        integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hc
    exact (hi.const_mul A).mono' (((continuousOn_id.pow n).mul hf).aestronglyMeasurable
      measurableSet_Ici) (ae_ray.mono h₁)
  · have ht : Tendsto (fun x => A*(x^n*exp (-c*x))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc).const_mul A
    exact squeeze_zero_norm' ((eventually_ge_atTop _).mono h₁) ht

theorem missing_moment (n : ℕ) :
    Integrable (fun x => x^n * missing x) ν ∧
      Tendsto (fun x => x^n * missing x) atTop (𝓝 0) :=
  moment_of_decay zero_lt_one missing_cont.continuousOn (fun x _ => missing_decay x) n

theorem G_moment (n : ℕ) :
    Integrable (fun x => x^n * G x) ν ∧ Tendsto (fun x => x^n * G x) atTop (𝓝 0) :=
  moment_of_decay zero_lt_one G_cont.continuousOn
    (fun x _ => by rw [abs_of_pos (G_pos _)]; exact G_decay x 1) n

theorem G_first : ∫ x, x * G x ∂ν = 1/(2*√π) := by
  have h₁ : Integrable (fun x => x * G x) ν := by simpa using (G_moment 1).1
  have hd (x : ℝ) (_ : 0 < x) : HasDerivAt G ((-2) * (x*G x)) x := by
    simpa [Gd, mul_assoc] using G_deriv x 0
  have he := integral_ray_deriv G_cont.continuousOn hd (h₁.const_mul _) G_tendsto
  rw [integral_const_mul, show G 0 = 1 / √π by simp [G]] at he
  rw [show 1/(2*√π) = (1/√π)/2 by ring]
  linarith

theorem G_second : ∫ x, x^2 * G x ∂ν = 1/4 := by
  have hd (x : ℝ) (_ : 0 < x) : HasDerivAt (fun x => x*G x) (G x - 2*(x^2*G x)) x := by
    have h : HasDerivAt G (-2*(x*G x)) x := by
      simpa [Gd, mul_assoc] using G_deriv x 0
    convert (hasDerivAt_id' x).mul h using 1
    ring
  have hi : Integrable (fun x => G x - 2*(x^2*G x)) ν :=
    G_int.integrableOn.sub ((G_moment 2).1.const_mul 2)
  have ht : Tendsto (fun x => x * G x) atTop (𝓝 0) := by simpa using (G_moment 1).2
  have he := integral_ray_deriv (continuous_id.mul G_cont).continuousOn hd hi ht
  simp only [Pi.mul_apply, id, zero_mul, neg_zero] at he
  rw [integral_sub G_int.integrableOn ((G_moment 2).1.const_mul _), half_mass,
    integral_const_mul] at he
  linarith

theorem missing_recurrence (n : ℕ) :
    ((n:ℝ)+1) * (∫ x, x^n * missing x ∂ν) = ∫ x, x^(n+1)*G x ∂ν := by
  have hd (x : ℝ) (_ : 0 < x) : HasDerivAt (fun x => x^(n+1)*missing x)
      (((n:ℝ)+1)*(x^n*missing x) - x^(n+1)*G x) x := by
    convert ((hasDerivAt_id' x).pow (n+1)).mul (missing_deriv x) using 1
    simp
    ring
  have h₁ := (missing_moment n).1.const_mul ((n:ℝ)+1)
  have h₂ := (G_moment (n+1)).1
  have he := integral_ray_deriv ((continuous_id.pow (n+1)).mul missing_cont).continuousOn
    hd (h₁.sub h₂) (missing_moment (n+1)).2
  simp only [Pi.mul_apply, Pi.pow_apply, id, zero_pow (Nat.succ_ne_zero _), zero_mul, neg_zero] at he
  rw [integral_sub h₁ h₂, integral_const_mul] at he
  exact sub_eq_zero.mp he

theorem missing_mass : ∫ x, missing x ∂ν = 1/(2*√π) := by
  simpa [G_first] using missing_recurrence 0

theorem missing_first : ∫ x, x * missing x ∂ν = 1/8 := by
  have h := missing_recurrence 1
  norm_num [G_second] at h
  linarith

end SinkhornBoundary
