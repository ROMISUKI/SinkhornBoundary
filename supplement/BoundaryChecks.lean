import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Partial formal checks for Boundary terms in the Sinkhorn divergence.
   The kernel hypotheses and the Gaussian moments are explicit assumptions. -/
open MeasureTheory
noncomputable section
namespace BoundaryChecks

/-- Integrated stability of a symmetric scaling. Here `d = trial - exact`,
    `kd = K d`, `a = density/(trial * exact)`, `r = K trial - density/trial`.
    Only the sign of the quadratic form on this difference is needed. -/
theorem residual_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (d kd a r : α → ℝ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ x, c ≤ a x) (he : ∀ x, r x = kd x + a x * d x)
    (hi : Integrable (fun x ↦ d x * kd x) μ)
    (hd : Integrable (fun x ↦ (c * d x)^2) μ)
    (hr : Integrable (fun x ↦ (r x)^2) μ)
    (hK : 0 ≤ ∫ x, d x * kd x ∂μ) :
    (∫ x, (c * d x)^2 ∂μ) ≤ ∫ x, (r x)^2 ∂μ := by
  have h : (∫ x, (c * d x)^2 + (2*c) * (d x * kd x) ∂μ) ≤ ∫ x, (r x)^2 ∂μ := by
    refine integral_mono (hd.add (hi.const_mul (2*c))) hr ?_
    intro x
    change (c * d x)^2 + 2*c*(d x*kd x) ≤ (r x)^2
    have hx := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr (ha x))) (sq_nonneg (d x))
    rw [he x]
    nlinarith [sq_nonneg (kd x + a x * d x - c * d x)]
  rw [integral_add hd (hi.const_mul (2*c)), integral_const_mul] at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hK)) h

/-- The quadratic log error used at a non-normalized trial. -/
theorem log_error (t : ℝ) (ht : 0 < t) :
    0 ≤ t - 1 - Real.log t ∧ t - 1 - Real.log t ≤ (t-1)^2 / t := by
  refine ⟨sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht), ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  have hid : (t-1)^2 / t = t - 2 + t⁻¹ := by field_simp; ring
  rw [hid]
  linarith

def H (x : ℝ) := x^3/3 - x/2

/-- Projection and gain for any law with the specified three even moments. -/
theorem projected_cost (μ : Measure ℝ)
    (i2 : Integrable (fun x : ℝ ↦ x^2) μ)
    (i4 : Integrable (fun x : ℝ ↦ x^4) μ)
    (i6 : Integrable (fun x : ℝ ↦ x^6) μ)
    (m2 : (∫ x : ℝ, x^2 ∂μ) = 1/2)
    (m4 : (∫ x : ℝ, x^4 ∂μ) = 3/4)
    (m6 : (∫ x : ℝ, x^6 ∂μ) = 15/8) :
    (∫ x : ℝ, x * H x ∂μ) = 0 ∧
    (∫ x : ℝ, x^4/12 - (H x)^2/2 ∂μ) = 1/48 := by
  constructor
  · have e : (fun x ↦ x * H x) = fun x : ℝ ↦ (1/3)*x^4 - (1/2)*x^2 := by
      funext x; unfold H; ring
    rw [e, integral_sub (i4.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, m4, m2]
    norm_num
  · have e : (fun x : ℝ ↦ x^4/12 - (H x)^2/2) =
        fun x : ℝ ↦ (1/4)*x^4 - (1/18)*x^6 - (1/8)*x^2 := by
      funext x; unfold H; ring
    have isub : Integrable (fun x : ℝ ↦ (1/4)*x^4 - (1/18)*x^6) μ :=
      (i4.const_mul (1/4 : ℝ)).sub (i6.const_mul (1/18 : ℝ))
    rw [e, integral_sub isub (i2.const_mul _),
      integral_sub (i4.const_mul _) (i6.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, m2, m4, m6]
    norm_num

/-- The stream profile has just the required second derivative. -/
theorem stream_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1-2*t^2) * Real.exp (-(t^2)) / 12)
      (H x * Real.exp (-(x^2))) x := by
  unfold H
  convert ((((hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id' x).pow 2).const_mul 2)).mul
    (((hasDerivAt_id' x).pow 2).neg.exp)).div_const 12) using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.sub_apply]
  ring

/-- Normal stretch `r` and length `b`. Cauchy gives `r² ≤ b`. -/
theorem surface_rigidity (r b : ℝ) (h : r^2 ≤ b) :
    0 ≤ 1+b-2*r ∧ (1+b-2*r = 0 ↔ r = 1 ∧ b = 1) := by
  constructor
  · nlinarith [sq_nonneg (r-1)]
  constructor
  · intro he
    have hr : r = 1 := by nlinarith [sq_nonneg (r-1)]
    exact ⟨hr, by linarith⟩
  · rintro ⟨rfl,rfl⟩; norm_num

theorem quantile_identity (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (a*v+u*b)^2/(4*u*v) + (u*v/3)*((b/v-a/u)/2)^2 =
      v/(3*u)*a^2 + u/(3*v)*b^2 + a*b/3 := by
  field_simp
  ring

open Filter Topology

private theorem geometric_first (x : ℕ → ℝ) (r M : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hx : Tendsto x atTop (𝓝 0))
    (hd : ∀ n, |x n - x (n+1)| ≤ M * r^n) :
    ∀ n, |x n| ≤ M / (1-r) * r^n := by
  let y := fun n : ℕ ↦ |x n| - M / (1-r) * r^n
  have hy : Monotone y := by
    refine monotone_nat_of_le_succ (fun n ↦ ?_)
    have h := (abs_sub_abs_le_abs_sub (x n) (x (n+1))).trans (hd n)
    have he : M / (1-r) * r^n - M / (1-r) * r^(n+1) = M * r^n := by
      rw [pow_succ]
      have hpos : 0 < 1 - r := sub_pos.mpr hr'
      field_simp
    dsimp [y]
    linarith
  have lim : Tendsto y atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, sub_zero] using
      hx.abs.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (M / (1-r)))
  intro n
  exact sub_nonpos.mp (show y n ≤ 0 from
    le_of_tendsto_of_tendsto tendsto_const_nhds lim
      ((eventually_ge_atTop n).mono (fun _ h ↦ hy h)))

/-- Stable inversion of the second difference along one geometric orbit
    in Theorem 7.1. Take `x n = D_*(h/a^n)` and `r = a^(-γ)`. -/
theorem dilation_bound (x : ℕ → ℝ) (r M : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hx : Tendsto x atTop (𝓝 0))
    (hd : ∀ n, |x n - 2*x (n+1) + x (n+2)| ≤ M * r^n) :
    ∀ n, |x n| ≤ M / (1-r)^2 * r^n := by
  let d := fun n : ℕ ↦ x n - x (n+1)
  have hlim : Tendsto d atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_zero] using hx.sub (hx.comp (tendsto_add_atTop_nat 1))
  have hbound : ∀ n, |d n - d (n+1)| ≤ M * r^n := by
    intro n
    rw [show d n - d (n+1) = x n - 2*x (n+1) + x (n+2) by dsimp [d]; ring]
    exact hd n
  have h := geometric_first x r (M / (1-r)) hr hr' hx
    (geometric_first d r M hr hr' hlim hbound)
  simpa only [pow_two, div_mul_eq_div_div] using h

/-- Third-order subtraction at a common trace t. x,y are first derivatives
    of u,v and a,b their second derivatives, all in quantile coordinates. -/
theorem matched_trace (t x y a b c d e : ℝ) :
    c * t * ((a*t + 2*x*y + t*b)/2 - ((t*a + x^2) + (t*b + y^2))/2) +
    d * t/4 * (((x+y)/2)^2 - (x^2 + y^2)/2) +
    e * t * ((y-x)/2)^2 =
    (-c/2 - d/16 + e/4) * t * (x-y)^2 := by
  ring

/-- The image term in the zero-margin flux, after removing exp(-s²-t²)/√π. -/
theorem image_flux (s t : ℝ) :
    ((1-2*s^2)*(-2*t) - (-2*s)*(1-2*t^2))/12 =
    (s-t)*(1+2*s*t)/6 := by
  ring

/-- Conditional on the analytic bounds and rational certificate, the
    matched-trace factor is strictly negative. -/
theorem fifth_sign (c j p r m z : ℝ)
    (hc : 1097/100000 < c) (hj : -(176/1000) < j) (hp : 2/100 < p)
    (hr : r < -(8/1000)) (hm : m ≤ (20/19)^2*z/2) (hz : z < 15/1000) :
    -c/2 - (j/2+p)/16 + (r+m)/4 < -(1/1000) := by
  linarith

/-- Cancellation of the second term and strict sign of the third
    coefficient for the algebraic root (r is the positive sqrt of 231). -/
theorem double_zero (r k : ℝ) (hr : r^2 = 231) (hr0 : 0 ≤ r) (hk : k < 0) :
    let a := (21-r)/12
    0 < a ∧ a < 1 ∧ a^2/3 * (-2/3 + 8*a/5 - 16*a^2/35) = 0 ∧
    k*((8*a)^2 + (-8*a)^2) = 128*a^2*k ∧ 128*a^2*k < 0 := by
  dsimp
  have h1 : 0 < (21-r)/12 := by nlinarith
  have h2 : (21-r)/12 < 1 := by nlinarith
  refine ⟨h1,h2,?_,by ring,?_⟩
  · have he : -2/3 + 8*((21-r)/12)/5 - 16*((21-r)/12)^2/35 = 0 := by
      nlinarith
    rw [he, mul_zero]
  · exact mul_neg_of_pos_of_neg (by positivity) hk

#check matched_trace
#print axioms matched_trace
#check image_flux
#print axioms image_flux
#check fifth_sign
#print axioms fifth_sign
#check double_zero
#print axioms double_zero
#check residual_bound
#print axioms residual_bound
#check log_error
#print axioms log_error
#check projected_cost
#print axioms projected_cost
#check stream_derivative
#print axioms stream_derivative
#check surface_rigidity
#print axioms surface_rigidity
#check quantile_identity
#print axioms quantile_identity
#check dilation_bound
#print axioms dilation_bound
end BoundaryChecks
