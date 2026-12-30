module

public import Formalization.SinkhornBoundary.TubeArea
public import Formalization.SinkhornBoundary.RowTaylor

/-! ## Gaussian domination of a strip with quadratic width

An exponential in the normal discrepancy majorizes the moving strip.
It integrates exactly to a multiple of the width, uniformly over all unit normals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Module
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : E} {c d k h s a R : ℝ}

theorem exp_linear_gaussian (hc : 0 < c) (a R : ℝ) :
    exp (a*R) * exp (-c*R^2) ≤ exp (a^2/(2*c))*exp (-(c/2)*R^2) := by
  rw [← exp_add,← exp_add,exp_le_exp]
  field_simp
  nlinarith only [sq_nonneg (a-c*R)]

theorem polynomial_gaussian (hc : 0 < c) (hR : 0 ≤ R) (j : ℕ) :
    (1+R)^j * exp (-c*R^2) ≤ exp ((j:ℝ)^2/(2*c))*exp (-(c/2)*R^2) := by
  apply le_trans _ (exp_linear_gaussian hc (j:ℝ) R)
  rw [exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact add_one_le_exp _) _) (exp_pos _).le

theorem strip_integral_real (hk : 0 < k) (hh : 0 < h) (s : ℝ) :
    (∫ z, exp (-(k/h)*|s-z|)) = (2/k)*h := by
  rw [integral_sub_left_eq_self (fun z => exp (-(k/h)*|z|)) volume s,
    integral_comp_abs (f := fun z => exp (-(k/h)*z)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hk hh))]
  simp only [mul_zero,exp_zero]
  field_simp

def stripGaussian (c k h s : ℝ) (n u : E) :=
  exp (-(k/h)*|s-⟪n,u⟫|) * exp (-c*‖tangentPart n u‖^2)

def stripConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c k : ℝ) :=
  (2/k)*(π/c)^((surfaceDim E:ℝ)/2)

theorem stripConstant_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hc : 0 < c) (hk : 0 < k) : 0 < stripConstant E c k := by
  unfold stripConstant; positivity

theorem tangentPart_le (hn : ‖n‖ = 1) (u : E) : ‖tangentPart n u‖^2 ≤ ‖u‖^2 := by
  rw [tangentPart,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hn,
    mul_one,sq_abs,real_inner_comm u]
  linarith only [sq_nonneg ⟪n,u⟫,sq_nonneg ⟪u,n⟫]

theorem strip_gaussian_le (hc : 0 < c) (ha : 0 < a) (hh : 0 < h) (hd : 0 < d)
    (hn : ‖n‖ = 1) {u : E} (hs : s ≤ ‖u‖) (hw : |s-⟪n,u⟫| ≤ a*h*‖u‖^2) :
    exp (-c*‖u‖^2) ≤ exp (d^2/(2*c))*exp (-d*s) *
      stripGaussian (c/4) (c/(4*a)) h s n u := by
  have hw' : c/(4*a)/h*|s-⟪n,u⟫| ≤ c/4*‖u‖^2 :=
    (mul_le_mul_of_nonneg_left hw (show 0 ≤ c/(4*a)/h by positivity)).trans_eq (by field_simp)
  have he := exp_linear_gaussian hc d ‖u‖
  rw [← exp_add,← exp_add,exp_le_exp] at he
  rw [stripGaussian,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [he,hw',mul_le_mul_of_nonneg_left hs hd.le,
    mul_le_mul_of_nonneg_left (tangentPart_le hn u) hc.le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem stripGaussian_mass (hc : 0 < c) (hk : 0 < k) (hh : 0 < h) (s : ℝ) (hn : ‖n‖ = 1) :
    ∫ u, stripGaussian c k h s n u = stripConstant E c k*h := by
  let P := (ℝ ∙ n)ᗮ
  let f := fun z => exp (-(k/h)*|s-z|)
  let g := fun t : P => exp (-c*‖t‖^2)
  have he (z : ℝ × P) : stripGaussian c k h s n (z.1 • n + (z.2:E)) = f z.1*g z.2 := by
    have ht : ⟪n,z.1 • n+(z.2:E)⟫ = z.1 := by
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2.property]
      ring
    rw [stripGaussian,ht,tangentPart,ht,add_sub_cancel_left]
    rfl
  rw [normal_split hn]
  simp_rw [he]
  rw [integral_prod_mul,show (∫ z, f z) = 2/k*h from strip_integral_real hk hh s]
  have hg : (∫ t, g t) = (π/c)^((surfaceDim E:ℝ)/2) := by
    rw [← plane_dim hn]
    exact GaussianFourier.integral_rexp_neg_mul_sq_norm hc
  rw [hg,stripConstant]
  ring

theorem stripGaussian_int (hc : 0 < c) (hk : 0 < k) (hh : 0 < h) (s : ℝ) (hn : ‖n‖ = 1) :
    Integrable (stripGaussian c k h s n) := by
  by_contra h₀
  exact (mul_pos (stripConstant_pos E hc hk) hh).ne'
    ((stripGaussian_mass hc hk hh s hn).symm.trans (integral_undef h₀))

theorem gaussian_int (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hc : 0 < c) :
    Integrable (fun u : E => exp (-c*‖u‖^2)) := by
  have h : Integrable (fun u : E => radial c 1 0 u) := radial_int hc zero_lt_one _
  simpa only [radial,dist_zero_left,div_one,one_pow] using h

end SinkhornBoundary
