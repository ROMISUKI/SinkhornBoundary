module

public import Formalization.SinkhornBoundary.Symmetrization
public import Formalization.SinkhornBoundary.DomainTrial
public import Formalization.SinkhornBoundary.JetBounds

/-! ## Gaussian control of the symmetrization error -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Metric Module
open scoped Topology

namespace SinkhornBoundary

structure CubicCost {X : Type*} [MetricSpace X] (D : X × X → ℝ) (c L B : ℝ) : Prop where
  cont : Continuous D
  cpos : 0 < c
  lpos : 0 < L
  bnn : 0 ≤ B
  lower : ∀ x y, c*dist x y^2 ≤ D (x,y)
  upper : ∀ x y, D (x,y) ≤ L*dist x y^2
  skew : ∀ x y, |D (x,y)-symmetrize D (x,y)| ≤ B*dist x y^3

variable {c L B h κ r v a b : ℝ}

theorem exp_midpoint_bound (ha : a ≤ r) (hb : b ≤ r) :
    (exp a+exp b)/2 ≤ exp ((a+b)/2) + ((a-b)/2)^2 * exp r := by
  let t := (a-b)/2
  let w := (a+b)/2
  have he : w + |t| ≤ r := by
    rw [← le_sub_iff_add_le',abs_le]
    unfold w t
    constructor <;> linarith
  have h₁ := (abs_le.mp (exp_linear t)).2
  have h₂ := (abs_le.mp (exp_linear (-t))).2
  rw [abs_neg,sq_abs] at h₂
  rw [sq_abs] at h₁
  have h₃ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sq_nonneg t)
  rw [exp_add] at h₃
  have he₁ : exp a = exp w*exp t := by rw [← exp_add]; unfold w t; ring_nf
  have he₂ : exp b = exp w*exp (-t) := by rw [← exp_add]; unfold w t; ring_nf
  rw [he₁,he₂]
  change _ ≤ exp w + t^2 * exp r
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (exp_pos w).le,
    mul_le_mul_of_nonneg_left h₂ (exp_pos w).le]

theorem absorb_sixth (hc : 0 < c) (v : ℝ) :
    v^6 * exp (-c*v^2) ≤ (6/c)^3 * exp (-(c/2)*v^2) := by
  have ht : v^2 ≤ 6/c * exp (c*v^2/6) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [Real.add_one_le_exp (c*v^2/6)]
  apply (mul_le_mul_of_nonneg_right
    (show v^6 ≤ (6/c * exp (c*v^2/6))^3 by
      rw [show v^6 = (v^2)^3 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) ht _)
    (exp_pos _).le).trans_eq
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add]
  rw [show (↑(3:ℕ):ℝ)*(c*v^2/6)+ -c*v^2 = -(c/2)*v^2 by norm_num; ring]

namespace CubicCost

variable {X : Type*} [MetricSpace X] {D : X × X → ℝ} (d : CubicCost D c L B)
include d

theorem nonneg (z : X × X) : 0 ≤ D z :=
  (mul_nonneg d.cpos.le (sq_nonneg _)).trans (d.lower z.1 z.2)

theorem sym_bounds (x y : X) :
    c*dist x y^2 ≤ symmetrize D (x,y) ∧ symmetrize D (x,y) ≤ L*dist x y^2 := by
  have h₁ := d.lower y x
  have h₂ := d.upper y x
  rw [dist_comm] at h₁ h₂
  simp only [symmetrize,Prod.swap_prod_mk]
  constructor <;> linarith only [h₁,h₂,d.lower x y,d.upper x y]

theorem kernel_error (hh : 0 < h) (κ : ℝ) (x y : X) :
    (gibbs D (h^2) κ x y + gibbs D (h^2) κ y x)/2 ≤
      gibbs (symmetrize D) (h^2) κ x y +
      B^2*h^2*(6/c)^3 * (exp (-(c/2)*(dist x y/h)^2) * exp (-κ)) := by
  let t := dist x y/h
  let u := -(D (x,y))/h^2-κ
  let v := -(D (y,x))/h^2-κ
  have h₁ : u ≤ -c*t^2 + -κ := by
    unfold u t
    rw [div_pow,← mul_div_assoc,sub_eq_add_neg]
    apply add_le_add (div_le_div_of_nonneg_right _ (sq_nonneg h)) le_rfl
    linarith only [d.lower x y]
  have h₂ : v ≤ -c*t^2 + -κ := by
    unfold v t
    rw [div_pow,← mul_div_assoc,sub_eq_add_neg]
    apply add_le_add (div_le_div_of_nonneg_right _ (sq_nonneg h)) le_rfl
    have he := d.lower y x
    rw [dist_comm] at he
    linarith
  have he : (u+v)/2 = -(symmetrize D (x,y))/h^2-κ := by
    simp only [u,v,symmetrize,Prod.swap_prod_mk]
    ring
  have hw : |(u-v)/2| ≤ B*h*t^3 := by
    rw [show (u-v)/2 = -(D (x,y)-symmetrize D (x,y))/h^2 by
      simp only [u,v,symmetrize,Prod.swap_prod_mk]; ring,
      abs_div,abs_neg,abs_of_nonneg (sq_nonneg h)]
    apply (div_le_div_of_nonneg_right (d.skew x y) (sq_nonneg h)).trans_eq
    unfold t
    field_simp
  apply (exp_midpoint_bound h₁ h₂).trans
  rw [he,exp_add]
  apply add_le_add le_rfl
  have hs : ((u-v)/2)^2 ≤ (B*h*t^3)^2 := sq_le_sq.mpr (hw.trans (le_abs_self _))
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ exp (-c*t^2)*exp (-κ))).trans
  have hf := mul_le_mul_of_nonneg_left (absorb_sixth d.cpos t)
    (show 0 ≤ B^2*h^2*exp (-κ) by positivity)
  change _ ≤ B^2*h^2*(6/c)^3*(exp (-(c/2)*t^2)*exp (-κ))
  linarith only [hf]

end CubicCost
end SinkhornBoundary
