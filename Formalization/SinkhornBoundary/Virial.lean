module

public import Formalization.SinkhornBoundary.Decay
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! ## Differentiation of the profile and its virial identity -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

abbrev ray := Ici (0 : ℝ)
abbrev ν := (volume : Measure ℝ).restrict ray

def Gd (x y : ℝ) := 2*(y-x)*G (x-y)
def flux (m : ℝ → ℝ) (x : ℝ) := m x * row ν Gd m x

theorem Gd_cont : Continuous (fun z : ℝ × ℝ => Gd z.1 z.2) :=
  (by unfold Gd G; fun_prop)

theorem Gd_swap (x y : ℝ) : Gd x y = -Gd y x := by
  unfold Gd G
  rw [sub_sq_comm x y]
  ring

theorem G_deriv (x y : ℝ) : HasDerivAt (fun z => G (z-y)) (Gd x y) x := by
  have h := (((((hasDerivAt_id' x).sub_const y).pow 2).neg).exp).div_const (√π)
  unfold Gd G
  convert h using 1
  norm_num
  ring

theorem Gd_bound (x y : ℝ) : |Gd x y| ≤ 4 * gaussian 2 x y := by
  rw [Gd, abs_mul, abs_mul, abs_of_pos (G_pos _), abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm y x]
  have he : |x-y| ≤ exp ((x-y)^2 - ((x-y)/2)^2) :=
    le_trans (by nlinarith [sq_abs (x-y), sq_nonneg (|x-y|-1)]) (add_one_le_exp _)
  unfold gaussian G
  have h₁ := mul_le_mul_of_nonneg_right he (Real.exp_pos (-((x-y)^2))).le
  rw [← exp_add, show (x-y)^2 - ((x-y)/2)^2 + -((x-y)^2) = -(((x-y)/2)^2) by ring] at h₁
  calc
    _ = 2 * (|x-y| * exp (-((x-y)^2))) / √π := by ring
    _ ≤ 2 * exp (-(((x-y)/2)^2)) / √π := by gcongr
    _ = _ := by ring

theorem Gd_int (x : ℝ) : Integrable (Gd x) :=
  ((int_gaussian (by norm_num : (0:ℝ)<2) x).const_mul 4).mono'
    (Gd_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun y => by simpa only [Real.norm_eq_abs] using Gd_bound x y)

theorem Gd_int_mul {a : ℝ → ℝ} (ha : ContinuousOn a ray) {B : ℝ}
    (hb : ∀ x, 0 ≤ x → |a x| ≤ B) (x : ℝ) :
    Integrable (fun y => Gd x y * a y) ν := by
  refine (Gd_int x).integrableOn.mul_bdd (c := B)
    (ha.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  simpa only [Real.norm_eq_abs] using hb y hy

theorem G_int_mul {a : ℝ → ℝ} (ha : ContinuousOn a ray) {B : ℝ}
    (hb : ∀ x, 0 ≤ x → |a x| ≤ B) (x : ℝ) :
    Integrable (fun y => G (x-y) * a y) ν := by
  refine (G_shift_int x).integrableOn.mul_bdd (c := B)
    (ha.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  simpa only [Real.norm_eq_abs] using hb y hy

theorem row_deriv {a : ℝ → ℝ} (ha : ContinuousOn a ray) {B : ℝ}
    (hb : ∀ x, 0 ≤ x → |a x| ≤ B) (x : ℝ) :
    HasDerivAt (fun z => ∫ y, G (z-y)*a y ∂ν) (row ν Gd a x) x := by
  have hi : Integrable (fun y => 4 * (2 * exp 1 * gaussian (2*2) x y) * B) ν :=
    (((int_gaussian (by norm_num : (0:ℝ)<2*2) x).const_mul (2 * exp 1)).const_mul
      4 |>.mul_const B).integrableOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z y => G (z-y)*a y)
    (F' := fun z y => Gd z y * a y) (Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<2))
    (.of_forall fun z => (G_int_mul ha hb z).aestronglyMeasurable) (G_int_mul ha hb x)
    (Gd_int_mul ha hb x).aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    intro z hz
    rw [Real.norm_eq_abs, abs_mul]
    have hzx := Metric.mem_ball.mp hz
    rw [Real.dist_eq] at hzx
    have h₁ := (Gd_bound z y).trans
      (mul_le_mul_of_nonneg_left (gaussian_dom (by norm_num) hzx.le y) (by norm_num))
    exact mul_le_mul h₁ (hb y hy) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · exact .of_forall fun y z _ => (G_deriv z y).mul_const (a y)

theorem tendsto_of_exp_bound {f : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (h : ∀ x, 0 ≤ x → |f x| ≤ A * exp (-c*x)) :
    Tendsto f atTop (𝓝 0) := by
  have h₁ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hc)
  have h₂ : Tendsto (fun x => A * exp (-c*x)) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_comm c, neg_mul] using h₁.const_mul A
  exact squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop 0] with x hx
                               simpa only [Real.norm_eq_abs] using h x hx) h₂

theorem integrable_of_exp_bound {f : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (hf : AEStronglyMeasurable f ν) (h : ∀ x, 0 ≤ x → |f x| ≤ A * exp (-c*x)) :
    Integrable f ν := by
  have hi : IntegrableOn (fun x : ℝ => exp (-c*x)) ray := by
    rw [ray, integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [Real.rpow_one, Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<0) zero_lt_one hc
  refine (hi.const_mul A).mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  simpa only [Real.norm_eq_abs] using h x hx

theorem G_decay (x c : ℝ) : G x ≤ exp (c^2/4) / √π * exp (-c*x) := by
  unfold G
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (x-c/2)]

theorem G_tendsto : Tendsto G atTop (𝓝 0) :=
  tendsto_of_exp_bound zero_lt_one fun x _ => by
    rw [abs_of_pos (G_pos x)]
    exact G_decay x 1

theorem Gd_mass (x : ℝ) : ∫ y, Gd x y ∂ν = G x := by
  have hd (y : ℝ) : HasDerivAt (fun t => -G (t-x)) (Gd x y) y := by
    rw [Gd_swap]
    exact (G_deriv y x).neg
  have ht : Tendsto (fun t => -G (t-x)) atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => t-x) atTop atTop :=
      tendsto_atTop.2 fun a => (eventually_ge_atTop (a+x)).mono fun t ht => by linarith
    simpa [Function.comp_def] using (G_tendsto.comp he).neg
  unfold ν ray
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hd y) (Gd_int x).integrableOn ht]
  simp [G]

theorem row_Gd_decay {a : ℝ → ℝ} {A c : ℝ} (ha : ContinuousOn a ray)
    (hb : ∃ B, ∀ y, 0 ≤ y → |a y| ≤ B) (hA : 0 < A)
    (hdec : ∀ y, 0 ≤ y → |a y-1| ≤ A * exp (-c*y)) (x : ℝ) :
    |row ν Gd a x| ≤ (exp (c^2/4)/√π + 4*A*exp (c^2)) * exp (-c*x) := by
  obtain ⟨B, hB⟩ := hb
  have hi := Gd_int_mul ha hB x
  have hi' : Integrable (Gd x) ν := (Gd_int x).integrableOn
  let H := 4*A*exp (c^2) * exp (-c*x)
  have hg := (int_gaussian (by norm_num : (0:ℝ)<2) (x-2*c)).const_mul H
  have hm : ∀ᵐ y ∂ν, ‖Gd x y*a y-Gd x y‖ ≤ H*gaussian 2 (x-2*c) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    rw [Real.norm_eq_abs, ← mul_sub_one, abs_mul]
    have h₁ := Gd_bound x y
    apply (mul_le_mul h₁ (hdec y hy) (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans
    have he : gaussian 2 x y * exp (-c*y) =
        exp (c^2) * exp (-c*x) * gaussian 2 (x-2*c) y := by
      unfold gaussian G
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← mul_div_assoc,
        ← mul_div_assoc, ← exp_add, ← exp_add]
      congr 3
      ring
    exact le_of_eq (by unfold H; linear_combination 4*A*he)
  have h₁ := integral_mono_ae (hi.sub hi').norm (hg.integrableOn (s := ray)) hm
  have h₂ := setIntegral_le_integral hg (s := ray)
    (.of_forall fun y => mul_nonneg (by unfold H; positivity)
      (gaussian_pos (by norm_num) _ _).le)
  have hh : ∫ y, H*gaussian 2 (x-2*c) y = H := by
    rw [integral_const_mul, mass_gaussian (by norm_num), mul_one]
  rw [hh] at h₂
  have he := (norm_integral_le_integral_norm (μ := ν)
    (fun y => Gd x y*a y-Gd x y)).trans (h₁.trans h₂)
  rw [integral_sub hi hi', Gd_mass, Real.norm_eq_abs] at he
  unfold row
  rw [add_mul]
  have h₃ := G_decay x c
  unfold H at he
  rw [abs_le] at he ⊢
  constructor <;> linarith [G_pos x]

namespace IsProfile

variable {m : ℝ → ℝ}

theorem abs_bound (hm : IsProfile m) : ∃ B, ∀ y, 0 ≤ y → |m y| ≤ B := by
  obtain ⟨B, hb⟩ := hm.bounded
  exact ⟨B, fun y hy => by rw [abs_of_pos (hm.pos y hy)]; exact hb y hy⟩

theorem hasDeriv (hm : IsProfile m) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt m (-(flux m x)*m x) ray x := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  let f := fun z => ∫ y, G (z-y)*m y ∂ν
  have he (z : ℝ) (hz : 0 ≤ z) : f z = (m z)⁻¹ :=
    eq_inv_of_mul_eq_one_right (hm.eq z hz)
  have hd : HasDerivAt f (row ν Gd m x) x := row_deriv hm.cont hb x
  have ht := hd.inv (by rw [he x hx]; exact inv_ne_zero (hm.pos x hx).ne')
  have hder : -(row ν Gd m x) / f x ^ 2 = -(flux m x) * m x := by
    rw [he x hx]
    unfold flux
    field_simp
  rw [hder] at ht
  exact ht.hasDerivWithinAt.congr (fun y hy => by simp [he y hy]) (by simp [he x hx])

theorem virial (hm : IsProfile m) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun t => log (m t)) (-flux m x) ray x := by
  have hd := (hm.hasDeriv x hx).log (hm.pos x hx).ne'
  rwa [mul_div_cancel_right₀ _ (hm.pos x hx).ne'] at hd

theorem derivative_decay (hm : IsProfile m) :
    ∃ c > 0, ∃ D > 0, ∀ x, 0 ≤ x →
      |m x-1| + |derivWithin m ray x| + |flux m x| ≤ D * exp (-c*x) := by
  obtain ⟨c, hc, A, hA, h⟩ := hm.decay
  obtain ⟨B, hb⟩ := hm.abs_bound
  have hB := (abs_nonneg _).trans (hb 0 le_rfl)
  let U := exp (c^2/4)/√π + 4*A*exp (c^2)
  have hU : 0 < U := by unfold U; positivity
  refine ⟨c, hc, A + B*U*B + B*U, by positivity, fun x hx => ?_⟩
  have ht : |flux m x| ≤ B*(U*exp (-c*x)) := by
    unfold flux
    rw [abs_mul]
    exact mul_le_mul (hb x hx) (row_Gd_decay hm.cont hm.abs_bound hA h x) (abs_nonneg _) hB
  rw [(hm.hasDeriv x hx).derivWithin (uniqueDiffOn_Ici _ x hx), abs_mul, abs_neg]
  linarith only [h x hx, ht, mul_le_mul ht (hb x hx) (abs_nonneg _) (by positivity)]

end IsProfile
end SinkhornBoundary
