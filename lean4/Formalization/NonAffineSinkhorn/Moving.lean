module

public import Formalization.NonAffineSinkhorn.Height

/-! Moving base points and increments. Only the strict derivative of the
first derivative at the limiting point is needed for the quadratic term. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric Asymptotics SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Moving
variable {E V α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter α}
  {x y : α → E} {h : α → ℝ} {p v : E} {f : E → V}

theorem scale_bound {vfun : α → E} (hh : ∀ᶠ i in l, h i ≠ 0)
    (hv : Tendsto (fun i => (h i)⁻¹ • vfun i) l (𝓝 v)) :
    vfun =O[l] h := by
  apply isBigO_iff.mpr
  refine ⟨‖v‖+1,?_⟩
  filter_upwards [hh,hv.norm.eventually_lt_const (lt_add_one _)] with i hi he
  rw [norm_smul,norm_inv,← div_eq_inv_mul,div_lt_iff₀ (norm_pos_iff.mpr hi)] at he
  exact he.le

theorem first {D : E →L[ℝ] V} (hd : HasStrictFDerivAt f D p)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 p))
    (hh : ∀ᶠ i in l, h i ≠ 0)
    (hv : Tendsto (fun i => (h i)⁻¹ • (y i - x i)) l (𝓝 v)) :
    Tendsto (fun i => (h i)⁻¹ • (f (y i)-f (x i))) l (𝓝 (D v)) := by
  have ho := (hd.isLittleO.comp_tendsto (hy.prodMk_nhds hx)).trans_isBigO
    (scale_bound (vfun := fun i => y i - x i) hh hv)
  have ht := ho.tendsto_inv_smul_nhds_zero.add ((D.continuous.tendsto _).comp hv)
  simpa only [comp_apply,smul_sub,map_sub,map_smul,sub_add_cancel,zero_add] using ht

def Hess (f : E → V) (p : E) := fderiv ℝ (fderiv ℝ f) p

theorem quadratic (hf : ContDiff ℝ 2 f) (p : E) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ x ∈ ball p δ, ∀ y ∈ ball p δ,
      ‖f y - f x - fderiv ℝ f x (y-x) - (1/2:ℝ) • Hess f p (y-x) (y-x)‖ ≤
        c * ‖y-x‖^2 := by
  have h₁ := hf.fderiv_right (m := 1) (by norm_num)
  have h₂ : HasStrictFDerivAt (fderiv ℝ f) (Hess f p) p :=
    h₁.contDiffAt.hasStrictFDerivAt (h₁.differentiable one_ne_zero _).hasFDerivAt one_ne_zero
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (h₂.isLittleO.bound hc)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  let w := y-x
  let P := fun t : ℝ => x + t • w
  let F := fun t : ℝ => f (P t) - t • fderiv ℝ f x w - (t^2/2) • Hess f p w w
  let D := fun t : ℝ => (fderiv ℝ f (P t) - fderiv ℝ f x - Hess f p (t • w)) w
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have hp : HasDerivAt P w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
    have ht := ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hp).sub
      ((hasDerivAt_id' t).smul_const (fderiv ℝ f x w))
    convert! ht.sub ((((hasDerivAt_id' t).pow 2).div_const 2).smul_const (Hess f p w w)) using 1
    simp [D]
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖D t‖ ≤ c * ‖w‖^2 := by
    have hp : P t ∈ ball p δ := by
      rw [show P t = (1-t) • x + t • y by unfold P w; module]
      exact convex_ball p δ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have hu := hb (P t,x) (by rw [← ball_prod_same]; exact ⟨hp,hx⟩)
    change ‖fderiv ℝ f (P t) - fderiv ℝ f x - Hess f p (P t-x)‖ ≤ c * ‖P t-x‖ at hu
    rw [show P t-x = t • w by simp [P],norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hu
    apply (ContinuousLinearMap.le_opNorm _ w).trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ht.2) hc.le)) (norm_nonneg _)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := D) (fun t _ => (hd t).hasDerivWithinAt) he
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [F,P,w,one_smul,add_sub_cancel,zero_smul,add_zero,one_pow,
    zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,norm_one,mul_one] at h
  convert! h using 2
  abel

theorem second (hf : ContDiff ℝ 2 f) (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 p))
    (hh : ∀ᶠ i in l, h i ≠ 0)
    (hv : Tendsto (fun i => (h i)⁻¹ • (y i - x i)) l (𝓝 v)) :
    Tendsto (fun i => (h i ^ 2)⁻¹ • (f (y i)-f (x i)-fderiv ℝ f (x i) (y i-x i)))
      l (𝓝 ((1/2:ℝ) • Hess f p v v)) := by
  let w := fun i => y i-x i
  have ho : (fun i => f (y i)-f (x i)-fderiv ℝ f (x i) (w i) -
        (1/2:ℝ) • Hess f p (w i) (w i)) =o[l] (fun i => ‖w i‖^2) := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨δ,hδ,hb⟩ := quadratic hf p hc
    filter_upwards [hx (ball_mem_nhds _ hδ), hy (ball_mem_nhds _ hδ)] with i hi hj
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb _ hi _ hj
  have hw : w =O[l] h := scale_bound hh hv
  have hu := (ho.trans_isBigO (hw.norm_left.pow 2)).tendsto_inv_smul_nhds_zero
  have ha : Continuous (fun w => Hess f p w w) := by fun_prop
  have hv' := ((ha.tendsto _).comp hv).const_smul (1/2:ℝ)
  rw [← zero_add ((1/2:ℝ) • _)]
  apply (hu.add hv').congr
  intro i
  simp only [w,comp_apply,map_smul,smul_apply]
  module

end NonAffineSinkhorn.Moving
