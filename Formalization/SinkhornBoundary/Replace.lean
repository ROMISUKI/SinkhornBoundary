module

public import Formalization.SinkhornBoundary.Localize
public import Mathlib.Topology.Algebra.Polynomial

/-! ## Polynomial expectations under the optimal self-coupling, equation (4.7) -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

variable {L A h B x : ℝ} {ρ a F R P : ℝ → ℝ}

theorem polynomial_weight (p : Polynomial ℝ) :
    ∃ P, Weight P ∧ ∀ r, |p.eval r| ≤ P r := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    obtain ⟨P,hP,hp⟩ := u
    obtain ⟨Q,hQ,hq⟩ := v
    refine ⟨_, hP.add hQ, fun r => ?_⟩
    rw [Polynomial.eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hp r) (hq r))
  | monomial n b =>
    refine ⟨_, (Weight.const (abs_nonneg b)).mul (Weight.linear.pow n), fun r => ?_⟩
    rw [Polynomial.eval_monomial, abs_mul, abs_pow]

theorem outside_strip (hh : 0 < h) {r : ℝ} (ho : x-h*r ∉ seg L) :
    1 ≤ stripWeight 1 L h x * envelope 1 r := by
  have a := exp_pos (-1*(x/h))
  have b := exp_pos (-1*((L-x)/h))
  have c := exp_pos (1*r)
  have d := exp_pos (-1*r)
  unfold stripWeight envelope
  simp only [seg, mem_Icc, not_and_or, not_le] at ho
  rcases ho with ho | ho
  · have ht : x/h ≤ r := (div_le_iff₀ hh).mpr (by linarith)
    apply le_trans (b := exp (-1*(x/h)) * exp (1*r))
    · rw [← exp_add, one_le_exp_iff]; linarith
    exact mul_le_mul (by linarith) (by linarith) c.le (by positivity)
  · have ht : (L-x)/h ≤ -r := (div_le_iff₀ hh).mpr (by linarith)
    apply le_trans (b := exp (-1*((L-x)/h)) * exp (-1*r))
    · rw [← exp_add, one_le_exp_iff]; linarith
    exact mul_le_mul (by linarith) (by linarith) d.le (by positivity)

def tailMass (P : ℝ → ℝ) := ∫ r, P r * (G r * envelope 1 r)

theorem Weight.tail_nn (u : Weight P) : 0 ≤ tailMass P :=
  integral_nonneg fun r => mul_nonneg (u.nn r) (mul_nonneg (G_pos _).le (envelope_pos _ _).le)

theorem truncate_row (hh : 0 < h) (L x : ℝ) (hc : Continuous R)
    (u : Weight P) (hb : ∀ r, |R r| ≤ P r) :
    |(∫ y, R (disp h (x,y)) * (G (disp h (x,y))/h) ∂dx L) - ∫ r, R r * G r| ≤
      stripWeight 1 L h x * tailMass P := by
  have hi : Integrable (fun r => R r * G r) := by
    apply u.gaussian.int.mono' (hc.mul G_cont).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (G_pos _)]
    exact mul_le_mul_of_nonneg_right (hb _) (G_pos _).le
  let S := {r | x-h*r ∈ seg L}
  have hs : MeasurableSet S := measurableSet_Icc.preimage
    (show Measurable (fun r => x-h*r) by fun_prop)
  have he : (∫ y, R (disp h (x,y)) * (G (disp h (x,y))/h) ∂dx L) =
      ∫ r, S.indicator (fun t => R t * G t) r := by
    rw [dx, ← integral_indicator measurableSet_Icc, integral_change_scale _ x hh,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hz : r ∈ S
    · rw [indicator_of_mem (show x-h*r ∈ seg L from hz), indicator_of_mem hz,
        show disp h (x,x-h*r) = r by simp [disp, mul_div_cancel_left₀ _ hh.ne']]
      field_simp
    rw [indicator_of_notMem (show x-h*r ∉ seg L from hz), indicator_of_notMem hz, mul_zero]
  rw [he, ← integral_sub (hi.indicator hs) hi, tailMass, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (u.tails.const_mul _)
  filter_upwards with r
  have h₀ := stripWeight_pos 1 L h x
  have h₁ := u.nn r
  have h₂ := G_pos r
  have h₃ := envelope_pos 1 r
  by_cases hz : r ∈ S
  · rw [indicator_of_mem hz, sub_self, norm_zero]
    positivity
  rw [indicator_of_notMem hz, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos h₂]
  have h₄ := mul_le_mul_of_nonneg_left (outside_strip (x := x) (r := r) (L := L) hh hz)
    (show 0 ≤ P r * G r by positivity)
  linarith only [h₄, mul_le_mul_of_nonneg_right (hb r) h₂.le]

def replaceConst (A : ℝ) (P : ℝ → ℝ) :=
  2*A*(∫ r, (freezeBound A r * P r)*G r) + 2*A^2*tailMass P

theorem replaceConst_nn (ha : 0 ≤ A) (hp : Weight P) : 0 ≤ replaceConst A P := by
  have := ((freezeWeight ha).mul hp).gaussian.mass
  have := hp.tail_nn
  unfold replaceConst
  positivity

namespace Localized

variable (u : Localized L A h ρ a)
include u

theorem replace (hc : Continuous R) (w : Weight P) (hb : ∀ r, |R r| ≤ P r)
    (hf : AEStronglyMeasurable F (dx L)) (hn : 0 ≤ B) (hs : ∀ x ∈ seg L, |F x| ≤ B) :
    |(∫ z, F z.1 * R (disp h z) ∂selfPlan L h a) -
      (∫ x, ρ x * F x ∂dx L) * (∫ r, R r * G r)| ≤ replaceConst A P * B * h := by
  let K := fun z => R (disp h z) * (G (disp h z)/h)
  let f := fun z : ℝ × ℝ => (a z.1 * a z.2 * K z) * F z.1
  let g := fun z : ℝ × ℝ => (ρ z.1 * K z) * F z.1
  have ht : ContinuousOn K (seg L ×ˢ seg L) := by unfold K disp G; fun_prop
  have hf₁ : ∀ᵐ z ∂(dx L).prod (dx L), ‖F z.1‖ ≤ B := (box_ae L).mono fun z hz => hs _ hz.1
  have hi : Integrable f ((dx L).prod (dx L)) :=
    (box_int (((box_left u.scale.cont).mul (box_right u.scale.cont)).mul ht)).mul_bdd hf.comp_fst hf₁
  have hj : Integrable g ((dx L).prod (dx L)) :=
    (box_int ((box_left u.density.cont).mul ht)).mul_bdd hf.comp_fst hf₁
  have he : (∫ z, F z.1 * R (disp h z) ∂selfPlan L h a) =
      ∫ z, f z ∂(dx L).prod (dx L) := by
    rw [selfPlan_integral u.scale u.pos]
    apply integral_congr_ae
    filter_upwards with z
    change planDensity h a z * _ = _
    rw [plan_formula]
    unfold f K
    ring
  have h₁ : |(∫ z, f z ∂(dx L).prod (dx L)) - ∫ z, g z ∂(dx L).prod (dx L)| ≤
      B * (2*A*(∫ r, (freezeBound A r * P r)*G r))*h := by
    rw [← integral_sub hi hj]
    apply u.estimate ((freezeWeight u.Apos.le).mul w).gaussian hn
    intro z hz
    dsimp only [f,g,K]
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (G_pos _),
      abs_of_pos u.pos]
    have h₀ := u.pos.trans_le (losses_parts u.pos ρ a L z).1
    have h₂ := (freezeWeight u.Apos.le).nn (disp h z)
    have h₃ := w.nn (disp h z)
    have h₄ := G_pos (disp h z)
    have hh := u.pos
    apply le_trans (b := (losses L h ρ a z * freezeBound A (disp h z)) *
      (P (disp h z) * (G (disp h z)/h)) * B)
    · gcongr
      · exact u.freeze z hz
      · exact hb _
      · exact hs _ hz.1
    exact le_of_eq (by ring)
  have h₂ : |(∫ z, g z ∂(dx L).prod (dx L)) -
      (∫ x, ρ x * F x ∂dx L) * (∫ r, R r * G r)| ≤
      (A^2 * B * tailMass P) * (2*h/1) := by
    have ii : Integrable (fun x => ρ x * F x) (dx L) :=
      u.density.cont.integrableOn_Icc.mul_bdd hf ((ae_restrict_mem measurableSet_Icc).mono hs)
    rw [integral_prod _ hj, ← integral_mul_const,
      ← integral_sub hj.integral_prod_left (ii.mul_const _)]
    conv_rhs => rw [← zero_add ((A^2 * B * tailMass P) * _), ← mul_zero L]
    apply strip_integral u.length.le zero_lt_one u.pos (mul_nonneg
      (mul_nonneg (sq_nonneg A) hn) w.tail_nn)
    intro x hx
    dsimp only [g,K]
    rw [integral_mul_const, integral_const_mul, zero_add, mul_right_comm (ρ x), ← mul_sub, abs_mul,
      abs_mul]
    apply le_trans (mul_le_mul (mul_le_mul (u.rho_le x hx) (hs x hx) (abs_nonneg _) (sq_nonneg _))
      (truncate_row u.pos L x hc w hb) (abs_nonneg _) (by positivity))
    exact le_of_eq (by ring)
  rw [he]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by unfold replaceConst; ring))

end Localized

theorem replace_polynomial (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hr : ContDiffOn ℝ 2 ρ (seg L)) (p : Polynomial ℝ) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 → ∀ a, GaussianScaling (seg L) h ρ a →
      ∀ F : ℝ → ℝ, AEStronglyMeasurable F (dx L) → ∀ B ≥ 0, (∀ x ∈ seg L, |F x| ≤ B) →
      |(∫ z, F z.1 * p.eval (disp h z) ∂selfPlan L h a) -
        (∫ x, ρ x * F x ∂dx L) * (∫ r, p.eval r * G r)| ≤ D*B*h := by
  obtain ⟨A,ha,hu⟩ := localized hL hp hr
  obtain ⟨P,w,hb⟩ := polynomial_weight p
  exact ⟨_, replaceConst_nn (zero_le_one.trans ha) w, fun h hh h₁ a hs _ hf _ hn ht =>
    ((hu h hh h₁).2 a hs).replace p.continuous w hb hf hn ht⟩

end SinkhornBoundary
