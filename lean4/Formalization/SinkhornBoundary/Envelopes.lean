module

public import Formalization.SinkhornBoundary.Variation
public import Formalization.SinkhornBoundary.ScalingError

/-! ## Integration of displacement bounds, including endpoint and scaling errors -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def disp (h : ℝ) (z : ℝ × ℝ) := (z.1-z.2)/h
def radius (r : ℝ) := 1 + r^2
def loss (L h : ℝ) (ρ a : ℝ → ℝ) (x : ℝ) :=
  h + stripWeight 1 L h x + |a x - root ρ x|
def losses (L h : ℝ) (ρ a : ℝ → ℝ) (z : ℝ × ℝ) :=
  loss L h ρ a z.1 + loss L h ρ a z.2

theorem radius_one (r : ℝ) : 1 ≤ radius r := le_add_of_nonneg_right (sq_nonneg _)
theorem radius_pos (r : ℝ) : 0 < radius r := zero_lt_one.trans_le (radius_one r)
theorem radius_abs (r : ℝ) : |r| ≤ radius r := by
  unfold radius
  nlinarith [sq_nonneg (|r|-1), sq_abs r]
theorem radius_neg (r : ℝ) : radius (-r) = radius r := by simp [radius]

structure Majorant (K : ℝ → ℝ) : Prop where
  cont : Continuous K
  nn : ∀ r, 0 ≤ K r
  even : ∀ r, K (-r) = K r
  int : Integrable K

/-- Nonnegative polynomials in the absolute displacement. -/
inductive Weight : (ℝ → ℝ) → Prop
  | const {a : ℝ} (ha : 0 ≤ a) : Weight (fun _ => a)
  | linear : Weight (fun r => |r|)
  | add {P Q} (u : Weight P) (v : Weight Q) : Weight (fun r => P r + Q r)
  | mul {P Q} (u : Weight P) (v : Weight Q) : Weight (fun r => P r * Q r)

variable {K P Q ρ a : ℝ → ℝ} {L h c M : ℝ}

namespace Weight

theorem pow (u : Weight P) (n : ℕ) : Weight (fun r => P r ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul u

theorem rad : Weight radius := by
  have h := (const zero_le_one).add (linear.pow 2)
  unfold radius
  simpa only [sq_abs] using h

theorem cont (u : Weight P) : Continuous P := by
  induction u with
  | const => exact continuous_const
  | linear => exact continuous_id.abs
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem nn (u : Weight P) (r : ℝ) : 0 ≤ P r := by
  induction u with
  | const h => exact h
  | linear => exact abs_nonneg _
  | add _ _ h k => exact add_nonneg h k
  | mul _ _ h k => exact mul_nonneg h k

theorem even (u : Weight P) (r : ℝ) : P (-r) = P r := by
  induction u with
  | const => rfl
  | linear => exact abs_neg _
  | add _ _ h k => exact congrArg₂ (· + ·) h k
  | mul _ _ h k => exact congrArg₂ (· * ·) h k

theorem moments (u : Weight P) (hk : ∀ n : ℕ, Integrable (fun r => |r|^n * K r)) :
    ∀ n : ℕ, Integrable (fun r => |r|^n * (P r * K r)) := by
  induction u generalizing K with
  | @const b _ =>
    intro n
    simpa only [mul_left_comm b] using (hk n).const_mul b
  | linear =>
    intro n
    simpa only [pow_succ, mul_assoc] using hk (n+1)
  | add _ _ h k =>
    intro n
    simp only [add_mul, mul_add]
    exact (h hk n).add (k hk n)
  | mul _ _ h k =>
    simp only [mul_assoc]
    exact h (k hk)

theorem integrate (u : Weight P) (hk : ∀ n : ℕ, Integrable (fun r => |r|^n * K r)) :
    Integrable (fun r => P r * K r) := by simpa using u.moments hk 0

theorem gaussian (u : Weight P) : Majorant (fun r => P r * G r) :=
  ⟨u.cont.mul G_cont, fun r => mul_nonneg (u.nn _) (G_pos _).le,
    fun r => by rw [u.even, G_even], u.integrate G_abs_int⟩

theorem broad (u : Weight P) (hc : 0 < c) : Majorant (fun r => P r * exp (-c*r^2)) := by
  refine ⟨u.cont.mul (by fun_prop), fun r => mul_nonneg (u.nn _) (exp_pos _).le,
    fun r => by rw [u.even, neg_sq], u.integrate ?_⟩
  intro n
  have hi := integrable_rpow_mul_exp_neg_mul_sq hc
    (show (-1:ℝ) < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (exp_pos _)] using hi.norm

theorem tails (u : Weight P) : Integrable (fun r => P r * (G r * envelope 1 r)) := by
  apply u.integrate
  intro n
  simpa only [mul_assoc] using envelope_int n 1

end Weight

theorem box_int {F : ℝ × ℝ → ℝ} (hc : ContinuousOn F (seg L ×ˢ seg L)) :
    Integrable F ((dx L).prod (dx L)) := by
  rw [dx, Measure.prod_restrict]
  exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem box_ae (L : ℝ) : ∀ᵐ z ∂(dx L).prod (dx L), z ∈ seg L ×ˢ seg L := by
  rw [dx, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem disp_swap (h : ℝ) (z : ℝ × ℝ) : disp h z.swap = -disp h z := by
  simp only [disp, Prod.fst_swap, Prod.snd_swap, ← neg_div, neg_sub]

theorem box_left (hc : ContinuousOn P (seg L)) :
    ContinuousOn (fun z : ℝ × ℝ => P z.1) (seg L ×ˢ seg L) :=
  hc.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.1)

theorem box_right (hc : ContinuousOn P (seg L)) :
    ContinuousOn (fun z : ℝ × ℝ => P z.2) (seg L ×ˢ seg L) :=
  hc.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.2)

namespace Majorant

variable (k : Majorant K)
include k

theorem mass : 0 ≤ ∫ r, K r := integral_nonneg k.nn

theorem add (u : Majorant P) : Majorant (fun r => K r + P r) :=
  ⟨k.cont.add u.cont, fun r => add_nonneg (k.nn r) (u.nn r),
    fun r => by rw [k.even, u.even], k.int.add u.int⟩

theorem row_le (hh : 0 < h) (x L : ℝ) :
    (∫ y, K (disp h (x,y))/h ∂dx L) ≤ ∫ r, K r := by
  rw [dx, ← integral_indicator measurableSet_Icc, integral_change_scale _ x hh,
    ← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le k.int
  filter_upwards with r
  by_cases hx : x-h*r ∈ seg L
  · rw [indicator_of_mem hx, mul_div_cancel₀ _ hh.ne',
      show disp h (x,x-h*r) = r by simp [disp, mul_div_cancel_left₀ _ hh.ne'],
      Real.norm_eq_abs, abs_of_nonneg (k.nn _)]
  · rw [indicator_of_notMem hx, mul_zero, norm_zero]
    exact k.nn _

theorem left_le (hh : 0 < h) (hc : ContinuousOn P (seg L)) (hn : ∀ x ∈ seg L, 0 ≤ P x) :
    (∫ z, P z.1 * (K (disp h z)/h) ∂(dx L).prod (dx L)) ≤
      (∫ x, P x ∂dx L) * ∫ r, K r := by
  have hi : ContinuousOn (fun z : ℝ × ℝ => P z.1 * (K (disp h z)/h)) (seg L ×ˢ seg L) :=
    (box_left hc).mul
      ((k.cont.comp (show Continuous (disp h) by unfold disp; fun_prop)).continuousOn.div_const _)
  rw [integral_prod _ (box_int hi), ← integral_mul_const]
  apply integral_mono_ae (box_int hi).integral_prod_left (hc.integrableOn_Icc.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (k.row_le hh x L) (hn x hx)

theorem both_le (hh : 0 < h) (hc : ContinuousOn P (seg L)) (hn : ∀ x ∈ seg L, 0 ≤ P x)
    {F : ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ z ∈ seg L ×ˢ seg L, |F z| ≤ s * (P z.1 + P z.2) * (K (disp h z)/h)) :
    |∫ z, F z ∂(dx L).prod (dx L)| ≤ s * (2 * (∫ x, P x ∂dx L) * ∫ r, K r) := by
  have ht : ContinuousOn (fun z => K (disp h z)/h) (seg L ×ˢ seg L) :=
    (k.cont.comp (show Continuous (disp h) by unfold disp; fun_prop)).continuousOn.div_const _
  have i₁ : Integrable (fun z => P z.1 * (K (disp h z)/h)) ((dx L).prod (dx L)) :=
    box_int ((box_left hc).mul ht)
  have i₂ : Integrable (fun z => P z.2 * (K (disp h z)/h)) ((dx L).prod (dx L)) :=
    box_int ((box_right hc).mul ht)
  have e₂ : (∫ z, P z.2 * (K (disp h z)/h) ∂(dx L).prod (dx L)) =
      ∫ z, P z.1 * (K (disp h z)/h) ∂(dx L).prod (dx L) := by
    conv_lhs => rw [← integral_prod_swap]
    simp only [disp_swap, k.even, Prod.snd_swap]
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le ((i₁.fun_add i₂).const_mul s) ?_)
  · rw [integral_const_mul, integral_add i₁ i₂, e₂]
    apply mul_le_mul_of_nonneg_left _ hs
    linarith only [k.left_le hh hc hn]
  filter_upwards [box_ae L] with z hz
  rw [Real.norm_eq_abs, ← add_mul, ← mul_assoc]
  exact hf z hz

end Majorant

theorem loss_nn (hh : 0 < h) (L : ℝ) (ρ a : ℝ → ℝ) (x : ℝ) : 0 ≤ loss L h ρ a x :=
  add_nonneg (add_nonneg hh.le (stripWeight_pos _ _ _ _).le) (abs_nonneg _)

theorem loss_cont (hp : Density volume (seg L) ρ) (ha : GaussianScaling (seg L) h ρ a) :
    ContinuousOn (loss L h ρ a) (seg L) :=
  (continuousOn_const.add (show ContinuousOn (stripWeight 1 L h) (seg L) by
    unfold stripWeight; fun_prop)).add (ha.cont.sub (root_cont hp)).abs

theorem loss_integral (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ M ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 → ∀ a, GaussianScaling (seg L) h ρ a →
      (∫ x, loss L h ρ a x ∂dx L) ≤ M*h := by
  obtain ⟨D, hd, he⟩ := scaling_norms hL hp hf
  refine ⟨L+2+D, by positivity, fun h hh h₁ a ha => ?_⟩
  have hi : Integrable (stripWeight 1 L h) (dx L) :=
    ContinuousOn.integrableOn_Icc (by unfold stripWeight; fun_prop)
  have hj : Integrable (fun x => |a x - root ρ x|) (dx L) :=
    (ha.cont.sub (root_cont hp)).abs.integrableOn_Icc
  unfold loss
  rw [integral_add ((integrable_const _).fun_add hi) hj, integral_add (integrable_const _) hi,
    seg_const hL.le]
  linarith only [(he h hh h₁ a ha).2, stripWeight_integral zero_lt_one hh hL.le]

end SinkhornBoundary
