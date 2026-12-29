module

public import Formalization.SinkhornBoundary.SecondDefect
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! ## Splitting an even displacement moment into the two endpoint defects

Split `ab - 1` into `(a-1)(1+b)/2` and `(b-1)(1+a)/2`. This assigns
half the interaction to each wall and gives an integrable majorant
independent of the location of the opposite endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology

namespace SinkhornBoundary

variable {m U : ℝ → ℝ} {s t c B : ℝ}

def zeroWall (m : ℝ → ℝ) (s r : ℝ) := ray.indicator m s * ray.indicator m (s-r)
def share (a b : ℝ) := (a-1)*((1+b)/2)
def shareRow (m U : ℝ → ℝ) (s t : ℝ) :=
  ∫ r, U r*G r * share (zeroWall m s r) (zeroWall m t (-r))

def momentWeight (U : ℝ → ℝ) (c r : ℝ) := |U r| * G r * envelope c r

theorem momentWeight_nn (U : ℝ → ℝ) (c r : ℝ) : 0 ≤ momentWeight U c r :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (G_pos r).le) (envelope_pos c r).le

theorem zeroWall_eq (m : ℝ → ℝ) (hs : 0 ≤ s) (r) : zeroWall m s r = wall m s r := by
  rw [zeroWall,indicator_of_mem (show s ∈ ray from hs),wall]

theorem IsProfile.zeroWall_meas (hm : IsProfile m) :
    Measurable (fun z : ℝ × ℝ => zeroWall m z.1 z.2) := by
  have hi : Measurable (ray.indicator m) := by
    classical
    exact hm.cont.measurable_piecewise continuousOn_const measurableSet_Ici
  exact (hi.comp measurable_fst).mul (hi.comp (measurable_fst.sub measurable_snd))

theorem IsProfile.share_meas (hm : IsProfile m) (hu : Continuous U) :
    Measurable (fun z : ℝ × ℝ => shareRow m U z.1 z.2) := by
  have h₁ : Measurable (fun w : (ℝ × ℝ) × ℝ => zeroWall m w.1.1 w.2) :=
    hm.zeroWall_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun w : (ℝ × ℝ) × ℝ => zeroWall m w.1.2 (-w.2)) :=
    hm.zeroWall_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd.neg)
  have h : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      U w.2*G w.2*share (zeroWall m w.1.1 w.2) (zeroWall m w.1.2 (-w.2))) :=
    ((hu.mul G_cont).measurable.comp measurable_snd).mul
      ((h₁.sub measurable_const).mul ((measurable_const.add h₂).div_const _))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem wall_integral (m U : ℝ → ℝ) (s : ℝ) :
    (∫ r, U r*G r*wall m s r) = ∫ y, U (s-y)*planRay m s y ∂ν := by
  rw [← integral_sub_left_eq_self _ volume s,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with y
  rw [wall,sub_sub_cancel]
  by_cases hy : y ∈ ray
  · rw [indicator_of_mem hy,indicator_of_mem hy,planRay]
    ring
  · simp [hy]

namespace WallBounds

variable (p : WallBounds m c B)
include p

theorem share_dom (U : ℝ → ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) :
    ‖U r*G r*share (zeroWall m s r) (zeroWall m t (-r))‖ ≤
      B^2 * exp (-c*s) * momentWeight U c r := by
  have hB := zero_lt_one.trans_le p.size
  have hg := G_pos r
  have hb : |(1+wall m t (-r))/2| ≤ B := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(abs_add_le 1 (wall m t (-r))).trans (add_le_add le_rfl
      (p.bound _ ht _).1),abs_one (α := ℝ),p.size]
  have ha : |wall m s r - 1| ≤ B * exp (-c*s) * envelope c r :=
    (p.bound s hs r).2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (exp_pos _).le) (by positivity))
  rw [zeroWall_eq m hs,zeroWall_eq m ht,Real.norm_eq_abs,share,abs_mul,abs_mul,
    abs_of_pos hg,abs_mul,momentWeight]
  have h := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ |U r| * G r by positivity)]

theorem share_int (hu : Continuous U) (hi : Integrable (momentWeight U c))
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun r => U r*G r*share (zeroWall m s r) (zeroWall m t (-r))) := by
  have ha : Measurable (zeroWall m s) := by
    simp_rw [show zeroWall m s = wall m s from funext (zeroWall_eq m hs)]
    exact p.profile.wall_meas _
  have hb : Measurable (fun r => zeroWall m t (-r)) :=
    (show Measurable (zeroWall m t) from
      (funext (zeroWall_eq m ht)).symm ▸ p.profile.wall_meas _).comp measurable_neg
  exact (hi.const_mul _).mono'
    (((hu.mul G_cont).measurable.mul ((ha.sub measurable_const).mul
      ((measurable_const.add hb).div_const _))).aestronglyMeasurable)
    (.of_forall (p.share_dom U hs ht))

theorem share_bound (hi : Integrable (momentWeight U c)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |shareRow m U s t| ≤ (B^2 * ∫ r, momentWeight U c r) * exp (-c*s) := by
  rw [shareRow,← Real.norm_eq_abs,mul_right_comm,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall (p.share_dom U hs ht))

theorem wall_tendsto (r : ℝ) : Tendsto (fun t => zeroWall m t r) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_exp_bound p.pos
  intro t ht
  rw [zeroWall_eq m ht,Real.norm_eq_abs,abs_abs]
  exact (p.bound _ ht r).2.trans_eq (mul_right_comm _ _ _)

theorem share_tendsto (hu : Continuous U) (hi : Integrable (momentWeight U c))
    (hg : Integrable (fun r => U r * G r)) (hs : 0 ≤ s) :
    Tendsto (shareRow m U s) atTop (𝓝 (momentDefect m U s)) := by
  have hw := hg.mul_bdd (c := B) (p.profile.wall_meas s).aestronglyMeasurable
    (.of_forall fun r => (p.bound _ hs r).1)
  have he : momentDefect m U s = ∫ r, U r*G r*(wall m s r - 1) := by
    rw [momentDefect,← wall_integral,← integral_sub hw hg]
    simp_rw [mul_sub_one]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t r => U r*G r*share (zeroWall m s r) (zeroWall m t (-r)))
    (fun r => B^2*exp (-c*s)*momentWeight U c r)
    ((eventually_ge_atTop 0).mono fun _ ht => (p.share_int hu hi hs ht).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun _ ht => .of_forall (p.share_dom U hs ht))
    (hi.const_mul _) (.of_forall fun r => ?_)
  have ht := (((p.wall_tendsto (-r)).const_add 1).div_const 2).const_mul (wall m s r - 1)
  simpa only [share,zeroWall_eq m hs,show (1+(1:ℝ))/2 = 1 by norm_num,mul_one] using
    ht.const_mul (U r*G r)

theorem share_identity (hu : Continuous U) (hi : Integrable (momentWeight U c))
    (hg : Integrable (fun r => U r * G r)) (hu' : ∀ r, U (-r) = U r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ r, U r*G r*bridge m s t r) = (∫ r, U r*G r) + shareRow m U s t + shareRow m U t s := by
  let f := fun s t r => U r*G r*share (zeroWall m s r) (zeroWall m t (-r))
  have ih : Integrable (fun r => f t s (-r)) := by
    simpa only [zero_sub] using
      (integrable_comp_sub_left (f t s) 0 (μ := volume)).mpr (p.share_int hu hi ht hs)
  change _ = (∫ r, U r * G r) + (∫ r, f s t r) + ∫ r, f t s r
  rw [← integral_neg_eq_self (f t s),← integral_add hg (p.share_int hu hi hs ht),
    ← integral_add (hg.fun_add (p.share_int hu hi hs ht)) ih]
  apply integral_congr_ae
  filter_upwards with r
  simp only [f,hu',G_even,neg_neg,share,zeroWall_eq m hs,zeroWall_eq m ht,bridge]
  ring

end WallBounds
end SinkhornBoundary
