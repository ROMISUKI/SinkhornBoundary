module

public import Formalization.SinkhornBoundary.Localize

/-! ## Boundary factors for the admissible variation -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

def edge (L h x : ℝ) := (1-exp (-(x/h)))*(1-exp (-((L-x)/h)))
def edge₁ (L h x : ℝ) := (exp (-(x/h))-exp (-((L-x)/h)))/h
def current (L : ℝ) (ρ p : ℝ → ℝ) (x : ℝ) := ρ x * slope L p x
def amplitude (L h : ℝ) (k : ℝ → ℝ) (x : ℝ) := edge L h x * k x
def amplitude₁ (L h : ℝ) (k : ℝ → ℝ) (x : ℝ) :=
  edge₁ L h x * k x + edge L h x * slope L k x
def edgeLoss (L h : ℝ) (z : ℝ × ℝ) := h + stripWeight 1 L h z.1 + stripWeight 1 L h z.2

structure CurrentBounds (L B : ℝ) (k : ℝ → ℝ) : Prop where
  pos : 0 < B
  diff : ∀ x ∈ seg L, HasDerivWithinAt k (slope L k x) (seg L) x
  cont : ContinuousOn (slope L k) (seg L)
  size : ∀ x ∈ seg L, |k x| ≤ B
  slope_size : ∀ x ∈ seg L, |slope L k x| ≤ B

variable {L h B x : ℝ} {ρ p k : ℝ → ℝ}

theorem current_bounds (hL : 0 < L) (hr : ContDiffOn ℝ 2 ρ (seg L))
    (hp : ContDiffOn ℝ 2 p (seg L)) : ∃ B, CurrentBounds L B (current L ρ p) := by
  have hu := uniqueDiffOn_Icc hL
  have hr' : ContDiffOn ℝ 1 ρ (seg L) := hr.of_le (by norm_num)
  have hc : ContDiffOn ℝ 1 (current L ρ p) (seg L) :=
    hr'.mul (hp.derivWithin hu (by norm_num))
  have hd : ContinuousOn (slope L (current L ρ p)) (seg L) :=
    (hc.derivWithin hu (m := 0) (by norm_num)).continuousOn
  obtain ⟨M, hm⟩ := isCompact_Icc.bddAbove_image hc.continuousOn.abs
  obtain ⟨N, hn⟩ := isCompact_Icc.bddAbove_image hd.abs
  exact ⟨max 1 (max M N), zero_lt_one.trans_le (le_max_left _ _),
    fun _ hx => (hc.differentiableOn (by norm_num) _ hx).hasDerivWithinAt, hd,
    fun _ hx => (hm (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun _ hx => (hn (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem CurrentBounds.lip (u : CurrentBounds L B k) (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    |k z.2-k z.1| ≤ B * |z.1-z.2| := by
  rw [abs_sub_comm z.1 z.2]
  exact (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le u.diff u.slope_size hz.1 hz.2

theorem edge_factor (L h : ℝ) : StreamFactor L (edge L h) (edge₁ L h) := by
  refine ⟨fun x _ => ?_, by unfold edge₁; fun_prop, by simp [edge], by simp [edge]⟩
  have hl := (((hasDerivAt_id' x).div_const h).neg.exp).const_sub 1
  have hr := ((((hasDerivAt_id' x).const_sub L).div_const h).neg.exp).const_sub 1
  convert (hl.mul hr).hasDerivWithinAt using 1
  · rfl
  · simp only [edge₁, Pi.neg_apply]
    ring

theorem CurrentBounds.factor (u : CurrentBounds L B k) (h : ℝ) :
    StreamFactor L (amplitude L h k) (amplitude₁ L h k) :=
  (edge_factor L h).mul u.diff u.cont

theorem edge_bounds (hh : 0 < h) (hx : x ∈ seg L) :
    |edge L h x| ≤ 1 ∧ |edge L h x - 1| ≤ stripWeight 1 L h x ∧
    |h * edge₁ L h x| ≤ stripWeight 1 L h x := by
  have ha := exp_pos (-(x/h))
  have hb := exp_pos (-((L-x)/h))
  have hl := exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hx.1 hh.le))
  have hr := exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hx.2) hh.le))
  have hm := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have hu := (mul_le_mul (by linarith : 1-exp (-(x/h)) ≤ 1)
    (by linarith : 1-exp (-((L-x)/h)) ≤ 1) (sub_nonneg.mpr hr) zero_le_one).trans_eq (one_mul _)
  simp only [edge,edge₁,stripWeight,neg_one_mul,mul_div_cancel₀ _ hh.ne']
  refine ⟨by rwa [abs_of_nonneg hm], ?_, abs_sub _ _ |>.trans ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith [mul_nonneg ha.le hb.le]
  rw [abs_of_pos ha, abs_of_pos hb]

theorem edgeLoss_bounds (hh : 0 < h) (hs : h ≤ 1) (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    h ≤ edgeLoss L h z ∧ edgeLoss L h z ≤ 5 := by
  unfold edgeLoss
  constructor
  · linarith [stripWeight_pos 1 L h z.1, stripWeight_pos 1 L h z.2]
  · linarith [stripWeight_le zero_lt_one hh hz.1, stripWeight_le zero_lt_one hh hz.2]

theorem CurrentBounds.coefficients (u : CurrentBounds L B k) (hh : 0 < h)
    (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    let f := amplitude L h k z.1
    let g := edge L h z.2
    let df := h * amplitude₁ L h k z.1
    let dg := h * edge₁ L h z.2
    let t := edgeLoss L h z
    |f*g| ≤ B ∧ |f*g - k z.1| ≤ B*t ∧ |f*dg - df*g| ≤ B*t ∧ |df*dg| ≤ 2*B*t := by
  obtain ⟨hx, hx',hdx⟩ := edge_bounds hh hz.1
  obtain ⟨hy, hy',hdy⟩ := edge_bounds hh hz.2
  have hb := u.pos
  have hk := u.size _ hz.1
  have hl := u.slope_size _ hz.1
  have hs := (stripWeight_pos 1 L h z.1).le
  have ht := (stripWeight_pos 1 L h z.2).le
  have hf : |amplitude L h k z.1| ≤ B := by
    rw [amplitude, abs_mul]
    exact (mul_le_mul hx hk (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hd : |h * amplitude₁ L h k z.1| ≤ B * (stripWeight 1 L h z.1 + h) := by
    rw [amplitude₁, mul_add, ← mul_assoc, mul_left_comm h (edge _ _ _)]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul (edge _ _ _), abs_mul h (slope _ _ _), abs_of_pos hh]
    exact (add_le_add (mul_le_mul hdx hk (abs_nonneg _) hs)
      (mul_le_mul hx (mul_le_mul_of_nonneg_left hl hh.le) (by positivity) zero_le_one)).trans_eq
        (by ring)
  dsimp only
  unfold edgeLoss
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hf hy (abs_nonneg _) hb.le).trans_eq (mul_one _)
  · rw [show amplitude L h k z.1*edge L h z.2-k z.1 =
        amplitude L h k z.1*(edge L h z.2-1)+(edge L h z.1-1)*k z.1 by unfold amplitude; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have hi := mul_le_mul hf hy' (abs_nonneg _) hb.le
    have hj := mul_le_mul hx' hk (abs_nonneg _) hs
    linarith only [hi,hj,mul_nonneg hb.le hh.le]
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul (h * amplitude₁ _ _ _ _)]
    have hi := mul_le_mul hf hdy (abs_nonneg _) hb.le
    have hj := mul_le_mul hd hy (abs_nonneg _) (by positivity)
    linarith only [hi,hj]
  · rw [abs_mul]
    have hi := mul_le_mul hd (hdy.trans (stripWeight_le zero_lt_one hh hz.2))
      (abs_nonneg _) (by positivity)
    linarith only [hi,mul_nonneg hb.le ht]

end SinkhornBoundary
