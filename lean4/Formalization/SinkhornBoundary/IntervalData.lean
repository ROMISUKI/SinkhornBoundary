module

public import Formalization.SinkhornBoundary.Value
public import Formalization.SinkhornBoundary.TwoEnds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! ## Interval regularity and endpoint coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal

namespace SinkhornBoundary

abbrev seg (L : ℝ) := Icc 0 L
abbrev dx (L : ℝ) := (volume : Measure ℝ).restrict (seg L)
def slope (L : ℝ) (f : ℝ → ℝ) := derivWithin f (seg L)
def root (ρ : ℝ → ℝ) (x : ℝ) := √(ρ x)
def trial (m ρ : ℝ → ℝ) (L h x : ℝ) := root ρ x * layer m L h x
def fisher (L : ℝ) (ρ : ℝ → ℝ) := ∫ x, (slope L ρ x)^2 / ρ x ∂dx L

structure SmoothBounds (L : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop where
  pos : 0 < A
  cont : ContinuousOn f (seg L)
  slope_cont : ContinuousOn (slope L f) (seg L)
  size : ∀ x ∈ seg L, |f x| ≤ A
  slope_size : ∀ x ∈ seg L, |slope L f x| ≤ A
  lip : ∀ x ∈ seg L, ∀ y ∈ seg L, |f y-f x| ≤ A * |y-x|
  taylor : ∀ x ∈ seg L, ∀ y ∈ seg L,
    |f y-f x - slope L f x*(y-x)| ≤ A * (y-x)^2

variable {L A h x : ℝ} {f ρ m : ℝ → ℝ}

theorem smooth_bounds (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (seg L)) :
    ∃ A, SmoothBounds L f A := by
  have hs := uniqueDiffOn_Icc hL
  have hd : ContDiffOn ℝ 1 (slope L f) (seg L) :=
    hf.derivWithin hs (by norm_num)
  obtain ⟨K, hk⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  obtain ⟨M, hm⟩ := isCompact_Icc.bddAbove_image hf.continuousOn.abs
  obtain ⟨N, hn⟩ := isCompact_Icc.bddAbove_image hd.continuousOn.abs
  let A := max (max 1 (K:ℝ)) (max M N)
  have ha : 0 < A := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have haK : (K:ℝ) ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ (x : ℝ) (hx : x ∈ seg L) : |f x| ≤ A :=
    (hm (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ (x : ℝ) (hx : x ∈ seg L) : |slope L f x| ≤ A :=
    (hn (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ (x : ℝ) (hx : x ∈ seg L) : HasDerivWithinAt f (slope L f x) (seg L) x :=
    (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  refine ⟨A, ha, hf.continuousOn, hd.continuousOn, h₁, h₂, ?_, ?_⟩
  · intro x hx y hy
    exact (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le h₃ h₂ hx hy
  intro x hx y hy
  have hi := uIcc_subset_Icc hx hy
  let g := fun z => f z - slope L f x * z
  have hg (z : ℝ) (hz : z ∈ uIcc x y) :
      HasDerivWithinAt g (slope L f z - slope L f x) (uIcc x y) z := by
    have hlin := (hasDerivAt_id' z).const_mul (slope L f x)
    rw [mul_one] at hlin
    exact ((h₃ _ (hi hz)).mono hi).sub hlin.hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ uIcc x y) :
      ‖slope L f z - slope L f x‖ ≤ A * |y-x| := by
    rw [← dist_eq_norm]
    apply (hk.dist_le_mul _ (hi hz) _ hx).trans
    have hdist := Real.dist_le_of_mem_uIcc hz left_mem_uIcc
    rw [dist_comm x y, Real.dist_eq y x] at hdist
    exact mul_le_mul haK hdist dist_nonneg ha.le
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at he
  convert he using 2
  unfold g
  ring

theorem SmoothBounds.taylor_square (p : SmoothBounds L f A) {x y : ℝ}
    (hx : x ∈ seg L) (hy : y ∈ seg L) :
    |(f y-f x)^2 - slope L f x ^ 2 * (y-x)^2| ≤ 2*A^2 * |y-x|^3 := by
  rw [← mul_pow, sq_sub_sq, abs_mul]
  have h₁ := p.taylor x hx y hy
  have h₂ : |f y-f x + slope L f x*(y-x)| ≤ 2*A*|y-x| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [p.lip x hx y hy,
      mul_le_mul_of_nonneg_right (p.slope_size x hx) (abs_nonneg (y-x))]
  have hp := p.pos
  rw [← sq_abs (y-x)] at h₁
  exact (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem root_cont (hp : Density volume (seg L) ρ) : ContinuousOn (root ρ) (seg L) :=
  hp.cont.sqrt

theorem root_pos (hp : Density volume (seg L) ρ) (hx : x ∈ seg L) : 0 < root ρ x :=
  Real.sqrt_pos.mpr (hp.pos _ hx)

theorem root_sq (hp : Density volume (seg L) ρ) (hx : x ∈ seg L) : root ρ x ^ 2 = ρ x :=
  Real.sq_sqrt (hp.pos _ hx).le

theorem root_smooth (hp : Density volume (seg L) ρ) (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ContDiffOn ℝ 2 (root ρ) (seg L) := hf.sqrt fun x hx => (hp.pos x hx).ne'

theorem fisher_root (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    fisher L ρ = 4 * ∫ x, (slope L (root ρ) x)^2 ∂dx L := by
  rw [fisher, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hr := (root_smooth hp hf).differentiableOn (by norm_num) x hx
  have hd := (hr.hasDerivWithinAt.pow 2).congr
    (fun y hy => (root_sq hp hy).symm) (root_sq hp hx).symm
  have he := hd.derivWithin (uniqueDiffOn_Icc hL x hx)
  change (derivWithin ρ (seg L) x)^2 / ρ x = 4 * (derivWithin (root ρ) (seg L) x)^2
  rw [he]
  norm_num
  have hx₀ := hp.pos x hx
  rw [div_eq_iff hx₀.ne']
  linear_combination 4 * (derivWithin (root ρ) (seg L) x)^2 * root_sq hp hx

theorem layer_cont (hm : IsProfile m) (hh : 0 < h) :
    ContinuousOn (layer m L h) (seg L) := by
  have hl : ContinuousOn (fun x => m (x/h)) (seg L) :=
    hm.cont.comp (by fun_prop) (fun _ hx => div_nonneg hx.1 hh.le)
  exact hl.mul (hm.cont.comp (f := fun x => (L-x)/h) (by fun_prop)
    (fun _ hx => div_nonneg (sub_nonneg.mpr hx.2) hh.le))

theorem layer_pos (hm : IsProfile m) (hh : 0 < h) (hx : x ∈ seg L) :
    0 < layer m L h x :=
  mul_pos (hm.pos _ (div_nonneg hx.1 hh.le)) (hm.pos _ (div_nonneg (sub_nonneg.mpr hx.2) hh.le))

theorem trial_cont (hm : IsProfile m) (hp : Density volume (seg L) ρ) (hh : 0 < h) :
    ContinuousOn (trial m ρ L h) (seg L) :=
  (root_cont hp).mul (layer_cont hm hh)

theorem trial_pos (hm : IsProfile m) (hp : Density volume (seg L) ρ) (hh : 0 < h)
    (hx : x ∈ seg L) : 0 < trial m ρ L h x :=
  mul_pos (root_pos hp hx) (layer_pos hm hh hx)

theorem J_compact (hm : IsProfile m) (hh : 0 < h) : CompactKernel (seg L) (J m L h) := by
  have hl := layer_cont (L := L) hm hh
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => layer m L h z.1) (seg L ×ˢ seg L) :=
    hl.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  refine ⟨isCompact_Icc, (h₁.mul (gaussian_cont _).continuousOn).mul
    (hl.comp continuous_snd.continuousOn fun _ hz => hz.2), ?_, ?_⟩
  · intro x hx y hy
    exact (mul_pos (mul_pos (layer_pos hm hh hx) (gaussian_pos hh x y)) (layer_pos hm hh hy)).le
  · intro x _ y _
    unfold J
    rw [gaussian_symm h x y]
    ring

end SinkhornBoundary
