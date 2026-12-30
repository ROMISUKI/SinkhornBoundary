module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! ## A contraction for continuous Sinkhorn scaling

The averaging step in logarithmic coordinates is nonexpansive. Its **square**
is strictly contractive, even on a noncompact space, provided nearby rows have
a common lower bound on a patch of fixed positive measure. This gives an
alternative to the compactness arguments of §2. The bounds on the box are
removed in `Scaling.lean`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SinkhornBoundary

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {K : X → X → ℝ} {ρ : X → ℝ}

def row (μ : Measure X) (K : X → X → ℝ) (a : X → ℝ) (x : X) : ℝ :=
  ∫ y, K x y * a y ∂μ

/-- A patch can be the entire domain on a compact space, and a moving
unit interval in the Gaussian half-line problem. -/
structure Overlap (μ : Measure X) (K : X → X → ℝ) where
  nonneg : ∀ x y, 0 ≤ K x y
  int : ∀ x, Integrable (K x) μ
  cont : ∀ a : X → ℝ, Continuous a → (∃ A, ∀ y, |a y| ≤ A) → Continuous (row μ K a)
  U : ℝ
  Upos : 0 < U
  upper : ∀ x, ∫ y, K x y ∂μ ≤ U
  P : X → Set X
  meas : ∀ x, MeasurableSet (P x)
  finite : ∀ x, μ (P x) ≠ ∞
  m : ℝ
  mpos : 0 < m
  mass : ∀ x, μ.real (P x) = m
  k : ℝ
  kpos : 0 < k
  lower : ∀ x z, z = x ∨ z ∈ P x → ∀ y ∈ P x, k ≤ K z y

namespace Overlap

variable (p : Overlap μ K) {l u : ℝ} [OpensMeasurableSpace X]

include p in
theorem row_int {f : X → ℝ} {A : ℝ} (hf : Continuous f) (hA : ∀ y, |f y| ≤ A) (x : X) :
    Integrable (fun y => K x y * f y) μ := by
  exact (p.int x).mul_bdd (c := A) hf.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun y => by simpa using hA y))

omit [OpensMeasurableSpace X] in
theorem lower_integral (x : X) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : IntegrableOn g (p.P x) μ)
    (hf0 : ∀ y, 0 ≤ f y) (hle : ∀ y ∈ p.P x, p.k * g y ≤ f y) :
    p.k * (∫ y in p.P x, g y ∂μ) ≤ ∫ y, f y ∂μ := by
  rw [← integral_const_mul]
  exact (setIntegral_mono_on (hg.const_mul _) hf.integrableOn (p.meas x) hle).trans
    (setIntegral_le_integral hf (Filter.Eventually.of_forall hf0))

omit [OpensMeasurableSpace X] in
theorem mass_lower (x : X) : p.k * p.m ≤ ∫ y, K x y ∂μ := by
  have h : IntegrableOn (fun _ => (1 : ℝ)) (p.P x) μ :=
    integrableOn_const (p.finite x)
  simpa [p.mass, setIntegral_const] using p.lower_integral x (p.int x)
    h (p.nonneg x) (fun y hy => by simpa using p.lower x x (.inl rfl) y hy)

include p in
theorem row_pos {a : X → ℝ} {A B : ℝ} (hA : 0 < A) (ha : Continuous a)
    (hlo : ∀ y, A ≤ a y) (hhi : ∀ y, |a y| ≤ B) (x : X) : 0 < row μ K a x := by
  have hp := (mul_pos p.kpos p.mpos).trans_le (p.mass_lower x)
  apply (mul_pos hp hA).trans_le
  rw [← integral_mul_const]
  exact integral_mono ((p.int x).mul_const _) (p.row_int ha hhi x)
    fun y => mul_le_mul_of_nonneg_left (hlo y) (p.nonneg x y)

abbrev Box (X : Type*) [TopologicalSpace X] (l u : ℝ) := X →ᵇ Icc l u

def val (f : Box X l u) (x : X) : ℝ := (f x).val

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem val_cont (f : Box X l u) : Continuous (val f) :=
  continuous_subtype_val.comp f.continuous

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem val_dist {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (y : X) :
    val f y - val g y ≤ D :=
  (le_abs_self _).trans <| by
    rw [← Real.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist y).trans hd

theorem val_int (f : Box X l u) (x : X) :
    IntegrableOn (val f) (p.P x) μ := by
  refine Integrable.mono' (integrableOn_const (p.finite x) :
    IntegrableOn (fun _ => |l| + |u|) (p.P x) μ)
      (val_cont f).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_le]
  have h : l ≤ val f y ∧ val f y ≤ u := (f y).property
  constructor <;> linarith [neg_le_abs l, le_abs_self u, abs_nonneg l, abs_nonneg u]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem exp_bound (f : Box X l u) (y : X) : |exp (val f y)| ≤ exp u := by
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (f y).property.2

def Z (μ : Measure X) (K : X → X → ℝ) (f : Box X l u) : X → ℝ :=
  row μ K (fun y => exp (val f y))

include p in
theorem Z_pos (f : Box X l u) (x : X) : 0 < Z μ K f x :=
  p.row_pos (exp_pos l) (val_cont f).rexp
    (fun y => exp_le_exp.mpr (f y).property.1) (exp_bound f) x

theorem Z_le (f : Box X l u) (x : X) : Z μ K f x ≤ p.U * exp u := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.upper x) (exp_pos u).le)
  rw [← integral_mul_const]
  exact integral_mono (p.row_int (val_cont f).rexp (exp_bound f) x)
    ((p.int x).mul_const _) (fun y => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (f y).property.2) (p.nonneg x y))

private theorem clip_sub {a b d : ℝ} (hd : 0 ≤ d) (hab : a - b ≤ d) (h : l ≤ u) :
    (projIcc l u h a).val - (projIcc l u h b).val ≤ d := by
  change max l (min u a) - max l (min u b) ≤ d
  grind

def step (h : l ≤ u) (hc : Continuous ρ) (hr : ∀ x, 0 < ρ x) (f : Box X l u) :
    Box X l u :=
  let r := fun x => (val f x + log (ρ x) - log (Z μ K f x)) / 2
  let t : C(X, Icc l u) :=
    ⟨fun x => projIcc l u h (r x),
      continuous_projIcc.comp ((((val_cont f).add (hc.log (fun x => (hr x).ne'))).sub
        ((p.cont _ (val_cont f).rexp ⟨_, exp_bound f⟩).log
          (fun x => (p.Z_pos f x).ne'))).div_const 2)⟩
  BoundedContinuousFunction.mkOfBound t (u-l) (by
    intro x y
    change dist (t x).val (t y).val ≤ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(t x).property.1, (t x).property.2,
      (t y).property.1, (t y).property.2])

def slack (f g : Box X l u) (D : ℝ) (x : X) :=
  ∫ y in p.P x, D + (val f y - val g y) ∂μ

omit [OpensMeasurableSpace X] in
theorem slack_nn {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (x : X) :
    0 ≤ p.slack f g D x :=
  integral_nonneg fun y => by dsimp; linarith [val_dist ((dist_comm g f).trans_le hd) y]

theorem slack_add (f g : Box X l u) (D : ℝ) (x : X) :
    p.slack f g D x + p.slack g f D x = p.m * (2*D) := by
  have hD : IntegrableOn (fun _ => D) (p.P x) μ := integrableOn_const (p.finite x)
  unfold slack
  rw [← integral_add (hD.fun_add ((p.val_int f x).fun_sub (p.val_int g x)))
    (hD.fun_add ((p.val_int g x).fun_sub (p.val_int f x)))]
  simp_rw [show ∀ y, D + (val f y - val g y) + (D + (val g y - val f y)) = 2*D
    from fun _ => by ring, setIntegral_const, p.mass, smul_eq_mul]

private theorem exp_gap {a b D : ℝ} (h : b - a ≤ D) (hb : l ≤ b) :
    exp l * (D + (a - b)) ≤ exp D * exp a - exp b := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (D + (a - b))) (exp_pos b).le
  rw [← Real.exp_add, show b + (D + (a - b)) = D+a by ring, Real.exp_add] at he
  apply le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb)
    (show 0 ≤ D+(a-b) by linarith))
  linarith

theorem gap {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (x z : X)
    (hz : z = x ∨ z ∈ p.P x) :
    p.k * (exp l * p.slack f g D x) ≤ exp D * Z μ K f z - Z μ K g z := by
  have h (y : X) := exp_gap (val_dist ((dist_comm g f).trans_le hd) y)
    (show l ≤ val g y from (g y).property.1)
  have hh (y : X) : 0 ≤ exp l * (D+(val f y-val g y)) :=
    mul_nonneg (exp_pos _).le (by linarith [val_dist ((dist_comm g f).trans_le hd) y])
  have hD : IntegrableOn (fun _ => D) (p.P x) μ := integrableOn_const (p.finite x)
  have hi := (p.row_int (val_cont f).rexp (exp_bound f) z).const_mul (exp D)
  have hj := p.row_int (val_cont g).rexp (exp_bound g) z
  unfold Z row slack
  rw [← integral_const_mul (exp l), ← integral_const_mul (exp D), ← integral_sub hi hj]
  refine p.lower_integral x (hi.sub hj)
    ((hD.add ((p.val_int f x).sub (p.val_int g x))).const_mul _) ?_ ?_
  · intro y
    linarith only [mul_nonneg (p.nonneg z y) ((hh y).trans (h y))]
  · intro y hy
    linarith only [mul_le_mul (p.lower x z hz y hy) (h y) (hh y) (p.nonneg z y)]

def rate (l u : ℝ) := min (1 / (2*p.m)) (p.k * exp l / (2 * (exp (u-l) * (p.U * exp u))))

omit [OpensMeasurableSpace X] in
theorem rate_bounds (l u : ℝ) : 0 < p.rate l u ∧ p.rate l u * p.m ≤ 1/2 := by
  have h₁ := p.mpos
  have h₂ := p.kpos
  have h₃ := p.Upos
  unfold rate
  refine ⟨by positivity, ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₁.le)
  field_simp
  exact le_rfl

theorem log_gap {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u-l) (x z : X)
    (hz : z = x ∨ z ∈ p.P x) :
    p.rate l u * p.slack f g D x ≤ (D + (log (Z μ K f z) - log (Z μ K g z))) / 2 := by
  have hf := p.Z_pos f z
  have hg := p.Z_pos g z
  have hA := mul_pos (exp_pos D) hf
  have hU := p.Upos
  have hk := p.kpos
  have hs := p.slack_nn hd x
  have hlog := Real.log_le_sub_one_of_pos (div_pos hg hA)
  rw [Real.log_div hg.ne' hA.ne', Real.log_mul (exp_pos _).ne' hf.ne', Real.log_exp] at hlog
  have htop : exp D * Z μ K f z ≤ exp (u-l) * (p.U * exp u) :=
    mul_le_mul (exp_le_exp.mpr hD) (p.Z_le f z) hf.le (exp_pos _).le
  have hrate : p.rate l u ≤ p.k * exp l / (2 * (exp D * Z μ K f z)) := by
    refine (min_le_right _ _).trans ?_
    gcongr
  have h1 := mul_le_mul_of_nonneg_right hrate hs
  apply h1.trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hlog' : Z μ K g z / (exp D * Z μ K f z) ≥
      log (Z μ K g z) - (D + log (Z μ K f z)) + 1 := by linarith
  rw [ge_iff_le, le_div_iff₀ hA] at hlog'
  linarith only [hlog', p.gap hd x z hz]

variable (h : l ≤ u) (hc : Continuous ρ) (hr : ∀ x, 0 < ρ x)

theorem decrease {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u-l) (x z : X)
    (hz : z = x ∨ z ∈ p.P x) :
    (D - (val f z - val g z)) / 2 ≤
      D - (val (p.step h hc hr f) z - val (p.step h hc hr g) z) ∧
    p.rate l u * p.slack f g D x ≤
      D - (val (p.step h hc hr f) z - val (p.step h hc hr g) z) := by
  have h₁ := p.log_gap hd hD x z hz
  have h₂ := p.log_gap ((dist_comm g f).trans_le hd) hD x z hz
  have hs := mul_nonneg (p.rate_bounds l u).1.le (p.slack_nn ((dist_comm g f).trans_le hd) x)
  have ht := mul_nonneg (p.rate_bounds l u).1.le (p.slack_nn hd x)
  have hz₁ := val_dist ((dist_comm g f).trans_le hd) z
  have hz₂ := val_dist hd z
  constructor <;> rw [le_sub_comm] <;> refine clip_sub ?_ ?_ h <;> linarith

theorem step_le {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u-l) :
    dist (p.step h hc hr f) (p.step h hc hr g) ≤ D := by
  have H {a b : Box X l u} (hab : dist a b ≤ D) (x : X) :
      val (p.step h hc hr a) x - val (p.step h hc hr b) x ≤ D := by
    linarith only [(p.decrease h hc hr hab hD x x (.inl rfl)).1, val_dist hab x]
  refine (BoundedContinuousFunction.dist_le (dist_nonneg.trans hd)).mpr fun x => ?_
  change dist (val _ x) (val _ x) ≤ D
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [H ((dist_comm g f).trans_le hd) x], H hd x⟩

theorem two_step {f g : Box X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u-l) (x : X) :
    val (p.step h hc hr (p.step h hc hr f)) x - val (p.step h hc hr (p.step h hc hr g)) x ≤
      (1 - (p.rate l u * p.m)^2) * D := by
  let F := p.step h hc hr f
  let G := p.step h hc hr g
  let r := p.rate l u
  have hrp : 0 < r := (p.rate_bounds l u).1
  have h₁ : r * p.slack f g D x ≤ D - (val F x - val G x) := by
    exact (p.decrease h hc hr hd hD x x (.inl rfl)).2
  have h₂ : p.m * (r * p.slack g f D x) ≤ p.slack F G D x := by
    have hD' : IntegrableOn (fun _ => D) (p.P x) μ := integrableOn_const (p.finite x)
    have he : p.m * (r * p.slack g f D x) =
        ∫ _ in p.P x, r * p.slack g f D x ∂μ := by rw [setIntegral_const, p.mass, smul_eq_mul]
    rw [he]
    refine setIntegral_mono_on (integrableOn_const (p.finite x))
      (hD'.add ((p.val_int F x).sub (p.val_int G x))) (p.meas x) ?_
    intro z hz
    have hd' := (dist_comm g f).trans_le hd
    dsimp [r, F, G]
    linarith only [(p.decrease h hc hr hd' hD x z (.inr hz)).2]
  have h₃ := p.decrease h hc hr (p.step_le h hc hr hd hD) hD x x (.inl rfl)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hrp.le
  have h₅ := mul_le_mul_of_nonneg_right (p.rate_bounds l u).2
    (mul_nonneg hrp.le (p.slack_nn hd x))
  have h₆ := congrArg (fun a => r^2 * p.m * a) (p.slack_add f g D x)
  dsimp [r, F, G] at h₁ h₄ h₅ h₆
  linarith only [h₁, h₃.1, h₃.2, h₄, h₅, h₆]

theorem contracting :
    ∃ c : ℝ≥0, ContractingWith c (p.step h hc hr)^[2] := by
  have hr₀ := mul_pos (p.rate_bounds l u).1 p.mpos
  have hr₁ := (p.rate_bounds l u).2
  have h₀ : 0 ≤ 1 - (p.rate l u * p.m)^2 := by nlinarith
  refine ⟨⟨_, h₀⟩, NNReal.coe_lt_one.mp ?_, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  · change 1 - (p.rate l u * p.m)^2 < 1
    exact sub_lt_self _ (sq_pos_of_pos hr₀)
  · have hD : dist f g ≤ u-l := by
      refine (BoundedContinuousFunction.dist_le (sub_nonneg.mpr h)).mpr fun x => ?_
      change dist (f x).val (g x).val ≤ _
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(f x).property.1, (f x).property.2,
        (g x).property.1, (g x).property.2]
    apply (BoundedContinuousFunction.dist_le (mul_nonneg h₀ dist_nonneg)).mpr
    intro x
    change dist (val (p.step h hc hr (p.step h hc hr f)) x)
      (val (p.step h hc hr (p.step h hc hr g)) x) ≤ _
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [p.two_step h hc hr (dist_comm g f).le hD x],
      p.two_step h hc hr le_rfl hD x⟩

end Overlap
end SinkhornBoundary
