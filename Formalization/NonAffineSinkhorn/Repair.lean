module

public import Formalization.NonAffineSinkhorn.Plans
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A local symmetric marginal repair. Its estimates involve the reference
kernel on the support of the one-step and two-step averaging kernels only. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Function

namespace NonAffineSinkhorn

theorem compact_int {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Repair

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k P : X → X → ℝ} {e : X → ℝ}

def mix (μ : Measure X) (k : X → X → ℝ) (e : X → ℝ) (x y : X) :=
  ∫ z, e z * k z x * k z y ∂μ

def fixRow (μ : Measure X) (k : X → X → ℝ) (e : X → ℝ) (x y : X) :=
  e x * k x y + e y * k y x - mix μ k e x y

structure Average (μ : Measure X) (k : X → X → ℝ) : Prop where
  cont : Continuous (uncurry k)
  nonneg : ∀ x y, 0 ≤ k x y
  row : ∀ x, (∫ y, k x y ∂μ) = 1

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem fixRow_symm (μ : Measure X) (k : X → X → ℝ) (e : X → ℝ) (x y : X) :
    fixRow μ k e y x = fixRow μ k e x y := by
  unfold fixRow mix
  simp_rw [fun z => mul_right_comm (e z) (k z y) (k z x)]
  rw [add_comm]

namespace Average
variable (a : Average μ k)

include a

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem eval {Y : Type*} [TopologicalSpace Y] {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y => k (f y) (g y)) :=
  a.cont.comp (hf.prodMk hg)

theorem mix_cont (he : Continuous e) : Continuous (uncurry (mix μ k e)) := by
  have c : Continuous (uncurry (fun (p : X × X) (z : X) => e z * k z p.1 * k z p.2)) :=
    ((he.comp continuous_snd).mul (a.eval continuous_snd
      (continuous_fst.comp continuous_fst))).mul
        (a.eval continuous_snd (continuous_snd.comp continuous_fst))
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (μ := μ) isCompact_univ c.continuousOn (by simp))

theorem cont_fix (he : Continuous e) : Continuous (uncurry (fixRow μ k e)) :=
  (((he.comp continuous_fst).mul a.cont).add
    ((he.comp continuous_snd).mul (a.eval continuous_snd continuous_fst))).sub (a.mix_cont he)

theorem mix_row [SecondCountableTopology X] (he : Continuous e) (x : X) :
    (∫ y, mix μ k e x y ∂μ) = ∫ z, e z * k z x ∂μ := by
  unfold mix
  have h : Integrable (uncurry (fun y z => e z * k z x * k z y)) (μ.prod μ) :=
    compact_int (((he.comp continuous_snd).mul (a.eval continuous_snd continuous_const)).mul
      (a.eval continuous_snd continuous_fst))
  rw [integral_integral_swap h]
  simp_rw [integral_const_mul, a.row, mul_one]

theorem exact_row [SecondCountableTopology X] (he : Continuous e) (x : X) :
    (∫ y, fixRow μ k e x y ∂μ) = e x := by
  have h₁ : Integrable (fun y => e x * k x y) μ :=
    compact_int (continuous_const.mul (a.eval continuous_const continuous_id))
  have h₂ : Integrable (fun y => e y * k y x) μ :=
    compact_int (he.mul (a.eval continuous_id continuous_const))
  have h₃ : Integrable (mix μ k e x) μ :=
    compact_int ((a.mix_cont he).comp (continuous_const.prodMk continuous_id))
  unfold fixRow
  erw [integral_sub (h₁.add h₂) h₃, integral_add h₁ h₂, a.mix_row he, integral_const_mul,
    a.row, mul_one, add_sub_cancel_right]

theorem mix_int (he : Continuous e) (x y : X) :
    Integrable (fun z => e z * k z x * k z y) μ :=
  compact_int ((he.mul (a.eval continuous_id continuous_const)).mul
    (a.eval continuous_id continuous_const))

theorem mix_mono {f : X → ℝ} (he : Continuous e) (hf : Continuous f)
    (h : ∀ x, e x ≤ f x) (x y : X) : mix μ k e x y ≤ mix μ k f x y :=
  integral_mono (a.mix_int he x y) (a.mix_int hf x y) fun z =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h z) (a.nonneg z x)) (a.nonneg z y)

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
  [IsFiniteMeasure μ] a in
theorem mix_const (t : ℝ) (x y : X) :
    mix μ k (fun _ => t) x y = t * mix μ k (fun _ => 1) x y := by
  unfold mix
  simp_rw [one_mul, mul_assoc, integral_const_mul]

theorem uniform_bound (he : Continuous e) {A : ℝ} (hA : ∀ z, |e z| ≤ A) (x y : X) :
    |fixRow μ k e x y| ≤ A * (k x y + k y x + mix μ k (fun _ => 1) x y) := by
  have h₁ := a.mix_mono he (continuous_const (y := A))
    (fun z => (le_abs_self _).trans (hA z)) x y
  have h₂ := a.mix_mono (continuous_const (y := -A)) he
    (fun z => (abs_le.mp (hA z)).1) x y
  rw [mix_const] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp (hA x)).1 (a.nonneg x y)
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp (hA y)).1 (a.nonneg y x)
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp (hA x)).2 (a.nonneg x y)
  have h₆ := mul_le_mul_of_nonneg_right (abs_le.mp (hA y)).2 (a.nonneg y x)
  unfold fixRow
  rw [abs_le]
  constructor <;> linarith

theorem mix_square (he : Continuous e) (x y : X) (t : ℝ) :
    -2*t * mix μ k e x y ≤ mix μ k (fun z => (e z)^2) x y +
      t^2 * mix μ k (fun _ => 1) x y := by
  unfold mix
  have he₂ : Continuous (fun z => (e z)^2) := he.pow 2
  have h₁ := a.mix_int (continuous_const (y := (1:ℝ))) x y
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (a.mix_int he₂ x y) (h₁.const_mul (t^2))]
  refine integral_mono ((a.mix_int he x y).const_mul _)
    ((a.mix_int he₂ x y).add (h₁.const_mul (t^2))) ?_
  intro z
  change -2*t * (e z * k z x * k z y) ≤ e z ^ 2 * k z x * k z y + t^2 * (1*k z x*k z y)
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg (e z + t)) (a.nonneg z x)) (a.nonneg z y)]

def envelope (μ : Measure X) (k : X → X → ℝ) (e : X → ℝ) (x y : X) :=
  (e x)^2 * k x y + (e y)^2 * k y x + mix μ k (fun z => (e z)^2) x y

theorem quadratic (he : Continuous e) (x y : X) (t : ℝ) :
    2*t*fixRow μ k e x y ≤ envelope μ k e x y +
      t^2 * (k x y + k y x + mix μ k (fun _ => 1) x y) := by
  unfold fixRow envelope
  linarith only [a.mix_square he x y t,
    mul_nonneg (sq_nonneg (e x - t)) (a.nonneg x y),
    mul_nonneg (sq_nonneg (e y - t)) (a.nonneg y x)]

theorem relative_square (he : Continuous e) {D : ℝ} (hD : 0 < D) {x y : X}
    (hp : 0 < P x y) (hd : k x y + k y x + mix μ k (fun _ => 1) x y ≤ D * P x y) :
    (fixRow μ k e x y)^2 / P x y ≤ D * envelope μ k e x y := by
  let t := fixRow μ k e x y / (D * P x y)
  have h := (a.quadratic he x y t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (sq_nonneg t)))
  dsimp [t] at h
  field_simp at h ⊢
  linarith only [h]

theorem envelope_cont (he : Continuous e) : Continuous (uncurry (envelope μ k e)) :=
  ((((he.comp continuous_fst).pow 2).mul a.cont).add
    (((he.comp continuous_snd).pow 2).mul (a.eval continuous_snd continuous_fst))).add
      (a.mix_cont (he.pow 2))

theorem envelope_mass [SecondCountableTopology X] (he : Continuous e) :
    (∫ p, envelope μ k e p.1 p.2 ∂μ.prod μ) = 3 * ∫ x, (e x)^2 ∂μ := by
  have i : Integrable (fun p : X × X => (e p.1)^2 * k p.1 p.2) (μ.prod μ) :=
    compact_int (((he.comp continuous_fst).pow 2).mul a.cont)
  have j : Integrable (fun p : X × X => (e p.2)^2 * k p.2 p.1) (μ.prod μ) :=
    compact_int (((he.comp continuous_snd).pow 2).mul (a.eval continuous_snd continuous_fst))
  have l : Integrable (fun p : X × X => mix μ k (fun z => (e z)^2) p.1 p.2) (μ.prod μ) :=
    compact_int (a.mix_cont (he.pow 2))
  unfold envelope
  erw [integral_add (i.add j) l, integral_add i j, integral_prod _ i,
    integral_prod_symm _ j, integral_prod _ l]
  have he₂ : Continuous (fun z => (e z)^2) := he.pow 2
  simp_rw [a.mix_row he₂]
  rw [integral_integral_swap (f := fun x y => (e y)^2 * k y x) j]
  simp_rw [integral_const_mul, a.row, mul_one]
  ring

theorem energy [SecondCountableTopology X] (he : Continuous e)
    (hP : Continuous (uncurry P)) (hp : ∀ x y, 0 < P x y)
    {D : ℝ} (hD : 0 < D)
    (hd : ∀ x y, k x y + k y x + mix μ k (fun _ => 1) x y ≤ D * P x y) :
    (∫ p, (fixRow μ k e p.1 p.2)^2 / P p.1 p.2 ∂μ.prod μ) ≤
      3*D * ∫ x, (e x)^2 ∂μ := by
  have h₁ : Integrable (fun p : X × X => (fixRow μ k e p.1 p.2)^2 / P p.1 p.2) (μ.prod μ) :=
    compact_int (((a.cont_fix he).pow 2).div hP fun p => (hp _ _).ne')
  have h₂ : Integrable (fun p : X × X => envelope μ k e p.1 p.2) (μ.prod μ) :=
    compact_int (a.envelope_cont he)
  apply (integral_mono h₁ (h₂.const_mul D) (fun p =>
    a.relative_square he hD (hp p.1 p.2) (hd _ _))).trans_eq
  rw [integral_const_mul, a.envelope_mass he]
  ring

end Average
end Repair
end NonAffineSinkhorn
