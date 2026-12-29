module

public import Formalization.SinkhornBoundary.Geometry

/-! ## Positivity and moments of the oriented triangle integral -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Interval ENNReal

namespace SinkhornBoundary

structure TriInt (z w : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  inner : ∀ a ∈ uIcc w z, IntervalIntegrable (F a) volume w a
  outer : IntervalIntegrable (fun a => ∫ b in w..a, F a b) volume w z

variable {z w L A : ℝ} {F G' : ℝ → ℝ → ℝ} {p x y : ℝ → ℝ}

theorem triangle_inner_pow (w a : ℝ) (n : ℕ) :
    ∫ b in w..a, (a-b)^n = (a-w)^(n+1)/((n:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => t^n) a, sub_self, integral_pow]
  simp

theorem triangle_pow (w z : ℝ) (n : ℕ) :
    triangle (fun a b => (a-b)^n) z w =
      2 * ((z-w)^(n+2)/((n:ℝ)+2)/((n:ℝ)+1)) := by
  unfold triangle
  simp_rw [triangle_inner_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
    (fun t => t^(n+1)) w, sub_self, integral_pow]
  simp
  ring

theorem triangle_const (z w k : ℝ) : triangle (fun _ _ => k) z w = k * (z-w)^2 := by
  have he := triangle_pow w z 0
  norm_num at he
  have h : triangle (fun _ _ => k) z w = k * triangle (fun _ _ => 1) z w := by
    unfold triangle
    rw [mul_left_comm k, ← intervalIntegral.integral_const_mul k]
    simp_rw [← intervalIntegral.integral_const_mul k, mul_one]
  rw [h]
  linarith only [congrArg (fun r : ℝ => k*r) he]

namespace TriInt

theorem power (z w : ℝ) (n : ℕ) : TriInt z w (fun a b => (a-b)^n) := by
  refine ⟨fun a _ => Continuous.intervalIntegrable (by fun_prop) _ _, ?_⟩
  simp_rw [triangle_inner_pow]
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem const (z w k : ℝ) : TriInt z w (fun _ _ => k) := by
  refine ⟨fun a _ => intervalIntegrable_const, ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem angle (hp : ContinuousOn p (seg L)) (hz : z ∈ seg L) (hw : w ∈ seg L) :
    TriInt z w (fun a b => exp (p a-p b)) :=
  ⟨fun _ ha => seg_interval (continuousOn_const.sub hp).rexp hw (uIcc_subset_Icc hw hz ha),
    seg_interval (angle_cont hp hw) hw hz⟩

variable (hf : TriInt z w F) (hg : TriInt z w G')

include hf

theorem scale (k : ℝ) : TriInt z w (fun a b => k*F a b) := by
  refine ⟨fun a ha => (hf.inner a ha).const_mul _, ?_⟩
  simp_rw [intervalIntegral.integral_const_mul]
  exact hf.outer.const_mul _

omit hf in
theorem integral_scale (k : ℝ) : triangle (fun a b => k*F a b) z w = k*triangle F z w := by
  unfold triangle
  simp_rw [intervalIntegral.integral_const_mul]
  ring

omit hf in
theorem nonneg (h : ∀ a ∈ uIcc w z, ∀ b ∈ uIcc w z, 0 ≤ F a b) : 0 ≤ triangle F z w := by
  unfold triangle
  apply mul_nonneg (by norm_num)
  rcases le_total w z with hz | hz
  · rw [uIcc_of_le hz] at h
    exact intervalIntegral.integral_nonneg hz (fun a ha =>
      intervalIntegral.integral_nonneg ha.1 (fun b hb => h _ ha _ ⟨hb.1, hb.2.trans ha.2⟩))
  · rw [uIcc_of_ge hz] at h
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hz
    intro a ha
    rw [intervalIntegral.integral_symm, neg_neg]
    exact intervalIntegral.integral_nonneg ha.2 (fun b hb => h _ ha _ ⟨ha.1.trans hb.1, hb.2⟩)

include hg

theorem sub : TriInt z w (fun a b => F a b - G' a b) := by
  refine ⟨fun a ha => (hf.inner a ha).sub (hg.inner a ha), ?_⟩
  apply (hf.outer.sub hg.outer).congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with a ha
  have ht := uIoc_subset_uIcc ha
  exact (intervalIntegral.integral_sub (hf.inner _ ht) (hg.inner _ ht)).symm

theorem integral_sub : triangle (fun a b => F a b - G' a b) z w =
    triangle F z w - triangle G' z w := by
  unfold triangle
  rw [← mul_sub, ← intervalIntegral.integral_sub hf.outer hg.outer]
  congr 1
  exact intervalIntegral.integral_congr fun a ha =>
    intervalIntegral.integral_sub (hf.inner a ha) (hg.inner a ha)

theorem mono (h : ∀ a ∈ uIcc w z, ∀ b ∈ uIcc w z, F a b ≤ G' a b) :
    triangle F z w ≤ triangle G' z w := by
  rw [← sub_nonneg, ← hg.integral_sub hf]
  exact nonneg fun a ha b hb => sub_nonneg.mpr (h a ha b hb)

theorem error (h : ∀ a ∈ uIcc w z, ∀ b ∈ uIcc w z, |F a b - G' a b| ≤ A) :
    |triangle F z w - triangle G' z w| ≤ A*(z-w)^2 := by
  have hu := (hf.sub hg).mono (const z w A) (fun a ha b hb => (abs_le.mp (h a ha b hb)).2)
  have hl := (const z w (-A)).mono (hf.sub hg) (fun a ha b hb => (abs_le.mp (h a ha b hb)).1)
  rw [hf.integral_sub hg, triangle_const] at hu hl
  rw [neg_mul] at hl
  exact abs_le.mpr ⟨hl, hu⟩

end TriInt

theorem oriented_bounds (hp : ContinuousOn p (seg L)) (hb : ∀ a ∈ seg L, |p a| ≤ A)
    (hz : z ∈ seg L) (hw : w ∈ seg L) :
    exp (-(2*A))*(z-w)^2 ≤ oriented p (z,w) ∧ oriented p (z,w) ≤ exp (2*A)*(z-w)^2 := by
  have hi := uIcc_subset_Icc hw hz
  have he := TriInt.angle hp hz hw
  unfold oriented
  dsimp only
  rw [← triangle_const, ← triangle_const]
  constructor
  · apply (TriInt.const _ _ _).mono he
    intro a ha b hb'
    apply exp_le_exp.mpr
    linarith [(abs_le.mp (hb _ (hi ha))).1, (abs_le.mp (hb _ (hi hb'))).2]
  · apply he.mono (TriInt.const _ _ _)
    intro a ha b hb'
    apply exp_le_exp.mpr
    linarith [(abs_le.mp (hb _ (hi ha))).2, (abs_le.mp (hb _ (hi hb'))).1]

theorem oriented_nonneg (p : ℝ → ℝ) (z : ℝ × ℝ) :
    0 ≤ oriented p z := TriInt.nonneg fun _ _ _ _ => (exp_pos _).le

theorem Aligned.reduction (e : Aligned L p x y) {μ σ τ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ seg L) (hx : Reversible μ σ x) (hy : Reversible μ τ y) :
    wassersteinSq σ τ = ENNReal.ofReal (∫ z, (x z-y z)^2 ∂μ) ∧
    ∀ ε : ℝ, entropicCost ε σ τ = wassersteinSq σ τ + transportCost ε (oriented p) μ μ := by
  have h := (continuousOn_const (c := (2:ℝ))).mul e.potential_cont
  apply hx.reduction hy isCompact_Icc hμ e.continuous (fun z _ => oriented_nonneg p z)
    (fun z _ => triangle_zero p z)
    (u := fun z => x z^2 - 2*potential p y z)
    (v := fun z => y z^2 - 2*x z*y z + 2*potential p y z)
    ((e.x_cont.pow 2).sub h)
    (((e.y_cont.pow 2).sub ((continuousOn_const.mul e.x_cont).mul e.y_cont)).add h)
  intro z hz w hw
  rw [e.formula hz hw]
  ring

end SinkhornBoundary
