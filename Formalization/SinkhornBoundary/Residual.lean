module

public import Formalization.SinkhornBoundary.Trial
public import Formalization.SinkhornBoundary.PositiveKernel

/-! ## Integrated trial stability, with explicit constants

Use `q` for the lower bound on `ρ/(ab)` and `A,B` for the common box
of the exact and trial scalings. The squared estimates avoid a choice of
real or extended-real norm conventions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

private theorem log_diff_le {x y A : ℝ} (hA : 0 < A) (hx : A ≤ x) (hy : A ≤ y) :
    |log y - log x| ≤ |y-x|/A := by
  have h {u v : ℝ} (hu : A ≤ u) (hv : A ≤ v) : log v - log u ≤ |v-u|/A := by
    have hu₀ := hA.trans_le hu
    have hv₀ := hA.trans_le hv
    rw [← log_div hv₀.ne' hu₀.ne']
    apply (log_le_sub_one_of_pos (div_pos hv₀ hu₀)).trans
    rw [div_sub_one hu₀.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hu₀.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hA hu)
  rw [abs_le]
  have hl := h hy hx
  rw [abs_sub_comm x y] at hl
  exact ⟨by linarith, h hx hy⟩

private theorem gain_point {x y A B : ℝ} (hA : 0 < A) (hx : A ≤ x)
    (hy : A ≤ y) (hy' : y ≤ B) (R : ℝ) :
    y*R*(log y-log x) ≤ B/A * (|y-x| * |R|) := by
  have hp := hA.trans_le hy
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_of_pos hp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hy' (abs_nonneg R))
    (log_diff_le hA hx hy) (abs_nonneg _) (mul_nonneg (hp.le.trans hy') (abs_nonneg _))).trans
  exact le_of_eq (by ring)

private theorem residual_point {a b ρ Kb Ka q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a*Ka = ρ) (hq : q*a*b ≤ ρ) :
    (b-a)*(Kb-Ka) + q*(b-a)^2 ≤ (b-a)*(Kb-ρ/b) := by
  have h : q ≤ ρ/(a*b) := (le_div_iff₀ (mul_pos ha hb)).mpr (by linarith)
  have h₁ : (b-a)*(Kb-Ka) + ρ/(a*b)*(b-a)^2 = (b-a)*(Kb-ρ/b) := by
    rw [← he]
    field_simp
    ring
  rw [← h₁]
  gcongr

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {S : Set X} {K : X → X → ℝ} {a b ρ : X → ℝ}
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {A B q : ℝ}

namespace CompactKernel

variable (p : CompactKernel S K)
include p

theorem trial_L1 (hr : ContinuousOn ρ S) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hA : 0 < A) (ha' : ∀ x ∈ S, A ≤ a x ∧ a x ≤ B)
    (hb' : ∀ x ∈ S, A ≤ b x ∧ b x ≤ B)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    0 ≤ trialGain (μ.restrict S) K ρ a b ∧ trialGain (μ.restrict S) K ρ a b ≤
      2 * (B/A * B) * ∫ x in S, |residual (μ.restrict S) K ρ b x| ∂μ := by
  have ha₀ (x) (hx : x ∈ S) := hA.trans_le (ha' x hx).1
  have hb₀ (x) (hx : x ∈ S) := hA.trans_le (hb' x hx).1
  have hg := p.gain_bounds hr ha hb ha₀ hb₀ he
  refine ⟨hg.1, hg.2.trans ?_⟩
  have hc := p.residual_cont μ hr hb hb₀
  have hl := (hb.log (fun x hx => (hb₀ x hx).ne')).sub (ha.log (fun x hx => (ha₀ x hx).ne'))
  rw [mul_assoc 2, ← integral_const_mul (B/A*B)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine setIntegral_mono_on (((hb.mul hc).mul hl).integrableOn_compact p.compact)
    ((hc.abs.integrableOn_compact p.compact).const_mul _) p.meas ?_
  intro x hx
  apply (gain_point hA (ha' x hx).1 (hb' x hx).1 (hb' x hx).2 _).trans
  have hd : |b x - a x| ≤ B := by
    rw [abs_le]; constructor <;> linarith [(ha' x hx).1, (ha' x hx).2,
      (hb' x hx).1, (hb' x hx).2]
  have hB := (abs_nonneg _).trans hd
  rw [mul_assoc (B/A) B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (by positivity)

omit [SecondCountableTopology X] in
theorem coercive (hK : PositiveKernel (μ.restrict S) K)
    (hr : ContinuousOn ρ S) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ha₀ : ∀ x ∈ S, 0 < a x) (hb₀ : ∀ x ∈ S, 0 < b x)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x)
    (hq : ∀ x ∈ S, q * a x * b x ≤ ρ x) :
    q * (∫ x in S, (b x-a x)^2 ∂μ) ≤
      ∫ x in S, |b x-a x| * |residual (μ.restrict S) K ρ b x| ∂μ := by
  let d := fun x => b x-a x
  have hd : ContinuousOn d S := hb.sub ha
  have hR := p.residual_cont μ hr hb hb₀
  have hi : IntegrableOn (fun x => d x * row (μ.restrict S) K d x) S μ :=
    (hd.mul (p.row_cont μ hd)).integrableOn_compact p.compact
  have hj : IntegrableOn (fun x => q * d x^2) S μ :=
    ((hd.pow 2).integrableOn_compact p.compact).const_mul _
  apply le_trans (le_add_of_nonneg_left (hK d (hd.integrableOn_compact p.compact)))
  rw [← integral_const_mul, ← integral_add hi hj]
  refine setIntegral_mono_on (hi.fun_add hj) ((hd.abs.mul hR.abs).integrableOn_compact p.compact)
    p.meas ?_
  intro x hx
  have he' : row (μ.restrict S) K d x =
      row (μ.restrict S) K b x - row (μ.restrict S) K a x := by
    unfold row d
    simp_rw [mul_sub]
    rw [integral_sub (p.row_mul_int hb hx) (p.row_mul_int ha hx)]
  rw [he', ← abs_mul]
  exact (residual_point (ha₀ x hx) (hb₀ x hx) (he x hx) (hq x hx)).trans (le_abs_self _)

theorem trial_L2 (hK : PositiveKernel (μ.restrict S) K)
    (hr : ContinuousOn ρ S) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hA : 0 < A) (ha' : ∀ x ∈ S, A ≤ a x ∧ a x ≤ B)
    (hb' : ∀ x ∈ S, A ≤ b x ∧ b x ≤ B)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x)
    (hq₀ : 0 < q) (hq : ∀ x ∈ S, q * a x * b x ≤ ρ x) :
    (∫ x in S, (b x-a x)^2 ∂μ) ≤ (∫ x in S, residual (μ.restrict S) K ρ b x ^ 2 ∂μ) / q^2 ∧
    0 ≤ trialGain (μ.restrict S) K ρ a b ∧ trialGain (μ.restrict S) K ρ a b ≤
      2 * (max B 0 / A) * ((∫ x in S, residual (μ.restrict S) K ρ b x ^ 2 ∂μ) / q) := by
  have ha₀ (x) (hx : x ∈ S) := hA.trans_le (ha' x hx).1
  have hb₀ (x) (hx : x ∈ S) := hA.trans_le (hb' x hx).1
  let R := residual (μ.restrict S) K ρ b
  let d := fun x => b x-a x
  have hd : ContinuousOn d S := hb.sub ha
  have hR : ContinuousOn R S := p.residual_cont μ hr hb hb₀
  have hcross : IntegrableOn (fun x => |d x| * |R x|) S μ :=
    (hd.abs.mul hR.abs).integrableOn_compact p.compact
  have hi : IntegrableOn (fun x => q^2 * d x^2) S μ :=
    ((hd.pow 2).integrableOn_compact p.compact).const_mul _
  have hj : IntegrableOn (fun x => R x^2) S μ := (hR.pow 2).integrableOn_compact p.compact
  have hy : 2*q * (∫ x in S, |d x| * |R x| ∂μ) ≤ q^2 * (∫ x in S, d x^2 ∂μ) +
      ∫ x in S, R x^2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
    refine setIntegral_mono_on (hcross.const_mul _) (hi.fun_add hj) p.meas ?_
    intro x _
    have h := sq_nonneg (q*|d x| - |R x|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
    linarith
  have hc : q * (∫ x in S, d x^2 ∂μ) ≤ ∫ x in S, |d x| * |R x| ∂μ :=
    p.coercive hK hr ha hb ha₀ hb₀ he hq
  have hc' := mul_le_mul_of_nonneg_left hc hq₀.le
  have ht : (∫ x in S, |d x| * |R x| ∂μ) ≤ (∫ x in S, R x^2 ∂μ) / q := by
    rw [le_div_iff₀ hq₀]; linarith only [hy, hc']
  have hg := p.gain_bounds hr ha hb ha₀ hb₀ he
  refine ⟨?_, hg.1, hg.2.trans ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    change (∫ x in S, d x^2 ∂μ)*q^2 ≤ ∫ x in S, R x^2 ∂μ
    linarith only [hy, hc']
  · rw [mul_assoc 2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ max B 0 / A))
    rw [← integral_const_mul]
    have hl := (hb.log (fun x hx => (hb₀ x hx).ne')).sub (ha.log (fun x hx => (ha₀ x hx).ne'))
    refine setIntegral_mono_on (((hb.mul hR).mul hl).integrableOn_compact p.compact)
      (hcross.const_mul _) p.meas (fun x hx => ?_)
    exact gain_point hA (ha' x hx).1 (hb' x hx).1 ((hb' x hx).2.trans (le_max_left _ _)) _

end CompactKernel

theorem gaussian_compactKernel {h : ℝ} (hh : 0 < h) {S : Set ℝ} (hs : IsCompact S) :
    CompactKernel S (gaussian h) :=
  ⟨hs, (gaussian_cont h).continuousOn, fun _ _ _ _ => (gaussian_pos hh _ _).le,
    fun _ _ _ _ => gaussian_symm _ _ _⟩

end SinkhornBoundary
