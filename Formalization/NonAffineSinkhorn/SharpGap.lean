module

public import Formalization.NonAffineSinkhorn.Repair
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Non-asymptotic entropy error with the sharp quadratic term. The factor
`1 + exp (-V)` keeps the tilted Gaussian, even for very long chords. -/
@[expose] public noncomputable section
open Real MeasureTheory InformationTheory Function
namespace NonAffineSinkhorn

theorem exp_cubic (z : ℝ) :
    |exp z - 1 - z - z^2/2| ≤ 4 * |z|^3 * (1 + exp z) := by
  by_cases hz : |z| ≤ 1
  · have he := Real.exp_bound hz (by decide : 0 < 3)
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    refine le_trans (b := |z|^3 * (2/9)) ?_ ?_
    · convert! he using 1
      congr 1
      ring
    · nlinarith only [pow_nonneg (abs_nonneg z) 3,
        mul_nonneg (pow_nonneg (abs_nonneg z) 3) (exp_pos z).le]
  · have h₀ : 1 ≤ |z| := le_of_not_ge hz
    have h₁ : |z| ≤ |z|^2 := by nlinarith
    have h₂ : |z|^2 ≤ |z|^3 := by nlinarith [mul_nonneg (sq_nonneg |z|) (sub_nonneg.mpr h₀)]
    have h₃ := mul_le_mul_of_nonneg_right (h₀.trans (h₁.trans h₂)) (exp_pos z).le
    rw [abs_le]
    constructor <;> nlinarith only [h₀, h₁, h₂, h₃, le_abs_self z, neg_le_abs z, sq_abs z, exp_pos z]

theorem kl_cubic {b : ℝ} (hb : |b| ≤ 1/2) :
    klFun (1+b) ≤ b^2/2 + 4*|b|^3 := by
  have hs := Real.abs_log_sub_add_sum_range_le
    (show |-b| < 1 by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ] at hs
  have h : |-b + b^2/2 + log (1+b)| ≤ 2*|b|^3 := by
    apply le_trans hs
    rw [div_le_iff₀ (by linarith : 0 < 1-|b|)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg b) 3)]
  have h₁ := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h)
    (show 0 ≤ 1 + b by linarith [(abs_le.mp hb).1])
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (pow_nonneg (abs_nonneg b) 3)
  have h₃ := mul_le_mul_of_nonneg_right (neg_le_abs b) (sq_nonneg b)
  rw [klFun_apply]
  have h₄ : -b^3 ≤ |b|^3 := by
    rw [pow_succ |b| 2, sq_abs]
    linarith only [h₃]
  linarith only [h₁, h₂, h₄, pow_nonneg (abs_nonneg b) 3]

theorem tilted_gap_eq {P b : ℝ} (hp : 0 < P) (hb : |b| ≤ 1/2) (V : ℝ) :
    gap (P * (1+b)) (log P - V) =
      P * (klFun (1+b) + b * V + (exp (-V) - 1 + V)) := by
  have hb₀ : 0 < 1+b := by linarith [(abs_le.mp hb).1]
  rw [gap, klFun_apply, klFun_apply, log_mul hp.ne' hb₀.ne', sub_eq_add_neg (log P) V,
    exp_add, exp_log hp]
  ring

def gapBound (b V : ℝ) :=
  (b+V)^2/2 + 4*|b|^3 + 4*|V|^3 * (1+exp (-V))

theorem tilted_gap_bound {P b : ℝ} (hp : 0 < P) (hb : |b| ≤ 1/2) (V : ℝ) :
    gap (P * (1+b)) (log P - V) ≤ P * gapBound b V := by
  rw [tilted_gap_eq hp hb, gapBound]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have h := (abs_le.mp (exp_cubic (-V))).2
  rw [abs_neg] at h
  linarith only [h, kl_cubic hb]

section Compact
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P b V c : X × X → ℝ} {ε : ℝ} {u v : X → ℝ}

theorem sharp_gap (hP : Continuous P) (hp : ∀ z, 0 < P z)
    (hV : Continuous V) (hb : Continuous b) (hb' : ∀ z, |b z| ≤ 1/2)
    (hc : Continuous c) (hε : 0 < ε) (hu : Continuous u) (hv : Continuous v)
    (he : ∀ z, logTrial c ε u v z = log (P z) - V z)
    (hq : Bistochastic μ μ (fun z => P z * (1+b z))) :
    0 ≤ cost μ μ c ε - dual μ μ c ε u v ∧
    cost μ μ c ε - dual μ μ c ε u v ≤
      ε * ∫ z, P z * gapBound (b z) (V z) ∂μ.prod μ := by
  have hq' : Continuous (fun z => P z * (1+b z)) := by fun_prop
  have ht : Continuous (logTrial c ε u v) := by unfold logTrial; fun_prop
  obtain ⟨hl, hh⟩ := hq.sandwich (compact_int (hq'.mul hc))
    (compact_int (continuous_klFun.comp hq')) hε (compact_int hu) (compact_int hv)
      (compact_int ht.rexp)
  refine ⟨hl, hh.trans (mul_le_mul_of_nonneg_left ?_ hε.le)⟩
  refine integral_mono (compact_int ?_) (compact_int ?_) (fun z => ?_)
  · unfold gap
    fun_prop
  · unfold gapBound
    fun_prop
  · change gap (P z * (1+b z)) (logTrial c ε u v z) ≤ _
    rw [he]
    exact tilted_gap_bound (hp z) (hb' z) _

def residual (μ : Measure X) (P : X × X → ℝ) (x : X) := 1 - ∫ y, P (x,y) ∂μ

omit [SecondCountableTopology X] in
theorem residual_cont (μ : Measure X) [IsProbabilityMeasure μ] (hP : Continuous P) :
    Continuous (residual μ P) := by
  have h : Continuous (fun x => ∫ y, P (x,y) ∂μ) := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support (f := fun x y => P (x,y))
      (μ := μ) isCompact_univ hP.continuousOn (by simp))
  exact continuous_const.sub h

variable {k : X → X → ℝ} {J : X × X → ℝ}

def variation (μ : Measure X) (k : X → X → ℝ) (P J : X × X → ℝ) (z : X × X) :=
  (Repair.fixRow μ k (residual μ P) z.1 z.2 + J z) / P z

omit [SecondCountableTopology X] in
theorem variation_cont (a : Repair.Average μ k) (hP : Continuous P)
    (hp : ∀ z, 0 < P z) (hJ : Continuous J) : Continuous (variation μ k P J) :=
  ((a.cont_fix (residual_cont μ hP)).add hJ).div hP fun z => (hp z).ne'

/-- Both margins are calculated, including the repair term. No marginal
conditions on the approximate symmetric reference `P` are required. -/
theorem repaired_plan (a : Repair.Average μ k) (hP : Continuous P)
    (hp : ∀ z, 0 < P z) (hs : ∀ x y, P (x,y) = P (y,x))
    (hJ : Continuous J) (hr : ∀ x, (∫ y, J (x,y) ∂μ) = 0)
    (ht : ∀ x, (∫ y, J (y,x) ∂μ) = 0)
    (hb : ∀ z, |variation μ k P J z| ≤ 1/2) :
    Bistochastic μ μ (fun z => P z * (1+variation μ k P J z)) := by
  have hv := variation_cont a hP hp hJ
  let R := Repair.fixRow μ k (residual μ P)
  have hR : Continuous (uncurry R) := a.cont_fix (residual_cont μ hP)
  have eq (x y : X) : P (x,y) * (1 + variation μ k P J (x,y)) =
      P (x,y) + R x y + J (x,y) := by
    change P (x,y) * (1 + (R x y + J (x,y)) / P (x,y)) = _
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hp _).ne', add_assoc]
  have hrow (x : X) (j : X → ℝ) (hj : Continuous j) (hj' : (∫ y, j y ∂μ) = 0) :
      (∫ y, P (x,y) + R x y + j y ∂μ) = 1 := by
    have i : Integrable (fun y => P (x,y)) μ := compact_int
      (hP.comp (continuous_const.prodMk continuous_id))
    have l : Integrable (R x) μ := compact_int (hR.comp (continuous_const.prodMk continuous_id))
    have e : (∫ y, R x y ∂μ) = residual μ P x := a.exact_row (residual_cont μ hP) x
    erw [integral_add (i.add l) (compact_int hj), integral_add i l, hj', e, residual]
    ring
  have hq : Continuous (fun z => P z * (1 + variation μ k P J z)) := by fun_prop
  refine ⟨hq.measurable, fun z => mul_nonneg (hp z).le ?_, ae_of_all _ fun x =>
    ⟨compact_int (hq.comp (continuous_const.prodMk continuous_id)), ?_⟩, ae_of_all _ fun y =>
    ⟨compact_int (hq.comp (continuous_id.prodMk continuous_const)), ?_⟩⟩
  · linarith [(abs_le.mp (hb z)).1]
  · simp_rw [eq]
    exact hrow x _ (hJ.comp (continuous_const.prodMk continuous_id)) (hr x)
  · have er (x : X) : R x y = R y x := Repair.fixRow_symm _ _ _ y x
    simp_rw [eq, er, fun x => hs x y]
    exact hrow y _ (hJ.comp (continuous_id.prodMk continuous_const)) (ht y)

theorem repaired_cost (a : Repair.Average μ k) (hP : Continuous P)
    (hp : ∀ z, 0 < P z) (hs : ∀ x y, P (x,y) = P (y,x))
    (hJ : Continuous J) (hr : ∀ x, (∫ y, J (x,y) ∂μ) = 0)
    (ht : ∀ x, (∫ y, J (y,x) ∂μ) = 0)
    (hb : ∀ z, |variation μ k P J z| ≤ 1/2)
    (hV : Continuous V) (hc : Continuous c) (hε : 0 < ε) (hu : Continuous u)
    (hv : Continuous v) (he : ∀ z, logTrial c ε u v z = log (P z) - V z) :
    0 ≤ cost μ μ c ε - dual μ μ c ε u v ∧
    cost μ μ c ε - dual μ μ c ε u v ≤
      ε * ∫ z, P z * gapBound (variation μ k P J z) (V z) ∂μ.prod μ :=
  sharp_gap hP hp hV (variation_cont a hP hp hJ) hb hc hε hu hv he
    (repaired_plan a hP hp hs hJ hr ht hb)

end Compact
end NonAffineSinkhorn
