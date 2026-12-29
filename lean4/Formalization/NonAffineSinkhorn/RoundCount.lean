module

public import Formalization.NonAffineSinkhorn.BalanceGap

/-! A polynomial bound for the number of exact integral normalizations.
No lower bound on the Gibbs kernel enters the final error constant. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
open scoped Topology
namespace NonAffineSinkhorn.Iteration
open SinkhornBoundary (transportCost)

theorem reciprocal_step {x y A : ℝ} (n : ℕ) (hy : 0 ≤ y) (hm : y ≤ x) (ha : 0 ≤ A)
    (hx : x^2 ≤ A * (x-y)) (hn : n*x ≤ A) : ((n:ℝ)+1)*y ≤ A := by
  rcases (hy.trans hm).eq_or_lt with h|h
  · rw [show y = 0 by linarith,mul_zero]
    exact ha
  apply le_of_mul_le_mul_right _ h
  linarith only [hx,mul_le_mul_of_nonneg_right hn hy,mul_le_mul_of_nonneg_left hm h.le]

def rounds (ε : ℝ) : ℕ := ⌈1 / ε^4⌉₊

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [SecondCountableTopology X] {D : X × X → ℝ} {ε R : ℝ} {v : X → ℝ}

namespace Box
variable (p : Box D ε R)
include p

theorem small_defect (μ : Measure X) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η) :
    ∃ w, Continuous w ∧ defect μ D ε w ≤ η := by
  let S := score μ D ε '' {w | Continuous w}
  have hn : S.Nonempty := ⟨_,fun _ => 0,continuous_const,rfl⟩
  have hb : BddAbove S := by
    refine ⟨scaled μ D ε,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact p.lower_score μ hw
  obtain ⟨_,⟨w,hw,rfl⟩,hh⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup S) (show 0 < η^2/4 by positivity))
  have hm := le_csSup hb (show score μ D ε (turn μ D ε w) ∈ S from
    ⟨_,p.turn_cont μ hw,rfl⟩)
  refine ⟨w,hw,?_⟩
  by_contra! h
  linarith only [hh,hm,p.progress μ hw,pow_lt_pow_left₀ h hη.le (by decide : 2 ≠ 0)]

theorem certified_error (μ : Measure X) [IsProbabilityMeasure μ]
    (hv : Continuous v) (hs : spread v R) :
    0 ≤ scaled μ D ε - score μ D ε v ∧
    scaled μ D ε - score μ D ε v ≤ 2*R*defect μ D ε v := by
  refine ⟨sub_nonneg.mpr (p.lower_score μ hv),?_⟩
  by_contra! h
  let A := scaled μ D ε - score μ D ε v - 2*R*defect μ D ε v
  have hA : 0 < A := sub_pos.mpr h
  let δ := min A (exp (-(2*R))) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ < exp (-(2*R)) :=
    (half_lt_self (lt_min hA (exp_pos _))).trans_le (min_le_right _ _)
  have h₂ : δ < A := (half_lt_self (lt_min hA (exp_pos _))).trans_le (min_le_left _ _)
  obtain ⟨w,hw,he⟩ := p.small_defect μ (div_pos hδ (exp_pos (2*R)))
  have ht := p.upper_score μ hw h₁ ((le_div_iff₀' (exp_pos _)).mp he)
  have hl := p.tangent μ hv (p.turn_cont μ hw) hs
    (p.flip.oscillation μ (p.smooth_step μ hw))
  unfold A at h₂
  linarith only [h₂,ht,hl]

theorem rate (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    (n:ℝ) * (scaled μ D ε - score μ D ε (pass μ D ε n)) ≤ 16*R^2 := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul]; positivity
  | succ n ih =>
    let v := pass μ D ε n
    have hv : Continuous v := (p.pass_valid μ n).1
    obtain ⟨hn,hh⟩ := p.certified_error μ hv (p.pass_valid μ n).2
    have hp := p.progress μ hv
    have hg := sq_nonneg (defect μ D ε v)
    rw [Nat.cast_succ,pass,iterate_succ_apply']
    apply reciprocal_step n (sub_nonneg.mpr (p.lower_score μ (p.turn_cont μ hv)))
      (sub_le_sub_left (by linarith only [hp,hg] : score μ D ε v ≤ score μ D ε (turn μ D ε v)) _)
      (by positivity) _ ih
    change (scaled μ D ε - score μ D ε v)^2 ≤
      16*R^2*((scaled μ D ε - score μ D ε v)-(scaled μ D ε - score μ D ε (turn μ D ε v)))
    linarith only [pow_le_pow_left₀ hn hh 2,mul_le_mul_of_nonneg_left hp (sq_nonneg R)]

end Box

theorem error_at_rounds (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous D) (hn : ∀ z, 0 ≤ D z) {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ z, D z ≤ A) (hε : 0 < ε) :
    0 ≤ (transportCost ε D μ μ).toReal - estimate μ D ε (rounds ε) ∧
    (transportCost ε D μ μ).toReal - estimate μ D ε (rounds ε) ≤ 16*A^2*ε^3 := by
  have p : Box D ε (A/ε) :=
    ⟨hc,hε,div_nonneg ha hε.le,hn,fun z => div_le_div_of_nonneg_right (hb z) hε.le⟩
  have h := p.rate μ (rounds ε)
  have h₁ := sub_nonneg.mpr (p.lower_score μ (p.pass_valid μ (rounds ε)).1)
  have h₂ := (mul_le_mul_of_nonneg_right (Nat.le_ceil (1/ε^4)) h₁).trans h
  have he : (transportCost ε D μ μ).toReal - estimate μ D ε (rounds ε) =
      ε * (scaled μ D ε - score μ D ε (pass μ D ε (rounds ε))) := by
    rw [mul_sub,scaled,mul_div_cancel₀ _ hε.ne',estimate]
  rw [he]
  refine ⟨mul_nonneg hε.le h₁,?_⟩
  field_simp at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ hε.le]

end NonAffineSinkhorn.Iteration
