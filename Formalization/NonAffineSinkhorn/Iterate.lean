module

public import Formalization.NonAffineSinkhorn.Repair
public import Formalization.SinkhornBoundary.Pullback

/-! Alternating log normalizations on a compact probability space. We keep
the directed cost, which need not be symmetric. A round normalizes the
rows, then the columns; the initial column potential is zero. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
open scoped Topology
namespace NonAffineSinkhorn.Iteration

variable {X : Type*} [MeasurableSpace X]

def rev (D : X × X → ℝ) (z : X × X) := D z.swap

omit [MeasurableSpace X] in
theorem rev_rev (D : X × X → ℝ) : rev (rev D) = D := rfl

def soft (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) (x : X) :=
  -log (∫ y, exp (v y - D (x,y)/ε) ∂μ)

def turn (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) :=
  soft μ (rev D) ε (soft μ D ε v)

def pass (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (n : ℕ) :=
  (turn μ D ε)^[n] (fun _ => 0)

def score (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) :=
  (∫ x, soft μ D ε v x ∂μ) + ∫ y, v y ∂μ

def estimate (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (n : ℕ) :=
  ε * score μ D ε (pass μ D ε n)

def kernel (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) (z : X × X) :=
  exp (logTrial D ε (soft μ D ε v) v z)

def column (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) (y : X) :=
  exp (v y - turn μ D ε v y)

def defect (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) :=
  ∫ y, |1-column μ D ε v y| ∂μ

def spread (v : X → ℝ) (R : ℝ) := ∀ x y, v x - v y ≤ R

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
  {D : X × X → ℝ} {ε R : ℝ} {v : X → ℝ}

structure Box (D : X × X → ℝ) (ε R : ℝ) : Prop where
  cont : Continuous D
  pos : 0 < ε
  scale : 0 ≤ R
  lower : ∀ z, 0 ≤ D z
  upper : ∀ z, D z / ε ≤ R

namespace Box
variable (p : Box D ε R)
include p

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem flip : Box (rev D) ε R :=
  ⟨p.cont.comp continuous_swap,p.pos,p.scale,fun z => p.lower z.swap,fun z => p.upper z.swap⟩

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem positive (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) (x : X) :
    0 < ∫ y, exp (v y - D (x,y)/ε) ∂μ :=
  integral_exp_pos (compact_int (hv.sub
    ((p.cont.comp (continuous_const.prodMk continuous_id)).div_const ε)).rexp)

theorem smooth_step (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    Continuous (soft μ D ε v) := by
  have hc : Continuous (uncurry fun x y => exp (v y - D (x,y)/ε)) :=
    ((hv.comp continuous_snd).sub (p.cont.div_const ε)).rexp
  have h : Continuous (fun x => ∫ y, exp (v y - D (x,y)/ε) ∂μ) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ)
  exact (h.log fun x => (p.positive μ hv x).ne').neg

theorem oscillation (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    spread (soft μ D ε v) R := by
  intro x z
  have hi (x : X) : Integrable (fun y => exp (v y - D (x,y)/ε)) μ :=
    compact_int (hv.sub ((p.cont.comp (continuous_const.prodMk continuous_id)).div_const ε)).rexp
  have he : (∫ y, exp (v y - D (z,y)/ε) ∂μ) ≤
      exp R * (∫ y, exp (v y - D (x,y)/ε) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono (hi z) ((hi x).const_mul _)
    intro y
    dsimp only
    rw [← exp_add,exp_le_exp]
    linarith only [p.upper (x,y),div_nonneg (p.lower (z,y)) p.pos.le]
  have h := log_le_log (p.positive μ hv z) he
  rw [log_mul (exp_pos _).ne' (p.positive μ hv x).ne',log_exp] at h
  unfold soft
  linarith only [h]

theorem turn_cont (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    Continuous (turn μ D ε v) :=
  p.flip.smooth_step μ (p.smooth_step μ hv)

theorem pass_valid (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    Continuous (pass μ D ε n) ∧ spread (pass μ D ε n) R := by
  induction n with
  | zero => exact ⟨continuous_const,fun _ _ => by simpa [pass] using p.scale⟩
  | succ n ih =>
    rw [pass,iterate_succ_apply']
    exact ⟨p.turn_cont μ ih.1,p.flip.oscillation μ (p.smooth_step μ ih.1)⟩

theorem kernel_cont (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    Continuous (kernel μ D ε v) :=
  ((((p.smooth_step μ hv).comp continuous_fst).add (hv.comp continuous_snd)).sub
    (p.cont.div_const ε)).rexp

theorem column_cont (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    Continuous (column μ D ε v) :=
  (hv.sub (p.turn_cont μ hv)).rexp

theorem row_one (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) (x : X) :
    (∫ y, kernel μ D ε v (x,y) ∂μ) = 1 := by
  have he (y : X) : kernel μ D ε v (x,y) =
      exp (soft μ D ε v x) * exp (v y - D (x,y)/ε) := by
    rw [← exp_add,kernel,logTrial,add_sub_assoc]
  simp_rw [he,integral_const_mul,soft,exp_neg,exp_log (p.positive μ hv x),
    inv_mul_cancel₀ (p.positive μ hv x).ne']

theorem column_eq (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) (y : X) :
    (∫ x, kernel μ D ε v (x,y) ∂μ) = column μ D ε v y := by
  have he (x : X) : kernel μ D ε v (x,y) =
      column μ D ε v y * kernel μ (rev D) ε (soft μ D ε v) (y,x) := by
    unfold column turn kernel logTrial
    rw [← exp_add]
    simp only [rev,Prod.swap_prod_mk]
    congr 1
    ring
  simp_rw [he,integral_const_mul,p.flip.row_one μ (p.smooth_step μ hv),mul_one]

variable [SecondCountableTopology X]

theorem total (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    (∫ z, kernel μ D ε v z ∂μ.prod μ) = 1 := by
  rw [integral_prod _ (compact_int (p.kernel_cont μ hv))]
  simp [p.row_one μ hv]

theorem column_one (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    (∫ y, column μ D ε v y ∂μ) = 1 := by
  simpa only [integral_prod_symm _ (compact_int (μ := μ.prod μ) (p.kernel_cont μ hv)),
    p.column_eq μ hv] using p.total μ hv

omit [SecondCountableTopology X] in
theorem kernel_bounds (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v)
    (hs : spread v R) (x y : X) :
    exp (-(2*R)) ≤ kernel μ D ε v (x,y) ∧ kernel μ D ε v (x,y) ≤ exp (2*R) := by
  have h (y t : X) : kernel μ D ε v (x,y) ≤ exp (2*R)*kernel μ D ε v (x,t) := by
    unfold kernel logTrial
    rw [← exp_add,exp_le_exp]
    linarith only [hs y t,p.upper (x,t),div_nonneg (p.lower (x,y)) p.pos.le]
  have hi : Integrable (fun t => kernel μ D ε v (x,t)) μ :=
    compact_int ((p.kernel_cont μ hv).comp (continuous_const.prodMk continuous_id))
  have h₁ := integral_mono hi (integrable_const _) (fun t => h t y)
  have h₂ := integral_mono (integrable_const _) (hi.const_mul _) (h y)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (kernel μ D ε v (x,y))]
  simpa only [p.row_one μ hv,integral_const_mul,integral_const,probReal_univ,one_smul,mul_one]
    using And.intro h₁ h₂

end Box
end NonAffineSinkhorn.Iteration
