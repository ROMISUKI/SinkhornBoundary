module

public import Formalization.NonAffineSinkhorn.Iterate

/-! Improvement from one alternating normalization and an upper supporting
plane for the value as a function of the column potential. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
namespace NonAffineSinkhorn.Iteration

theorem scalar_gain (s t : ℝ) :
    t * |1-exp s| ≤ exp s - 1 - s + t^2/2 * (1 + exp s) := by
  let a := exp (s/2)
  have h : exp s = a^2 := by
    unfold a
    rw [sq,← exp_add,add_halves]
  have hx : 0 < a := exp_pos _
  have hb : s/2 + 1 ≤ a := add_one_le_exp _
  rw [h,show 1-a^2 = (1-a)*(1+a) by ring,abs_mul,abs_of_pos (by positivity : 0 < 1+a)]
  have h₀ := sq_nonneg (|1-a| - t/2*(1+a))
  have eq : |1-a|^2 = (1-a)^2 := sq_abs _
  have h₁ := sq_nonneg (t*(1-a))
  nlinarith only [h₀,eq,hb,h₁]

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [SecondCountableTopology X] {D : X × X → ℝ} {ε R : ℝ} {v w : X → ℝ}

namespace Box
variable (p : Box D ε R)
include p

theorem gain (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    defect μ D ε v ^ 2 ≤ 4 * ((∫ y, turn μ D ε v y ∂μ) - ∫ y, v y ∂μ) := by
  let r := column μ D ε v
  let t := defect μ D ε v / 2
  have hi : Integrable r μ := compact_int (p.column_cont μ hv)
  have hj : Integrable v μ := compact_int hv
  have hk := compact_int (μ := μ) (p.turn_cont μ hv)
  have hc := integrable_const (μ := μ) (1:ℝ)
  have hb : (∫ y, t*|1-r y| ∂μ) ≤
      ∫ y, r y - 1 - (v y - turn μ D ε v y) + t^2/2 * (1+r y) ∂μ := by
    apply integral_mono ((hc.sub hi).abs.const_mul _)
      (((hi.sub hc).sub (hj.sub hk)).add ((hc.add hi).const_mul _))
    exact fun y => scalar_gain _ _
  erw [integral_const_mul,integral_add ((hi.sub hc).sub (hj.sub hk)) ((hc.add hi).const_mul _),
    integral_sub (hi.sub hc) (hj.sub hk),integral_sub hi hc,integral_sub hj hk,
    integral_const_mul,integral_add hc hi,integral_const,probReal_univ,one_smul] at hb
  have hr : (∫ y, r y ∂μ) = 1 := p.column_one μ hv
  rw [hr] at hb
  change t * defect μ D ε v ≤ _ at hb
  unfold t at hb
  linarith only [hb]

theorem progress (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    defect μ D ε v ^ 2 ≤ 4 * (score μ D ε (turn μ D ε v) - score μ D ε v) := by
  have h := p.flip.gain μ (p.smooth_step μ hv)
  have hn := sq_nonneg (defect μ (rev D) ε (soft μ D ε v))
  have he : turn μ (rev D) ε (soft μ D ε v) = soft μ D ε (turn μ D ε v) := rfl
  rw [he] at h
  unfold score
  linarith only [p.gain μ hv,h,hn]

omit [SecondCountableTopology X] in
theorem tangent_row (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v)
    (hw : Continuous w) (x : X) :
    soft μ D ε w x - soft μ D ε v x ≤
      ∫ y, kernel μ D ε v (x,y) * (v y-w y) ∂μ := by
  let b := soft μ D ε w x - soft μ D ε v x
  have hi {a : X → ℝ} (ha : Continuous a) : Integrable (fun y => kernel μ D ε a (x,y)) μ :=
    compact_int ((p.kernel_cont μ ha).comp (continuous_const.prodMk continuous_id))
  have hj : Integrable (fun y => kernel μ D ε v (x,y) * (v y-w y)) μ :=
    compact_int (((p.kernel_cont μ hv).comp (continuous_const.prodMk continuous_id)).mul (hv.sub hw))
  have h : (∫ y, kernel μ D ε v (x,y) * (b+1) -
      kernel μ D ε v (x,y) * (v y-w y) ∂μ) ≤ ∫ y, kernel μ D ε w (x,y) ∂μ := by
    apply integral_mono (((hi hv).mul_const _).sub hj) (hi hw)
    intro y
    let a := b - (v y - w y)
    have hs := mul_le_mul_of_nonneg_left (add_one_le_exp a)
      (show 0 ≤ kernel μ D ε v (x,y) from (exp_pos _).le)
    have he : kernel μ D ε v (x,y) * exp a = kernel μ D ε w (x,y) := by
      rw [kernel,← exp_add,kernel]
      congr 1
      unfold a b logTrial
      ring
    rw [he] at hs
    unfold a at hs
    simp only [Pi.sub_apply]
    linarith only [hs]
  rw [integral_sub ((hi hv).mul_const _) hj,integral_mul_const,p.row_one μ hv,
    p.row_one μ hw] at h
  change b ≤ _
  linarith only [h]

theorem tangent (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v)
    (hw : Continuous w) (hs : spread v R) (ht : spread w R) :
    score μ D ε w - score μ D ε v ≤ 2*R * defect μ D ε v := by
  let r := column μ D ε v
  let P := kernel μ D ε v
  let f := fun z : X × X => P z * (v z.2-w z.2)
  have hf : Integrable f (μ.prod μ) :=
    compact_int ((p.kernel_cont μ hv).mul ((hv.sub hw).comp continuous_snd))
  have hc : Continuous r := p.column_cont μ hv
  have hi : Integrable (soft μ D ε w) μ := compact_int (p.smooth_step μ hw)
  have hj : Integrable (soft μ D ε v) μ := compact_int (p.smooth_step μ hv)
  have h : (∫ x, soft μ D ε w x - soft μ D ε v x ∂μ) ≤
      ∫ y, r y * (v y-w y) ∂μ := by
    refine (integral_mono (hi.sub hj) hf.integral_prod_left
      (p.tangent_row μ hv hw)).trans_eq ?_
    rw [← integral_prod f hf,integral_prod_symm f hf]
    simp only [f,P,integral_mul_const,p.column_eq μ hv,r]
  rw [integral_sub hi hj] at h
  let a := Classical.choice (nonempty_of_isProbabilityMeasure μ)
  let k := w a - v a
  have hb : (∫ y, r y*(v y-w y) + (w y-v y) - k*(1-r y) ∂μ) ≤
      ∫ y, 2*R * |1-r y| ∂μ := by
    apply integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    intro y
    calc
      _ = (w y-v y-k)*(1-r y) := by ring
      _ ≤ |(w y-v y-k)*(1-r y)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        unfold k
        rw [abs_le]
        constructor <;> linarith only [hs a y,hs y a,ht a y,ht y a]
  have i := compact_int (μ := μ) (hc.mul (hv.sub hw))
  have j := compact_int (μ := μ) (hw.sub hv)
  have l := compact_int (μ := μ) (continuous_const (y := (1:ℝ)) |>.sub hc)
  have hr : (∫ y, r y ∂μ) = 1 := p.column_one μ hv
  erw [integral_sub (i.add j) (l.const_mul k),integral_add i j,
    integral_sub (compact_int hw) (compact_int hv),integral_const_mul,
    integral_sub (integrable_const _) (compact_int hc),hr,integral_const,probReal_univ,
    one_smul,integral_const_mul] at hb
  unfold score defect
  unfold r at h hb
  simp only [Pi.mul_apply,Pi.sub_apply] at hb
  linarith only [h,hb]

end Box
end NonAffineSinkhorn.Iteration
