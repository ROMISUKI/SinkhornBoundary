module

public import Formalization.NonAffineSinkhorn.ProgressBound

/-! A posteriori bounds against the infimum over all couplings. The
column-normalized exponential is corrected by an additive row deficit.
The correction is used only at fixed ε to establish duality. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function InformationTheory
open scoped ENNReal
namespace NonAffineSinkhorn.Iteration
open SinkhornBoundary (transportCost Coupling cost_finite objective_real)

theorem gap_le {q l : ℝ} (hp : 0 < q) (hb : |q-exp l| ≤ exp l) :
    gap q l ≤ |q-exp l| := by
  have he := exp_pos l
  have h := log_le_sub_one_of_pos (div_pos hp he)
  rw [log_div hp.ne' he.ne',log_exp] at h
  have ha := mul_le_mul_of_nonneg_left h hp.le
  rw [gap,klFun_apply]
  have hu : q * (q / exp l - 1) - q + exp l ≤ |q-exp l| := by
    field_simp
    have h₁ := mul_le_mul_of_nonneg_left hb (abs_nonneg (q-exp l))
    rw [← sq,sq_abs] at h₁
    linarith only [h₁]
  linarith only [ha,hu]

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [SecondCountableTopology X] {D : X × X → ℝ} {ε R : ℝ} {v : X → ℝ}

def adjusted (P : X × X → ℝ) (b : X → ℝ) (z : X × X) := P z + b z.1

def err (μ : Measure X) (P : X × X → ℝ) (x : X) := 1 - ∫ y, P (x,y) ∂μ

def scaled (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) :=
  (transportCost ε D μ μ).toReal / ε

omit [SecondCountableTopology X] in
theorem err_cont (μ : Measure X) [IsProbabilityMeasure μ] {P : X × X → ℝ}
    (hc : Continuous P) : Continuous (err μ P) := by
  have h : Continuous (fun x => ∫ y, P (x,y) ∂μ) := by
    simpa only [setIntegral_univ] using
      continuous_parametric_integral_of_continuous (f := fun x y => P (x,y)) (μ := μ)
        hc isCompact_univ
  exact continuous_const.sub h

theorem balance (μ : Measure X) [IsProbabilityMeasure μ] {P : X × X → ℝ}
    (hc : Continuous P) (he : ∀ y, (∫ x, P (x,y) ∂μ) = 1)
    (hn : ∀ z, 0 ≤ adjusted P (err μ P) z) :
    Bistochastic μ μ (adjusted P (err μ P)) := by
  have ht : Continuous (adjusted P (err μ P)) := hc.add ((err_cont μ hc).comp continuous_fst)
  have hi : Integrable P (μ.prod μ) := compact_int hc
  have hz : (∫ x, err μ P x ∂μ) = 0 := by
    unfold err
    rw [integral_sub (integrable_const _) hi.integral_prod_left,← integral_prod _ hi,
      integral_prod_symm _ hi]
    simp [he]
  refine ⟨ht.measurable,hn,ae_of_all _ fun x => ⟨compact_int
    (ht.comp (continuous_const.prodMk continuous_id)),?_⟩,ae_of_all _ fun y => ⟨compact_int
    (ht.comp (continuous_id.prodMk continuous_const)),?_⟩⟩
  · have h : Integrable (fun y => P (x,y)) μ :=
      compact_int (hc.comp (continuous_const.prodMk continuous_id))
    change (∫ y, P (x,y) + err μ P x ∂μ) = 1
    rw [integral_add h (integrable_const _),integral_const,probReal_univ,one_smul,err]
    ring
  · have h : Integrable (fun x => P (x,y)) μ :=
      compact_int (hc.comp (continuous_id.prodMk continuous_const))
    change (∫ x, P (x,y) + err μ P x ∂μ) = 1
    rw [integral_add h (compact_int (err_cont μ hc)),he,hz,add_zero]

namespace Box
variable (p : Box D ε R)
include p

theorem cost_eq (μ : Measure X) [IsProbabilityMeasure μ] :
    (transportCost ε D μ μ).toReal = cost μ μ D ε := by
  have he {γ : Measure (X × X)} (hk : klDiv γ (μ.prod μ) ≠ ∞) :
      SinkhornBoundary.objective ε D μ μ γ ≠ ∞ ∧
      (SinkhornBoundary.objective ε D μ μ γ).toReal = objective μ μ D ε γ :=
    objective_real p.pos (ae_of_all _ p.lower) hk
  have hb : BddBelow (values μ μ D ε) := by
    refine ⟨0,?_⟩
    rintro _ ⟨γ,_,rfl⟩
    exact add_nonneg (integral_nonneg p.lower) (mul_nonneg p.pos.le ENNReal.toReal_nonneg)
  apply le_antisymm
  · apply le_csInf (values_nonempty (compact_int p.cont) ε)
    rintro _ ⟨γ,h,rfl⟩
    change FinitePlan μ μ D γ at h
    have hg : Coupling μ μ γ := ⟨h.toMargins.prob,h.fst,h.snd⟩
    exact (ENNReal.toReal_mono (he h.kl).1 (iInf₂_le_of_le γ hg le_rfl)).trans_eq (he h.kl).2
  apply (ENNReal.ofReal_le_iff_le_toReal (cost_finite ε D μ)).mp
  apply le_iInf₂
  intro γ hγ
  by_cases hk : klDiv γ (μ.prod μ) = ∞
  · simp [SinkhornBoundary.objective,hk,(ENNReal.ofReal_pos.mpr p.pos).ne']
  apply ENNReal.ofReal_le_of_le_toReal
  rw [(he hk).2]
  have := hγ.prob
  have ht : FinitePlan μ μ D γ :=
    ⟨⟨hγ.first,hγ.second⟩,compact_int p.cont,hk⟩
  exact csInf_le hb ⟨γ,ht,rfl⟩

theorem lower_score (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    score μ D ε v ≤ scaled μ D ε := by
  have h := dual_le_cost (μ := μ) (ν := μ) (compact_int p.cont) p.pos
    (compact_int (p.smooth_step μ hv)) (compact_int hv) (compact_int (p.kernel_cont μ hv))
  rw [scaled,p.cost_eq μ,le_div_iff₀ p.pos,mul_comm]
  unfold dual at h
  rw [show (∫ z, exp (logTrial D ε (soft μ D ε v) v z) ∂μ.prod μ) = 1 from p.total μ hv,
    add_sub_cancel_right] at h
  exact h

def opposite (μ : Measure X) (D : X × X → ℝ) (ε : ℝ) (v : X → ℝ) (z : X × X) :=
  kernel μ (rev D) ε (soft μ D ε v) z.swap

omit [SecondCountableTopology X] in
theorem opposite_cont (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) :
    Continuous (opposite μ D ε v) :=
  (p.flip.kernel_cont μ (p.smooth_step μ hv)).comp continuous_swap

omit [SecondCountableTopology X] in
theorem err_bound (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v) (x : X) :
    |err μ (opposite μ D ε v) x| ≤ exp (2*R) * defect μ D ε v := by
  let Q := opposite μ D ε v
  let P := kernel μ D ε v
  have hi : Integrable (fun y => Q (x,y)) μ :=
    compact_int ((p.opposite_cont μ hv).comp (continuous_const.prodMk continuous_id))
  have hj : Integrable (fun y => P (x,y)) μ :=
    compact_int ((p.kernel_cont μ hv).comp (continuous_const.prodMk continuous_id))
  have hk := ((integrable_const (μ := μ) (1:ℝ)).sub (compact_int (p.column_cont μ hv))).abs
  have he : (∫ y, P (x,y) ∂μ) = 1 := p.row_one μ hv x
  change |1 - ∫ y, Q (x,y) ∂μ| ≤ _
  rw [← he,← integral_sub hj hi,defect,← integral_const_mul]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hj.sub hi).norm (hk.const_mul _)
  intro y
  have hb := p.flip.kernel_bounds μ (p.smooth_step μ hv) (p.oscillation μ hv) y x
  have h : P (x,y) - Q (x,y) = Q (x,y) * (column μ D ε v y - 1) := by
    rw [mul_sub,mul_one]
    congr 1
    unfold P Q opposite kernel column turn logTrial
    rw [← exp_add]
    simp only [rev,Prod.swap_prod_mk]
    congr 1
    ring
  change ‖P (x,y) - Q (x,y)‖ ≤ exp (2*R) * |1-column μ D ε v y|
  rw [h,norm_eq_abs,abs_mul,abs_sub_comm,abs_of_pos (show 0 < Q (x,y) from (exp_pos _))]
  exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)

theorem upper_score (μ : Measure X) [IsProbabilityMeasure μ] (hv : Continuous v)
    {δ : ℝ} (hδ : δ < exp (-(2*R))) (hd : exp (2*R) * defect μ D ε v ≤ δ) :
    scaled μ D ε ≤ score μ D ε (turn μ D ε v) + δ := by
  let Q := opposite μ D ε v
  let q := adjusted Q (err μ Q)
  let u := soft μ D ε v
  let w := turn μ D ε v
  have hc : Continuous Q := p.opposite_cont μ hv
  have ht : Continuous q := hc.add ((err_cont μ hc).comp continuous_fst)
  have hb (z : X × X) : |err μ Q z.1| ≤ δ := (p.err_bound μ hv z.1).trans hd
  have hl (z : X × X) : δ < Q z :=
    hδ.trans_le (p.flip.kernel_bounds μ (p.smooth_step μ hv) (p.oscillation μ hv) z.2 z.1).1
  have hp (z : X × X) : 0 < q z := by
    change 0 < Q z + err μ Q z.1
    linarith only [(abs_le.mp (hb z)).1,hl z]
  have he : ∀ y, (∫ x, Q (x,y) ∂μ) = 1 := p.flip.row_one μ (p.smooth_step μ hv)
  have hq : Bistochastic μ μ q := balance μ hc he (fun z => (hp z).le)
  have hu : Continuous u := p.smooth_step μ hv
  have hw : Continuous w := p.turn_cont μ hv
  have hm : (∫ z, Q z ∂μ.prod μ) = 1 := by
    rw [integral_prod_symm _ (compact_int hc)]
    simp [he]
  have hQ : (fun z => exp (logTrial D ε u w z)) = Q := by
    funext z
    change exp (u z.1+w z.2-D z/ε) = exp (w z.2+u z.1-D z/ε)
    rw [add_comm]
  have hk := (hq.sandwich (compact_int (ht.mul p.cont))
    (compact_int (continuous_klFun.comp ht)) p.pos (compact_int hu) (compact_int hw)
    (by rw [hQ]; exact compact_int hc)).2
  have hg : (∫ z, gap (q z) (logTrial D ε u w z) ∂μ.prod μ) ≤ δ := by
    have hi : Continuous (fun z => gap (q z) (logTrial D ε u w z)) := by
      have h := p.cont
      unfold gap logTrial
      fun_prop
    apply (integral_mono (compact_int hi) (integrable_const δ) ?_).trans_eq
    · simp
    intro z
    have h : |q z - exp (logTrial D ε u w z)| ≤ δ := by
      rw [show exp (logTrial D ε u w z) = Q z from congrFun hQ z]
      change |Q z + err μ Q z.1 - Q z| ≤ δ
      rw [add_sub_cancel_left]
      exact hb z
    exact (gap_le (hp z) (h.trans ((hl z).le.trans_eq (congrFun hQ z).symm))).trans h
  have hr := p.flip.gain μ hu
  have hn := sq_nonneg (defect μ (rev D) ε u)
  have hd' : (∫ y, u y ∂μ) ≤ ∫ y, soft μ D ε w y ∂μ := by
    change _ ≤ ∫ y, turn μ (rev D) ε u y ∂μ
    linarith only [hr,hn]
  unfold dual at hk
  rw [hQ,hm,add_sub_cancel_right] at hk
  rw [scaled,p.cost_eq,div_le_iff₀ p.pos]
  change cost μ μ D ε ≤ ((∫ x, soft μ D ε w x ∂μ) + (∫ x, w x ∂μ) + δ)*ε
  linarith only [hk,mul_le_mul_of_nonneg_left hg p.pos.le,
    mul_le_mul_of_nonneg_left hd' p.pos.le]

end Box
end NonAffineSinkhorn.Iteration
