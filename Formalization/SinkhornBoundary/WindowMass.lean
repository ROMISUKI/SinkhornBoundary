module

public import Formalization.SinkhornBoundary.ChordCancellation
public import Formalization.SinkhornBoundary.ChordWeights

/-! ## Cancellation of the integrated linear error and removal of the profiles -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {a σ : E → ℝ}
  {v : ℝ → E → ℝ} {u : E} {c N h r : ℝ} {K : ℝ≥0} {k : ℕ}

theorem NormalLayer.window_l1 (l : NormalLayer U σ r v) (q : Tube U k r)
    (hb : Bornology.IsBounded U) :
    ∃ A ≥ 0, ∀ h, 0 < h → ∀ z, (∫ x in chordWindow U z, |v h x*v h (x+z)-1|) ≤ A*h := by
  obtain ⟨D,hD,hd⟩ := l.l1 q hb
  obtain ⟨B,hB,he⟩ := l.bound
  have hB' := zero_le_one.trans hB
  refine ⟨(B+1)*D,by positivity,fun h hh z => ?_⟩
  let f := U.indicator (fun x => |v h x-1|)
  have hi : Integrable f := IntegrableOn.integrable_indicator
    ((((l.cont h hh).sub continuous_const).abs.continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure) q.opened.measurableSet
  have hf (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hj := ((hi.comp_add_right z).const_mul B).fun_add hi
  have hl : (∫ x in chordWindow U z, |v h x*v h (x+z)-1|) ≤ ∫ x, B*f (x+z)+f x := by
    rw [← integral_indicator (window_open q.opened _).measurableSet]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hj
    filter_upwards with x
    by_cases hx : x ∈ chordWindow U z
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_abs,show f x = |v h x-1| from
        indicator_of_mem hx.1 _,show f (x+z) = |v h (x+z)-1| from
          indicator_of_mem (show x+z ∈ U from hx.2) _]
      simpa only [one_mul,mul_one] using product_distance (b := v h (x+z)) (c := 1)
        (he _ hh x) (show |(1:ℝ)| ≤ 1 from abs_one.le)
    rw [indicator_of_notMem hx,norm_zero]
    exact add_nonneg (mul_nonneg hB' (hf _)) (hf _)
  apply hl.trans
  rw [integral_add ((hi.comp_add_right z).const_mul B) hi,integral_const_mul,
    integral_add_right_eq_self f,← add_one_mul]
  unfold f
  rw [integral_indicator q.opened.measurableSet,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd h hh) (by positivity)

namespace TransportChord

variable (p : TransportChord U T M c K) (b : AmplitudeBound U a K N)
  (q : Tube U k r) (hb : Bornology.IsBounded U)
include p b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_cont (h : ℝ) (u : E) :
    ContinuousOn (chordLoss a T M h u) (closure (chordWindow U (h • u))) ∧
    ContinuousOn (chordLinear a T M h u) (closure (chordWindow U (h • u))) := by
  let S := closure (chordWindow U (h • u))
  have hs : S ⊆ closure U := closure_mono inter_subset_left
  have ht : MapsTo (fun x => x+h • u) S (closure U) := fun _ hx => (window_closure hx).2
  have hg : ContinuousOn (fun x : E => x+h • u) S := by fun_prop
  have he : ContinuousOn (fun x => chordEnergy T h x u) S :=
    (((p.cont.comp hg ht).sub (p.cont.mono hs)).inner continuousOn_const).div_const h
  have hf := p.end_cont b.cont u
  have hc := (p.energy_cont u).mono (subset_convexHull ℝ (closure U))
  exact ⟨(((b.cont.mono hs).mul (b.cont.comp hg ht)).mul
    (continuous_exp.comp_continuousOn he.neg)).sub
    (((hf.mono hs).add (hf.comp hg ht)).div_const 2),
    (hf.mono hs).mul (he.sub (((hc.mono hs).add (hc.comp hg ht)).div_const 2))⟩

include q hb

theorem linear_mass :
    ∃ A ≥ 0, ∀ h, 0 < h → ∀ u : E,
      |∫ x in chordWindow U (h • u), chordLinear a T M h u x| ≤
        A*h^2*(1+‖u‖)^6*exp (-c*‖u‖^2) := by
  obtain ⟨C,hC,hl⟩ := q.chord_cancellation hb
  have hn := b.nn
  refine ⟨K*(((N^2+2*N)*N)*volume.real U + C*N^2)/2,by positivity,fun h hh u => ?_⟩
  let R := 1+‖u‖
  let g := exp (-c*‖u‖^2)
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hr' := zero_lt_one.trans_le hr
  have hg : 0 < g := exp_pos _
  have hz : ‖h • u‖ ≤ h*R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hh.le
  have hn' : ‖u‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  have he := hl _ (mul_pos hh hr') _ hz (N^2*R^2*g) ((N^2+2*N)*N*R^2*g) (K*R^2)
    (by positivity) (by positivity) (by positivity) _ (localEnergy M u) (p.end_cont b.cont u)
    (fun x hx => (p.end_bound b hx u).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hr)) hg.le)) (p.end_lip b u) (p.energy_cont u)
    (fun x hx y hy => (p.energy_lip hx hy u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' K.coe_nonneg) dist_nonneg))
  refine le_trans (le_of_eq ?_) (he.trans_eq (by unfold R g; ring))
  congr 1
  apply setIntegral_congr_fun (window_open q.opened _).measurableSet
  intro x hx
  simp only [chordLinear,p.average _ hh x (subset_closure hx.1) u (subset_closure hx.2)]

theorem window_mass (l : NormalLayer U σ r v) :
    ∃ A ≥ 0, ∀ h, 0 < h → ∀ u : E,
      |∫ x in chordWindow U (h • u), v h x*v h (x+h • u)*chordLoss a T M h u x| ≤
        A*h^2*(1+‖u‖)^6*exp (-c*‖u‖^2) := by
  obtain ⟨B,hB,hl⟩ := l.window_l1 q hb
  obtain ⟨D,hD,hd⟩ := p.linear_mass b q hb
  have hn := b.nn
  let A := (N^2+N)*(2*N)
  let J := (1+2*N^2+2*N)*(2*N)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨A*B+J*volume.real U+D,by positivity,fun h hh u => ?_⟩
  let W := chordWindow U (h • u)
  let V := fun x => v h x*v h (x+h • u)
  let g := exp (-c*‖u‖^2)
  let P := (1+‖u‖)^6
  have hg : 0 < g := exp_pos _
  have hP : 0 ≤ P := by unfold P; positivity
  have hv := l.cont _ hh
  have hc : Continuous V := hv.mul (hv.comp (continuous_id.add continuous_const))
  have hi : IntegrableOn (fun x => |V x - 1|) W :=
    window_int hb _ ((hc.sub continuous_const).abs.continuousOn)
  have hw : volume W < ⊤ := (measure_mono (show W ⊆ closure U from inter_subset_left.trans subset_closure)).trans_lt
    hb.isCompact_closure.measure_lt_top
  have h₁ : IntegrableOn (fun _ : E => J*h^2*P*g) W := integrableOn_const hw.ne
  have h₂ := hi.mul_const (A*h*P*g)
  obtain ⟨h₃,h₄⟩ := p.window_cont b h u
  have h₅ : IntegrableOn (fun x => V x*chordLoss a T M h u x) W :=
    window_int hb _ (hc.continuousOn.mul h₃)
  have he : |(∫ x in W, V x*chordLoss a T M h u x) +
      (∫ x in W, chordLinear a T M h u x)| ≤ (A*B+J*volume.real U)*h^2*P*g := by
    rw [← integral_add h₅ (window_int hb _ h₄),← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (h₂.fun_add h₁) ?_).trans
    · rw [integral_add h₂ h₁,integral_mul_const,setIntegral_const,smul_eq_mul]
      have hvol : volume.real W ≤ volume.real U :=
        measureReal_mono inter_subset_left ((measure_mono subset_closure).trans_lt
          hb.isCompact_closure.measure_lt_top).ne
      exact (add_le_add (mul_le_mul_of_nonneg_right (hl h hh (h • u)) (by positivity))
        (mul_le_mul_of_nonneg_right hvol (by positivity))).trans_eq (by ring)
    filter_upwards [ae_restrict_mem (window_open q.opened (h • u)).measurableSet] with x hx
    obtain ⟨_,h₆,h₇⟩ := p.weights b hh (subset_closure hx.1) (subset_closure hx.2)
    have h₈ : |chordLoss a T M h u x| ≤ A*h*P*g :=
      h₆.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg u)) (by decide : 3 ≤ 6))
        (by positivity)) hg.le)
    rw [Real.norm_eq_abs,show V x*chordLoss a T M h u x + chordLinear a T M h u x =
      (V x-1)*chordLoss a T M h u x + (chordLoss a T M h u x+chordLinear a T M h u x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₈ (abs_nonneg _)) h₇
  have h₀ := hd h hh u
  change |∫ x in W, V x*chordLoss a T M h u x| ≤ (A*B+J*volume.real U+D)*h^2*P*g
  change |∫ x in W, chordLinear a T M h u x| ≤ D*h^2*P*g at h₀
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp h₀]

end TransportChord
end SinkhornBoundary
