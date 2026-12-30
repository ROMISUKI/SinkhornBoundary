module

public import Formalization.SinkhornBoundary.StepControl
public import Formalization.SinkhornBoundary.WindowMass

/-! ## From displacement coordinates to the two estimates of the freezing lemma -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory Module
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {a f Φ : E → ℝ}
  {v : ℝ → E → ℝ} {x : E} {c h N r : ℝ} {K L : ℝ≥0} {k : ℕ}

def chordKernel (U : Set E) (T : E → E) (h : ℝ) (x y : closure U) :=
  gaussianFactor E*exp (-⟪T y-T x,(y:E)-x⟫/h^2)/h^finrank ℝ E

theorem chord_kernel_cross (U : Set E) (Φ : E → ℝ) (T : E → E) (hh : 0 < h) :
    symmetricKernel (directed U Φ T) h = chordKernel U T h := by
  ext x y
  rw [symmetricKernel,gibbs,symmetrize_directed,sub_eq_add_neg,exp_add,shift_exp E hh,
    chordKernel,show T y-T x = -(T x-T y) by abel,show (y:E)-x = -((x:E)-y) by abel,
    inner_neg_left,inner_neg_right,neg_neg]
  ring

theorem chord_kernel_self (U : Set E) (hh : 0 < h) :
    symmetricKernel (squaredDist (Y := closure U)) h = chordKernel U id h := by
  ext x y
  rw [symmetricKernel,gibbs,symm_squared,squaredDist,sub_eq_add_neg,exp_add,shift_exp E hh,
    chordKernel,id_eq,id_eq,real_inner_self_eq_norm_sq,dist_comm,Subtype.dist_eq,dist_eq_norm]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def trialRow (U : Set E) (T : E → E) (a : E → ℝ) (v : ℝ → E → ℝ) (h : ℝ) (x : closure U) :=
  let b := wallTrial U (fun x => a x) v h
  b x * row (domainVolume U) (chordKernel U T h) b x

theorem trialRow_eq (ho : IsOpen U) (hh : 0 < h) (T : E → E) (a : E → ℝ) (v : ℝ → E → ℝ)
    (x : closure U) :
    trialRow U T a v h x = gaussianFactor E * stepIntegral U h (variablePair a T v h) x := by
  dsimp only [trialRow,wallTrial,row,chordKernel]
  rw [domain_integral U (fun y => gaussianFactor E*exp (-⟪T y-T x,y-x⟫/h^2)/h^finrank ℝ E *
    (a y*v h y)),step_integral ho hh,← integral_div,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [variablePair,chordWeight,mixedWeight,chordEnergy,smul_inv_smul₀ hh.ne',add_sub_cancel,
    real_inner_smul_right]
  rw [show -(h⁻¹ * ⟪T y-T x,y-(x:E)⟫ / h) = -⟪T y-T x,y-(x:E)⟫/h^2 by ring]
  ring

theorem WallMetric.frozen_step (m : WallMetric U M c) (hf : DomainDensity U f) (hx : x ∈ closure U)
    (v : ℝ → E → ℝ) (h : ℝ) :
    gaussianFactor E * stepIntegral U h (frozenPair (bulkAmplitude f M) M v h) x =
      f x*frozenRow U M v h x := by
  rw [stepIntegral,← integral_indicator (step_meas hf.opened h x),frozenRow,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hy : x+h • u ∈ U
  · rw [indicator_of_mem (show u ∈ {u | x+h • u ∈ U} from hy),actualPair,indicator_of_mem hy]
    simp only [frozenPair,endWeight,leftWeight,m.amplitude_sq hf hx,localEnergy,frozenGaussian]
    ring
  rw [indicator_of_notMem (show u ∉ {u | x+h • u ∈ U} from hy),actualPair,indicator_of_notMem hy]
  ring

namespace TransportChord

variable (p : TransportChord U T M c K) (q : Tube U k r) (hf : DomainDensity U f)
  (l : NormalLayer U (wallLength U M) r v) (hl : LipschitzOnWith L f (closure U))
include p q l

theorem step_mass (hb : Bornology.IsBounded U) (b : AmplitudeBound U a K N) :
    ∃ A ≥ 0, ∀ h, 0 < h →
      |(∫ x in U, stepIntegral U h (variablePair a T v h) x) -
        (∫ x in U, stepIntegral U h (frozenPair a M v h) x)| ≤ A*h^2 := by
  obtain ⟨A,hA,he⟩ := p.window_mass b q hb l
  have hc := p.metric.cpos
  have hr := radial_mass_pos E (half_pos hc)
  refine ⟨A*exp ((↑(6:ℕ):ℝ)^2/(2*c))*radialMass E (c/2),by positivity,fun h hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := p.pairs_cont b.cont (l.cont h hh)
  rw [step_mean_identity q.opened hb hh h₁ h₂,← setIntegral_univ]
  simp_rw [pair_loss]
  exact (poly_integral hc (mul_nonneg hA (sq_nonneg h)) 6 _ (.of_forall (he h hh))).trans_eq
    (by ring)

include hf hl

theorem frozen_control :
    let G := fun h x => gaussianFactor E * stepIntegral U h (frozenPair (bulkAmplitude f M) M v h) x
    ∃ d > 0, ∃ A ≥ 0, ∃ B ≥ 0, ∀ h, 0 < h →
      (∀ x ∈ closure U, |G h x - f x| ≤ A*h*exp (-d*(depth U x/h))) ∧
      |(∫ x in U, G h x) - (∫ x in U, f x)| ≤ B*h^2 := by
  obtain ⟨d,hd,B,hB,he⟩ := l.frozen_row p.metric q hf.bounded
  obtain ⟨A,hA⟩ := hf.bounded.isCompact_closure.exists_bound_of_continuousOn hf.cont
  obtain ⟨x,hx⟩ := hf.ne
  have ha := (norm_nonneg _).trans (hA x (subset_closure hx))
  obtain ⟨D,hD,hg⟩ := q.depth_integral hf.bounded hd
  obtain ⟨_,hb⟩ := p.metric.amplitude_lip hf hl
  refine ⟨d,hd,A*B,by positivity,A*B*D,by positivity,fun h hh => ?_⟩
  let F := frozenPair (bulkAmplitude f M) M v h
  have H (x : E) (hx : x ∈ closure U) :
      |gaussianFactor E * stepIntegral U h F x - f x| ≤ A*B*h*exp (-d*(depth U x/h)) := by
    rw [show gaussianFactor E * stepIntegral U h F x = f x*frozenRow U M v h x from
      p.metric.frozen_step hf hx _ _,← mul_sub_one,abs_mul]
    exact (mul_le_mul (hA _ hx) (he h hh x hx) (abs_nonneg _) ha).trans_eq (by ring)
  refine ⟨H,?_⟩
  have hi : IntegrableOn (stepIntegral U h F) U :=
    step_int_outer hf.opened hf.bounded hh (p.pairs_cont hb.continuousOn (l.cont _ hh)).2
  have hj : IntegrableOn f U := (hf.cont.integrableOn_compact hf.bounded.isCompact_closure).mono_set
    subset_closure
  have hc : Continuous (fun x => exp (-d*(depth U x/h))) :=
    continuous_exp.comp (continuous_const.mul ((depth_cont U).div_const h))
  have hm : IntegrableOn (fun x => exp (-d*(depth U x/h))) U :=
    (hc.continuousOn.integrableOn_compact hf.bounded.isCompact_closure).mono_set subset_closure
  rw [← integral_sub (hi.const_mul _) hj,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (hm.const_mul (A*B*h)) ?_).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hg h hh) (by positivity)).trans_eq (by ring)
  exact (ae_restrict_mem hf.opened.measurableSet).mono fun x hx => H x (subset_closure hx)

theorem freeze :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ h, 0 < h →
      let R := trialRow U T (bulkAmplitude f M) v h
      (∀ x : closure U, |R x-f x| ≤ A*h) ∧
      |(∫ x, R x ∂domainVolume U) - ∫ x in U, f x| ≤ B*h^2 := by
  obtain ⟨_,ha⟩ := p.metric.amplitude_lip hf hl
  obtain ⟨N,b⟩ := amplitude_bound hf.bounded ha K
  obtain ⟨A,hA,hr⟩ := p.step_difference b hf.opened hf.bounded l
  obtain ⟨B,hB,hm⟩ := p.step_mass q l hf.bounded b
  obtain ⟨d,hd,D,hD,J,hJ,hg⟩ := p.frozen_control q hf l hl
  have hw := gaussianFactor_pos E
  refine ⟨gaussianFactor E*A+D,by positivity,gaussianFactor E*B+J,by positivity,fun h hh => ?_⟩
  dsimp only
  simp_rw [trialRow_eq hf.opened hh]
  let a := bulkAmplitude f M
  let F := variablePair a T v h
  let G := frozenPair a M v h
  constructor
  · intro x
    apply (abs_sub_le _ (gaussianFactor E*stepIntegral U h G x) _).trans
    rw [← mul_sub,abs_mul,abs_of_pos hw,add_mul,mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (hr h hh _ x.property) hw.le) ?_
    exact ((hg _ hh).1 _ x.property).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
        (div_nonneg (depth_nonneg _ _) hh.le))))
  rw [domain_integral U (fun x => gaussianFactor E*stepIntegral U h F x)]
  apply (abs_sub_le _ (∫ x in U, gaussianFactor E*stepIntegral U h G x) _).trans
  rw [add_mul,mul_assoc]
  refine add_le_add ?_ (hg _ hh).2
  rw [integral_const_mul,integral_const_mul,← mul_sub,abs_mul,abs_of_pos hw]
  exact mul_le_mul_of_nonneg_left (hm _ hh) hw.le

end TransportChord
end SinkhornBoundary
