module

public import Formalization.SinkhornBoundary.Value

/-! ## Symmetrization of the continuous entropic minimum

The nonsymmetric Gibbs kernel need not have the given marginals. Its
total mass, with the symmetric scaling held fixed, controls the decrease
of the value. The symmetric coupling itself gives the opposite inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {X : Type*}

def symmetrize (D : X × X → ℝ) (z : X × X) := (D z + D z.swap)/2
def gibbs (D : X × X → ℝ) (ε κ : ℝ) (x y : X) := exp (-(D (x,y))/ε-κ)

variable [MeasurableSpace X]

theorem entropy_lower {μ Q : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    {f : X → ℝ} (hk : klDiv Q μ ≠ ∞) (hi : Integrable f Q)
    (he : Integrable (fun z => exp (f z)) μ) :
    (∫ z, f z ∂Q) + 1 - (∫ z, exp (f z) ∂μ) ≤ (klDiv Q μ).toReal := by
  obtain ⟨ha,ht⟩ := klDiv_ne_top_iff.mp hk
  let := isProbabilityMeasure_tilted he
  have h := ENNReal.toReal_nonneg (a := klDiv Q (μ.tilted f))
  rw [toReal_klDiv_of_measure_eq (ha.trans (absolutelyContinuous_tilted he)) (by simp),
    integral_llr_tilted_right ha hi he ht] at h
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  linarith only [h,log_le_sub_one_of_pos (integral_exp_pos he)]

theorem cost_finite (ε : ℝ) (D : X × X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    transportCost ε D μ μ ≠ ∞ := by
  have h : Coupling μ μ (μ.prod μ) := ⟨inferInstance,Measure.fst_prod,Measure.snd_prod⟩
  apply ne_top_of_le_ne_top _ (iInf₂_le _ h)
  simp [objective]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {ρ a : X → ℝ} {D : X × X → ℝ} {ε κ : ℝ}

theorem compact_int {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ}
    (hc : Continuous f) : Integrable f ν :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem symm_cont (hd : Continuous D) : Continuous (symmetrize D) :=
  (hd.add (hd.comp continuous_swap)).div_const _

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem gibbs_cont (hd : Continuous D) (ε κ : ℝ) :
    Continuous (fun z : X × X => gibbs D ε κ z.1 z.2) :=
  ((hd.neg.div_const _).sub continuous_const).rexp

omit [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem gibbs_swap (D : X × X → ℝ) (ε κ : ℝ) (x y : X) :
    gibbs (symmetrize D) ε κ x y = gibbs (symmetrize D) ε κ y x := by
  simp only [gibbs,symmetrize,Prod.swap_prod_mk,add_comm]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem gibbs_symm_kernel (hd : Continuous D) (ε κ : ℝ) :
    CompactKernel univ (gibbs (symmetrize D) ε κ) :=
  ⟨isCompact_univ,(gibbs_cont (symm_cont hd) ε κ).continuousOn,
    fun _ _ _ _ => (exp_pos _).le,fun x _ y _ => gibbs_swap D ε κ x y⟩

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem pair_continuous (hd : Continuous D) (ha : Continuous a) (ε κ : ℝ) :
    Continuous (CompactKernel.pair (gibbs D ε κ) a) :=
  (ha.comp continuous_fst).mul ((gibbs_cont hd ε κ).mul (ha.comp continuous_snd))

namespace Density

variable (p : Density μ univ ρ)
include p

theorem dual_lower (hε : 0 < ε) (hd : Continuous D) (hn : ∀ z, 0 ≤ D z)
    (ha : Continuous a) (hp : ∀ x, 0 < a x) (κ : ℝ) :
    2*(∫ x, ρ x*log (a x) ∂μ) - 2*entropy μ univ ρ - κ + 1 -
        (∫ z, CompactKernel.pair (gibbs D ε κ) a z ∂μ.prod μ) ≤
      (transportCost ε D (law μ univ ρ) (law μ univ ρ)).toReal / ε := by
  let ν := law μ univ ρ
  let : IsProbabilityMeasure ν := p.prob
  let f := logTilt D ρ a ε κ
  let w := fun x => log (a x)-log (ρ x)
  have hr := continuousOn_univ.mp p.cont
  have hpos (x) := p.pos x (mem_univ _)
  have hw : Continuous w := (ha.log fun _ => (hp _).ne').sub (hr.log fun _ => (hpos _).ne')
  have hf : Continuous f :=
    ((hw.comp continuous_fst).add (hw.comp continuous_snd)).add
      ((hd.neg.div_const _).sub continuous_const)
  have hi : Integrable (fun z => exp (f z)) (ν.prod ν) := compact_int hf.rexp
  have hmass : (∫ z, exp (f z) ∂ν.prod ν) =
      ∫ z, CompactKernel.pair (gibbs D ε κ) a z ∂μ.prod μ := by
    rw [integral_prod _ hi,integral_prod _ (compact_int (pair_continuous hd ha _ _))]
    unfold ν
    rw [p.integral,setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    rw [p.integral,setIntegral_univ,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [f,logTilt,CompactKernel.pair,gibbs]
    rw [exp_add,exp_add,exp_sub,exp_sub,exp_log (hp x),exp_log (hp y),
      exp_log (hpos x),exp_log (hpos y)]
    have := hpos x
    have := hpos y
    field_simp
  have hw' : (∫ x, w x ∂ν) = (∫ x, ρ x*log (a x) ∂μ) - entropy μ univ ρ := by
    unfold ν entropy
    rw [p.integral,setIntegral_univ,setIntegral_univ,← integral_sub
      (compact_int (show Continuous (fun x => ρ x*log (a x)) from hr.mul
        (ha.log fun _ => (hp _).ne'))) (compact_int (show Continuous (fun x => ρ x*log (ρ x))
        from hr.mul (hr.log fun _ => (hpos _).ne')))]
    exact integral_congr_ae (.of_forall fun x => mul_sub _ _ _)
  rw [le_div_iff₀ hε,← ENNReal.ofReal_le_iff_le_toReal (cost_finite ε D ν)]
  refine le_iInf₂ fun Q hQ => ?_
  let := hQ.prob
  by_cases hk : klDiv Q (ν.prod ν) = ∞
  · simp [objective,hk,(ENNReal.ofReal_pos.mpr hε).ne']
  obtain ⟨hfin,hval⟩ := objective_real (D := D) (Q := Q) hε (.of_forall hn) hk
  rw [ENNReal.ofReal_le_iff_le_toReal hfin,hval]
  have hb := entropy_lower hk (compact_int hf) hi
  have h₁ : Integrable (fun z : X × X => w z.1) Q := compact_int (hw.comp continuous_fst)
  have h₂ : Integrable (fun z : X × X => w z.2) Q := compact_int (hw.comp continuous_snd)
  have h₃ : Integrable (fun z => -D z/ε) Q := compact_int (hd.neg.div_const ε)
  have he : (∫ z, f z ∂Q) =
      (∫ x, w x ∂ν) + (∫ x, w x ∂ν) + (-(∫ z, D z ∂Q)/ε-κ) := by
    change (∫ z, w z.1+w z.2+(-D z/ε-κ) ∂Q) = _
    have h₄ : Integrable (fun z => -D z/ε-κ) Q := h₃.sub (integrable_const _)
    rw [integral_add (h₁.fun_add h₂) h₄,integral_add h₁ h₂,
      integral_sub h₃ (integrable_const _),integral_div,integral_neg,integral_const,
      probReal_univ,smul_eq_mul,one_mul,hQ.integral_left (compact_int hw),
      hQ.integral_right (compact_int hw)]
  rw [he,hw',hmass] at hb
  have hb' := mul_le_mul_of_nonneg_left hb hε.le
  field_simp at hb'
  linarith only [hb']

theorem symmetric_test (hε : 0 < ε) (hd : Continuous D) (hn : ∀ z, 0 ≤ D z)
    (ha : Scales μ (gibbs (symmetrize D) ε κ) ρ a) :
    let ν := law μ univ ρ
    (transportCost ε D ν ν).toReal ≤ (transportCost ε (symmetrize D) ν ν).toReal ∧
    (transportCost ε (symmetrize D) ν ν).toReal / ε =
      2*(∫ x, ρ x*log (a x) ∂μ) - 2*entropy μ univ ρ - κ := by
  let K := gibbs (symmetrize D) ε κ
  let P := scaledPlan μ univ K a
  have hd' (z : X × X) (_ : z ∈ univ ×ˢ univ) : 0 ≤ symmetrize D z :=
    div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num)
  obtain ⟨hP,hopt,hfin,hval⟩ := p.value (κ := κ) hε (symm_cont hd).continuousOn hd'
    (gibbs_symm_kernel hd ε κ) (fun _ _ _ _ => rfl) ha.cont.continuousOn (fun x _ => ha.pos x)
    (fun x _ => by rw [Measure.restrict_univ]; exact ha.eq x)
  rw [setIntegral_univ] at hval
  let : IsProbabilityMeasure P := hP.prob
  have hi := (pair_continuous (symm_cont hd) ha.cont ε κ).measurable.ennreal_ofReal
  have hswap : (∫ z, D z.swap ∂P) = ∫ z, D z ∂P := by
    unfold P scaledPlan
    rw [Measure.restrict_univ,integral_withDensity_eq_integral_toReal_smul hi
      (.of_forall fun _ => ENNReal.ofReal_lt_top),integral_withDensity_eq_integral_toReal_smul hi
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    conv_rhs => rw [← integral_prod_swap]
    apply integral_congr_ae
    filter_upwards with z
    have hx : CompactKernel.pair K a z = CompactKernel.pair K a z.swap := by
      simp only [CompactKernel.pair,Prod.fst_swap,Prod.snd_swap,K,gibbs_swap D ε κ z.2 z.1]
      ring
    rw [hx]
  have he : ∫ z, symmetrize D z ∂P = ∫ z, D z ∂P := by
    have hj : Integrable (fun z : X × X => D z.swap) P := compact_int (hd.comp continuous_swap)
    unfold symmetrize
    rw [integral_div,integral_add (compact_int hd) hj,hswap]
    ring
  refine ⟨ENNReal.toReal_mono hfin ?_,hval⟩
  rw [hopt]
  refine iInf₂_le_of_le P hP ?_
  unfold objective
  rw [he]

end Density
end SinkhornBoundary
