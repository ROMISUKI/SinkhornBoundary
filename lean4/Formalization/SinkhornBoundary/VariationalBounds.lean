module

public import Formalization.SinkhornBoundary.Relative

/-! ## The unconstrained lower bound and the unperturbed test plan -/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {P Q : Measure (ℝ × ℝ)} {W D : ℝ × ℝ → ℝ} {ρ a p : ℝ → ℝ} {L h : ℝ}

theorem kl_tilt_lower [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hk : klDiv Q P ≠ ∞) (hi : Integrable W Q)
    (he : Integrable (fun z => exp (-W z)) P) :
    (∫ z, 1-exp (-W z) ∂P) ≤ (klDiv Q P).toReal + ∫ z, W z ∂Q := by
  obtain ⟨ha, ht⟩ := klDiv_ne_top_iff.mp hk
  have hj : Integrable (fun z => -W z) Q := hi.neg
  let := isProbabilityMeasure_tilted he
  have ha' := ha.trans (absolutelyContinuous_tilted he)
  have hn := ENNReal.toReal_nonneg (a := klDiv Q (P.tilted (fun z => -W z)))
  rw [toReal_klDiv_of_measure_eq ha' (by simp), integral_llr_tilted_right ha hj he ht,
    integral_neg] at hn
  rw [toReal_klDiv_of_measure_eq ha (by simp), integral_sub (integrable_const _) he,
    integral_const, probReal_univ, smul_eq_mul]
  linarith [log_le_sub_one_of_pos (integral_exp_pos he)]

theorem selfPlan_integral (ha : GaussianScaling (seg L) h ρ a) (hh : 0 < h)
    (F : ℝ × ℝ → ℝ) :
    (∫ z, F z ∂selfPlan L h a) =
      ∫ z, CompactKernel.pair (gaussian h) a z * F z ∂(dx L).prod (dx L) := by
  have hk : CompactKernel (seg L) (gaussian h) := gaussian_compactKernel hh isCompact_Icc
  have hm := (hk.pair_int (μ := volume) ha.cont).aemeasurable.ennreal_ofReal
  rw [selfPlan, scaledPlan, integral_withDensity_eq_integral_toReal_smul₀ hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top), dx, Measure.prod_restrict]
  apply setIntegral_congr_fun (hk.meas.prod hk.meas)
  intro z hz
  have hp : 0 ≤ CompactKernel.pair (gaussian h) a z :=
    mul_nonneg (ha.pos _ hz.1).le (mul_nonneg (gaussian_pos hh _ _).le (ha.pos _ hz.2).le)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hp]

theorem selfPlan_swap (ha : GaussianScaling (seg L) h ρ a) (hh : 0 < h)
    (F : ℝ × ℝ → ℝ) : (∫ z, F z.swap ∂selfPlan L h a) = ∫ z, F z ∂selfPlan L h a := by
  rw [selfPlan_integral ha hh, selfPlan_integral ha hh]
  conv_rhs => rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  simp only [CompactKernel.pair, Prod.fst_swap, Prod.snd_swap, gaussian_symm h z.2 z.1]
  ring

theorem selfPlan_skew (ha : GaussianScaling (seg L) h ρ a) (hh : 0 < h)
    (D : ℝ × ℝ → ℝ) (p : ℝ → ℝ) :
    ∫ z, V D p h z ∂selfPlan L h a = 0 := by
  have ht := selfPlan_swap ha hh (V D p h)
  have hs (z : ℝ × ℝ) : V D p h z.swap = -V D p h z := by
    simp only [V, skewCost, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
    ring
  simp_rw [hs, integral_neg] at ht
  exact eq_zero_of_neg_eq ht

theorem perturb_cont (hc : ContinuousOn D (seg L ×ˢ seg L)) (hp : ContinuousOn p (seg L)) (h : ℝ) :
    ContinuousOn (U D h) (seg L ×ˢ seg L) ∧ ContinuousOn (V D p h) (seg L ×ˢ seg L) := by
  have hs := hc.comp continuous_swap.continuousOn
    (show MapsTo Prod.swap (seg L ×ˢ seg L) (seg L ×ˢ seg L) from fun _ hz => ⟨hz.2,hz.1⟩)
  have h₁ := hp.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.1)
  have h₂ := hp.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.2)
  have ht : ContinuousOn squareCost (seg L ×ˢ seg L) := by unfold squareCost; fun_prop
  exact ⟨(((hc.add hs).div_const 2).sub ht).div_const _,
    (((hc.sub hs).div_const 2).div_const _).sub ((h₁.sub h₂).div_const 2)⟩

theorem GaussianScaling.variational_bounds (ha : GaussianScaling (seg L) h ρ a)
    (hp : Density volume (seg L) ρ) (hh : 0 < h)
    (hc : ContinuousOn D (seg L ×ˢ seg L)) (hd : ∀ z ∈ seg L ×ˢ seg L, 0 ≤ D z)
    (hP : ContinuousOn p (seg L)) :
    let μ := intervalLaw L ρ
    let gap := (transportCost (h^2) D μ μ).toReal / h^2 - (entropicCost (h^2) μ μ).toReal / h^2
    (∫ z, 1-exp (-perturb D p h z) ∂selfPlan L h a) ≤ gap ∧
      gap ≤ ∫ z, U D h z ∂selfPlan L h a := by
  have he := ha.relative hp hh hc hd hP
  have hq : Coupling (intervalLaw L ρ) (intervalLaw L ρ) (selfPlan L h a) := (ha.value hh hp).1
  let := hq.prob
  have hs := hp.coupling_ae hq
  obtain ⟨hu, hv⟩ := perturb_cont hc hP h
  have hw : ContinuousOn (perturb D p h) (seg L ×ˢ seg L) := hu.add hv
  constructor
  · apply he.2
    rintro r ⟨Q,hQ,hk,rfl⟩
    let := hQ.prob
    exact kl_tilt_lower hk (integrable_compact_ae (hp.compact.prod hp.compact) hw
      (hp.coupling_ae hQ)) (integrable_compact_ae (hp.compact.prod hp.compact) hw.neg.rexp hs)
  · apply he.1
    refine ⟨_, hq, by simp, ?_⟩
    have iu := integrable_compact_ae (hp.compact.prod hp.compact) hu hs
    have iv := integrable_compact_ae (hp.compact.prod hp.compact) hv hs
    rw [klDiv_self, ENNReal.toReal_zero, zero_add]
    unfold perturb
    rw [integral_add iu iv, selfPlan_skew ha hh, add_zero]

end SinkhornBoundary
