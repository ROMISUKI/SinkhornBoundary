module

public import Formalization.NonAffineSinkhorn.Entropy

/-! Passing from signed row/column identities to couplings with finite KL. -/
@[expose] public noncomputable section
open MeasureTheory InformationTheory Set Filter Real
open scoped ENNReal

namespace NonAffineSinkhorn

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {q c : X × Y → ℝ}

def weighted (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem weighted_integral {f : X → ℝ} (hm : Measurable f)
    (hp : ∀ x, 0 ≤ f x) (g : X → ℝ) :
    (∫ x, g x ∂weighted μ f) = ∫ x, f x * g x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (by simp)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem weighted_rn [SigmaFinite μ] {f : X → ℝ} (hm : Measurable f)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x) :
    (fun x => ((weighted μ f).rnDeriv μ x).toReal) =ᵐ[μ] f := by
  filter_upwards [Measure.rnDeriv_withDensity μ hm.ennreal_ofReal, hp] with x hx h
  rw [weighted, hx, ENNReal.toReal_ofReal h]

theorem weighted_margins [SFinite μ] [SFinite ν] {f : X → ℝ} {g : Y → ℝ}
    (hm : Measurable q) (hp : ∀ z, 0 ≤ q z)
    (hr : ∀ᵐ x ∂μ, Integrable (fun y => q (x,y)) ν ∧ (∫ y, q (x,y) ∂ν) = f x)
    (hc : ∀ᵐ y ∂ν, Integrable (fun x => q (x,y)) μ ∧ (∫ x, q (x,y) ∂μ) = g y) :
    Margins (weighted μ f) (weighted ν g) (weighted (μ.prod ν) q) := by
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, weighted, withDensity_apply _ (measurable_fst hs),
      show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) from by ext; simp,
      setLIntegral_prod _ hm.ennreal_ofReal.aemeasurable, Measure.restrict_univ, weighted,
      withDensity_apply _ hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hr] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal hx.1 (ae_of_all _ fun y => hp _), hx.2]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs, weighted, withDensity_apply _ (measurable_snd hs),
      show Prod.snd ⁻¹' s = (univ : Set X) ×ˢ s from by ext; simp,
      setLIntegral_prod_symm _ hm.ennreal_ofReal.aemeasurable, Measure.restrict_univ, weighted,
      withDensity_apply _ hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hc] with y hy
    rw [← ofReal_integral_eq_lintegral_ofReal hy.1 (ae_of_all _ fun x => hp _), hy.2]

@[simp] theorem weighted_one (μ : Measure X) : weighted μ (fun _ => 1) = μ := by
  simp [weighted]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

structure Bistochastic (μ : Measure X) (ν : Measure Y) (q : X × Y → ℝ) : Prop where
  meas : Measurable q
  nonneg : ∀ z, 0 ≤ q z
  row : ∀ᵐ x ∂μ, Integrable (fun y => q (x,y)) ν ∧ (∫ y, q (x,y) ∂ν) = 1
  col : ∀ᵐ y ∂ν, Integrable (fun x => q (x,y)) μ ∧ (∫ x, q (x,y) ∂μ) = 1

theorem Bistochastic.margins (h : Bistochastic μ ν q) :
    Margins μ ν (weighted (μ.prod ν) q) := by
  simpa using weighted_margins (f := fun _ => 1) (g := fun _ => 1) h.meas h.nonneg h.row h.col

theorem Bistochastic.plan (h : Bistochastic μ ν q)
    (hc : Integrable (fun z => q z * c z) (μ.prod ν))
    (hk : Integrable (fun z => klFun (q z)) (μ.prod ν)) :
    FinitePlan μ ν c (weighted (μ.prod ν) q) := by
  have hp := h.margins.prob
  have ha : weighted (μ.prod ν) q ≪ μ.prod ν := withDensity_absolutelyContinuous _ _
  have he := weighted_rn (μ := μ.prod ν) h.meas (ae_of_all _ h.nonneg)
  refine ⟨h.margins, (integrable_rnDeriv_smul_iff ha).mp ?_,
    klDiv_ne_top ha ((integrable_klFun_rnDeriv_iff ha).mp ?_)⟩
  · exact hc.congr (he.symm.mul (EventuallyEq.refl _ _))
  · exact hk.congr (he.symm.fun_comp klFun)

theorem Bistochastic.sandwich {u : X → ℝ} {v : Y → ℝ} {ε : ℝ} (h : Bistochastic μ ν q)
    (hc : Integrable (fun z => q z * c z) (μ.prod ν))
    (hk : Integrable (fun z => klFun (q z)) (μ.prod ν))
    (hε : 0 < ε) (hu : Integrable u μ) (hv : Integrable v ν)
    (ht : Integrable (fun z => exp (logTrial c ε u v z)) (μ.prod ν)) :
    0 ≤ cost μ ν c ε - dual μ ν c ε u v ∧
    cost μ ν c ε - dual μ ν c ε u v ≤
      ε * ∫ z, gap (q z) (logTrial c ε u v z) ∂μ.prod ν := by
  have he := weighted_rn (μ := μ.prod ν) h.meas (ae_of_all _ h.nonneg)
  obtain ⟨hl, hh⟩ := cost_sandwich (h.plan hc hk) hε hu hv ht
  refine ⟨hl, hh.trans_eq (congrArg (ε * ·) (integral_congr_ae ?_))⟩
  filter_upwards [he] with z hz
  exact congrArg (fun t => gap t (logTrial c ε u v z)) hz

end NonAffineSinkhorn
