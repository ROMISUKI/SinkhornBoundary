module

public import Formalization.SinkhornBoundary.Pullback

/-! ## Centered values and uniform trial estimates in source coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B h m : ℝ}
  {D : closure U × closure U → ℝ} {a : closure U → ℝ}

def logValue (U : Set E) (f : E → ℝ) (a q : closure U → ℝ) :=
  2*(∫ x, f x*log (a x/q x) ∂domainVolume U)

def trialValue (U : Set E) (f : E → ℝ) (K : closure U → closure U → ℝ)
    (b q : closure U → ℝ) :=
  logValue U f b q + (∫ x in U, f x) - ∫ x, b x*row (domainVolume U) K b x ∂domainVolume U

theorem logValue_sub (hf : DomainDensity U f) {a q : closure U → ℝ}
    (ha : Continuous a) (hp : ∀ x, 0 < a x) (hq : Continuous q) (hr : ∀ x, 0 < q x) :
    logValue U f a q = 2*(∫ x : closure U, f x*log (a x) ∂domainVolume U) -
      2*(∫ x : closure U, f x*log (q x) ∂domainVolume U) := by
  let := domain_finite hf.bounded.isCompact_closure
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have hc : Continuous (fun x : closure U => f x) := continuousOn_iff_continuous_domRestrict.mp hf.cont
  have ia : Integrable (fun x : closure U => f x*log (a x)) (domainVolume U) :=
    compact_int (hc.mul (ha.log fun _ => (hp _).ne'))
  have iq : Integrable (fun x : closure U => f x*log (q x)) (domainVolume U) :=
    compact_int (hc.mul (hq.log fun _ => (hr _).ne'))
  rw [logValue,← mul_sub,← integral_sub ia iq]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [log_div (hp x).ne' (hr x).ne',mul_sub]

theorem CubicCost.uniform_value (d : CubicCost D c L B) (hf : DomainDensity U f)
    (hr : RegularBoundary U) (hm : 0 < m) {q : closure U → ℝ}
    (hq : Continuous q) (hp : ∀ x, 0 < q x) :
    ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∃ a, Scales (domainVolume U) (symmetricKernel D h) (fun x => f x) a ∧
        ∀ b : closure U → ℝ, Continuous b → (∀ x, m ≤ b x) →
        0 ≤ logValue U f a q - trialValue U f (symmetricKernel D h) b q ∧
        logValue U f a q - trialValue U f (symmetricKernel D h) b q ≤
          R * ∫ x, (b x*row (domainVolume U) (symmetricKernel D h) b x-f x)^2 ∂domainVolume U := by
  have hg := gaussianFactor_pos E
  obtain ⟨r,hr',R,hR,hu⟩ := domain_trial hf.opened hf.bounded hf.ne hr (lt_min d.cpos hg)
    (hg.trans_le (le_max_right L _)) hm (continuousOn_univ.mp hf.lift.cont)
      (fun x => hf.pos _ x.property)
  refine ⟨R,hR,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr'] with h hh
  obtain ⟨a,ha,ht⟩ := hu h hh.1 hh.2 _ (d.gaussian hh.1) (gibbs_swap _ _ _)
  refine ⟨a,ha,fun b hb hb' => ?_⟩
  have he : logValue U f a q - trialValue U f (symmetricKernel D h) b q =
      trialGain (domainVolume U) (symmetricKernel D h) (fun x => f x) a b := by
    rw [trialValue,logValue_sub hf ha.cont ha.pos hq hp,
      logValue_sub hf hb (fun x => hm.trans_le (hb' x)) hq hp,trialGain,domain_integral U f]
    ring
  rw [he]
  exact ht b hb hb'

namespace GradientMap

variable (p : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
include p hf hg

theorem highF_difference (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
    (hh : 0 < h) (ha : Scales (domainVolume U) (symmetricKernel (directed U Φ T) h)
      (fun x => f x) a) :
    let μ := liftedLaw U f
    logValue U f a (bulkScale U f M) - domainF h U V f g =
      (transportCost (h^2) (symmetrize (directed U Φ T)) μ μ).toReal/h^2 -
      (transportCost (h^2) (directed U Φ T) μ μ).toReal/h^2 := by
  let := domain_finite hf.bounded.isCompact_closure
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  let := hf.prob
  obtain ⟨hw,he⟩ := p.reduction hf hp
  have hfin : euclideanW2Sq (law volume U f) (law volume V g) ≠ ∞ := hw ▸ ENNReal.ofReal_ne_top
  have hv' := (hf.lift.symmetric_test (sq_pos_of_pos hh) p.cubic.cont p.cubic.nonneg ha).2
  dsimp only [domainF,logValue,liftedLaw]
  rw [p.bulk_identity hf hg hv hp ha.cont ha.pos,he,ENNReal.toReal_add hfin
    (cost_finite _ _ (liftedLaw U f)),hv']
  unfold liftedLaw
  ring

/-- Equation (highF), with a scaling produced by the theorem and a signed
error. The second bound is uniform over all positive continuous trials
with the prescribed lower bound. -/
theorem highF (hr : RegularBoundary U) (hv : T '' U = V)
    (hp : (law volume U f).map T = law volume V g) (hm : 0 < m) :
    ∃ C ≥ 0, ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      let K := symmetricKernel (directed U Φ T) h
      let q := bulkScale U f M
      ∃ a, Scales (domainVolume U) K (fun x => f x) a ∧
        0 ≤ logValue U f a q - domainF h U V f g ∧
        logValue U f a q - domainF h U V f g ≤ C*h^2 ∧
        ∀ b : closure U → ℝ, Continuous b → (∀ x, m ≤ b x) →
          -C*h^2 ≤ domainF h U V f g - trialValue U f K b q ∧
          domainF h U V f g - trialValue U f K b q ≤
            R * ∫ x, (b x*row (domainVolume U) K b x-f x)^2 ∂domainVolume U := by
  obtain ⟨C,hC,he⟩ := p.cubic.estimate hf.opened hf.bounded hf.ne hr hf.lift
  obtain ⟨R,hR,ht⟩ := p.cubic.uniform_value hf hr hm (p.bulk_cont hf) (p.bulk_pos hf)
  refine ⟨C,hC,R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,he,ht] with h hh h₁ h₂
  obtain ⟨a,ha,hu⟩ := h₂
  have hb := p.highF_difference hf hg hv hp (show 0 < h from hh) ha
  have hl := h₁.1.trans_eq hb.symm
  have hd := hb.trans_le h₁.2
  refine ⟨a,ha,hl,hd,fun b hc hm' => ?_⟩
  obtain ⟨h₃,h₄⟩ := hu b hc hm'
  constructor <;> linarith only [hl,hd,h₃,h₄]

end GradientMap

theorem squared_cubic (X : Type*) [MetricSpace X] : CubicCost (squaredDist (Y := X)) 1 1 0 := by
  refine ⟨by unfold squaredDist; fun_prop,zero_lt_one,zero_lt_one,le_rfl,
    fun _ _ => by simp [squaredDist],fun _ _ => by simp [squaredDist],fun x y => ?_⟩
  simp only [squaredDist,symmetrize,Prod.swap_prod_mk,dist_comm y x]
  ring_nf
  simp

theorem symm_squared (X : Type*) [MetricSpace X] :
    symmetrize (squaredDist (Y := X)) = squaredDist := by
  ext z
  simp only [symmetrize,squaredDist,Prod.fst_swap,Prod.snd_swap,dist_comm z.2 z.1]
  ring

theorem DomainDensity.self_value (hf : DomainDensity U f) (hh : 0 < h)
    (ha : Scales (domainVolume U) (symmetricKernel squaredDist h) (fun x => f x) a) :
    domainF h U U f f = logValue U f a (fun x => √(f x)) := by
  let := domain_finite hf.bounded.isCompact_closure
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have d := squared_cubic (closure U)
  have he := (hf.lift.symmetric_test (sq_pos_of_pos hh) d.cont d.nonneg ha).2
  rw [symm_squared,entropy,setIntegral_univ,domain_integral U (fun x => f x*log (f x))] at he
  have hc : Continuous (fun x : closure U => f x) := continuousOn_iff_continuous_domRestrict.mp hf.cont
  have hg : (∫ x : closure U, f x*log (√(f x)) ∂domainVolume U) = entropy volume U f / 2 := by
    rw [domain_integral U (fun x => f x*log (√(f x))),entropy,← integral_div]
    refine setIntegral_congr_fun hf.opened.measurableSet fun x hx => ?_
    rw [log_sqrt (hf.pos _ (subset_closure hx)).le,mul_div_assoc]
  dsimp only [domainF]
  rw [hf.self_pull.1,hf.self_pull.2,ENNReal.toReal_zero,sub_zero,
    logValue_sub hf ha.cont ha.pos hc.sqrt (fun x => sqrt_pos.mpr (hf.pos _ x.property)),hg]
  unfold liftedLaw entropy
  rw [he]
  ring

theorem DomainDensity.self_trial (hf : DomainDensity U f) (hr : RegularBoundary U) (hm : 0 < m) :
    ∃ R > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      let K := symmetricKernel (squaredDist (Y := closure U)) h
      ∀ b : closure U → ℝ, Continuous b → (∀ x, m ≤ b x) →
        0 ≤ domainF h U U f f - trialValue U f K b (fun x => √(f x)) ∧
        domainF h U U f f - trialValue U f K b (fun x => √(f x)) ≤
          R * ∫ x, (b x*row (domainVolume U) K b x-f x)^2 ∂domainVolume U := by
  have hc : Continuous (fun x : closure U => f x) := continuousOn_iff_continuous_domRestrict.mp hf.cont
  obtain ⟨R,hR,ht⟩ := (squared_cubic (closure U)).uniform_value hf hr hm hc.sqrt
    (fun x => sqrt_pos.mpr (hf.pos _ x.property))
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht] with h hh he
  obtain ⟨a,ha,hu⟩ := he
  rw [hf.self_value hh ha]
  exact hu

end SinkhornBoundary
