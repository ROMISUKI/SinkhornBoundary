module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Couplings are measures. The reference in `cost` is the product of the prescribed
marginals. `dual_gap` uses the unnormalised trial density; it needs no exact scaling. -/

@[expose] public noncomputable section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace NonAffineSinkhorn

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)}
  {c : X × Y → ℝ} {u : X → ℝ} {v : Y → ℝ} {ε : ℝ}

structure Margins (μ : Measure X) (ν : Measure Y) (γ : Measure (X × Y)) : Prop where
  fst : γ.map Prod.fst = μ
  snd : γ.map Prod.snd = ν

theorem Margins.prob [IsProbabilityMeasure μ] (h : Margins μ ν γ) :
    IsProbabilityMeasure γ := by
  constructor
  have e := congrArg (fun m : Measure X => m univ) h.fst
  simpa [Measure.map_apply measurable_fst] using e

/-- Plans of finite objective. At positive regularisation, singular plans and
plans of infinite entropy have value infinity and never lower a finite infimum. -/
structure FinitePlan (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ)
    (γ : Measure (X × Y)) : Prop extends Margins μ ν γ where
  int : Integrable c γ
  kl : klDiv γ (μ.prod ν) ≠ ∞

def objective (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (ε : ℝ)
    (γ : Measure (X × Y)) : ℝ :=
  (∫ z, c z ∂γ) + ε * (klDiv γ (μ.prod ν)).toReal

def values (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (ε : ℝ) : Set ℝ :=
  objective μ ν c ε '' {γ | FinitePlan μ ν c γ}

def cost (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (ε : ℝ) : ℝ :=
  sInf (values μ ν c ε)

def logTrial (c : X × Y → ℝ) (ε : ℝ) (u : X → ℝ) (v : Y → ℝ) (z : X × Y) : ℝ :=
  u z.1 + v z.2 - c z / ε

def dual (μ : Measure X) (ν : Measure Y) (c : X × Y → ℝ) (ε : ℝ)
    (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  ε * ((∫ x, u x ∂μ) + (∫ y, v y ∂ν) + 1 -
    ∫ z, exp (logTrial c ε u v z) ∂μ.prod ν)

def gap (q l : ℝ) : ℝ := klFun q - q*l - (1 - exp l)

theorem gap_eq {q : ℝ} (hq : 0 ≤ q) (l : ℝ) :
    gap q l = exp l * klFun (q / exp l) := by
  rcases hq.eq_or_lt with he|hp
  · simp [← he, gap, klFun]
  rw [gap, klFun_apply, klFun_apply, log_div hp.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

theorem gap_nonneg {q : ℝ} (hq : 0 ≤ q) (l : ℝ) : 0 ≤ gap q l := by
  rw [gap_eq hq]
  exact mul_nonneg (exp_pos _).le (klFun_nonneg (div_nonneg hq (exp_pos _).le))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem product_plan (hc : Integrable c (μ.prod ν)) : FinitePlan μ ν c (μ.prod ν) :=
  ⟨⟨by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩, hc, by simp⟩

theorem values_nonempty (hc : Integrable c (μ.prod ν)) (ε : ℝ) :
    (values μ ν c ε).Nonempty :=
  ⟨_, μ.prod ν, product_plan hc, rfl⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem FinitePlan.trial_integral (h : FinitePlan μ ν c γ)
    (hu : Integrable u μ) (hv : Integrable v ν) (ε : ℝ) :
    Integrable (logTrial c ε u v) γ ∧
    (∫ z, logTrial c ε u v z ∂γ) =
    (∫ x, u x ∂μ) + (∫ y, v y ∂ν) - (∫ z, c z ∂γ) / ε := by
  have hu' : Integrable u (γ.map Prod.fst) := h.fst.symm ▸ hu
  have hv' : Integrable v (γ.map Prod.snd) := h.snd.symm ▸ hv
  have h₁ := (integrable_map_measure hu'.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hu'
  have h₂ := (integrable_map_measure hv'.aestronglyMeasurable
    measurable_snd.aemeasurable).mp hv'
  refine ⟨(h₁.add h₂).sub (h.int.div_const _), ?_⟩
  unfold logTrial
  erw [integral_sub (h₁.add h₂) (h.int.div_const ε), integral_add h₁ h₂, integral_div,
    ← integral_map measurable_fst.aemeasurable hu'.aestronglyMeasurable,
    ← integral_map measurable_snd.aemeasurable hv'.aestronglyMeasurable, h.fst, h.snd]

theorem dual_gap (h : FinitePlan μ ν c γ) (hε : 0 < ε)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (hk : Integrable (fun z => exp (logTrial c ε u v z)) (μ.prod ν)) :
    objective μ ν c ε γ - dual μ ν c ε u v =
      ε * ∫ z, gap (γ.rnDeriv (μ.prod ν) z).toReal (logTrial c ε u v z) ∂μ.prod ν := by
  let _ := h.toMargins.prob
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp h.kl
  have hkli := (integrable_klFun_rnDeriv_iff hac).mpr hi
  obtain ⟨hl, hle⟩ := h.trial_integral hu hv ε
  have hir := (integrable_rnDeriv_smul_iff hac).mpr hl
  unfold gap objective dual
  erw [integral_sub (hkli.sub hir) ((integrable_const (1 : ℝ)).sub hk),
    integral_sub hkli hir, integral_sub (integrable_const _) hk, integral_const,
    integral_rnDeriv_smul hac, hle, toReal_klDiv_eq_integral_klFun hac]
  simp only [probReal_univ, one_smul]
  field_simp
  ring

theorem dual_lower (hε : 0 < ε) (hu : Integrable u μ) (hv : Integrable v ν)
    (hk : Integrable (fun z => exp (logTrial c ε u v z)) (μ.prod ν)) :
    dual μ ν c ε u v ∈ lowerBounds (values μ ν c ε) := by
  rintro _ ⟨γ, hγ, rfl⟩
  apply sub_nonneg.mp
  rw [dual_gap hγ hε hu hv hk]
  exact mul_nonneg hε.le (integral_nonneg fun _ => gap_nonneg ENNReal.toReal_nonneg _)

theorem dual_le_cost (hc : Integrable c (μ.prod ν)) (hε : 0 < ε)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (hk : Integrable (fun z => exp (logTrial c ε u v z)) (μ.prod ν)) :
    dual μ ν c ε u v ≤ cost μ ν c ε :=
  le_csInf (values_nonempty hc ε) (dual_lower hε hu hv hk)

theorem cost_sandwich (h : FinitePlan μ ν c γ) (hε : 0 < ε)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (hk : Integrable (fun z => exp (logTrial c ε u v z)) (μ.prod ν)) :
    0 ≤ cost μ ν c ε - dual μ ν c ε u v ∧
    cost μ ν c ε - dual μ ν c ε u v ≤
      ε * ∫ z, gap (γ.rnDeriv (μ.prod ν) z).toReal (logTrial c ε u v z) ∂μ.prod ν := by
  have hmem : objective μ ν c ε γ ∈ values μ ν c ε := ⟨γ, h, rfl⟩
  have hb := dual_lower hε hu hv hk
  rw [← dual_gap h hε hu hv hk]
  exact ⟨sub_nonneg.mpr (le_csInf ⟨_, hmem⟩ hb),
    sub_le_sub (csInf_le ⟨_, hb⟩ hmem) le_rfl⟩

end NonAffineSinkhorn
