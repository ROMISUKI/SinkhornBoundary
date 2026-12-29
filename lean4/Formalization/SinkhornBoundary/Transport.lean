module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! ## Entropic transport over probability couplings

The infimum is taken in the extended nonnegative reals. In particular,
singular couplings and couplings of infinite entropy are included in
the optimization. We use the full squared Euclidean cost in dimension one.
-/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {σ : Measure Y} {Q : Measure (X × Y)}

structure Coupling (μ : Measure X) (σ : Measure Y) (Q : Measure (X × Y)) : Prop where
  prob : IsProbabilityMeasure Q
  first : Q.fst = μ
  second : Q.snd = σ

def objective (ε : ℝ) (D : X × Y → ℝ) (μ : Measure X) (σ : Measure Y)
    (Q : Measure (X × Y)) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ z, D z ∂Q) + ENNReal.ofReal ε * klDiv Q (μ.prod σ)

def transportCost (ε : ℝ) (D : X × Y → ℝ) (μ : Measure X) (σ : Measure Y) : ℝ≥0∞ :=
  ⨅ (Q : Measure (X × Y)) (_ : Coupling μ σ Q), objective ε D μ σ Q

def squareCost (z : ℝ × ℝ) := (z.1-z.2)^2

def entropicCost (ε : ℝ) (μ σ : Measure ℝ) := transportCost ε squareCost μ σ

def wassersteinSq (μ σ : Measure ℝ) : ℝ≥0∞ :=
  ⨅ (Q : Measure (ℝ × ℝ)) (_ : Coupling μ σ Q), ENNReal.ofReal (∫ z, squareCost z ∂Q)

def sinkhorn (ε : ℝ) (μ σ : Measure ℝ) :=
  (entropicCost ε μ σ).toReal - (entropicCost ε μ μ).toReal/2 -
    (entropicCost ε σ σ).toReal/2

namespace Coupling

theorem left (hQ : Coupling μ σ Q) : MeasurePreserving Prod.fst Q μ :=
  ⟨measurable_fst, hQ.first⟩

theorem right (hQ : Coupling μ σ Q) : MeasurePreserving Prod.snd Q σ :=
  ⟨measurable_snd, hQ.second⟩

theorem integral_left (hQ : Coupling μ σ Q) {u : X → ℝ} (hu : Integrable u μ) :
    ∫ z, u z.1 ∂Q = ∫ x, u x ∂μ := by
  have he : Q.map Prod.fst = μ := hQ.first
  rw [← he] at hu ⊢
  exact (integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable).symm

theorem integral_right (hQ : Coupling μ σ Q) {v : Y → ℝ} (hv : Integrable v σ) :
    ∫ z, v z.2 ∂Q = ∫ y, v y ∂σ := by
  have he : Q.map Prod.snd = σ := hQ.second
  rw [← he] at hv ⊢
  exact (integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable).symm

end Coupling

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]

/-- A density with normalized rows and columns defines an actual probability
coupling of the base measures. -/
theorem coupling_tilted {f : X × Y → ℝ}
    (hf : Integrable (fun z => exp (f z)) (μ.prod σ))
    (hr : ∀ᵐ x ∂μ, ∫ y, exp (f (x,y)) ∂σ = 1)
    (hc : ∀ᵐ y ∂σ, ∫ x, exp (f (x,y)) ∂μ = 1) :
    (∫ z, exp (f z) ∂μ.prod σ) = 1 ∧ Coupling μ σ ((μ.prod σ).tilted f) := by
  have hn : ∫ z, exp (f z) ∂μ.prod σ = 1 := by
    rw [integral_prod _ hf, integral_congr_ae hr]
    simp
  refine ⟨hn, isProbabilityMeasure_tilted hf, ?_, ?_⟩
  · ext S hS
    have hpre : MeasurableSet ((Prod.fst : X × Y → X) ⁻¹' S) := measurable_fst hS
    rw [Measure.fst_apply hS, tilted_apply_eq_ofReal_integral, hn]
    simp_rw [div_one]
    rw [← integral_indicator hpre, integral_prod _ (hf.indicator hpre)]
    have h : (fun x => ∫ y, (Prod.fst ⁻¹' S).indicator (fun z => exp (f z)) (x,y) ∂σ)
        =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [hr] with x hx
      by_cases hx' : x ∈ S <;> simp [indicator, hx', hx]
    rw [integral_congr_ae h, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · ext S hS
    have hpre : MeasurableSet ((Prod.snd : X × Y → Y) ⁻¹' S) := measurable_snd hS
    rw [Measure.snd_apply hS, tilted_apply_eq_ofReal_integral, hn]
    simp_rw [div_one]
    rw [← integral_indicator hpre, integral_prod_symm _ (hf.indicator hpre)]
    have h : (fun y => ∫ x, (Prod.snd ⁻¹' S).indicator (fun z => exp (f z)) (x,y) ∂μ)
        =ᵐ[σ] S.indicator (fun _ => (1:ℝ)) := by
      filter_upwards [hc] with y hy
      by_cases hy' : y ∈ S <;> simp [indicator, hy', hy]
    rw [integral_congr_ae h, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {D f : X × Y → ℝ} {ε : ℝ}

/-- Exact relative-entropy identity, valid for arbitrary finite-entropy
competitors. The probability tilt is normalized by the row equations. -/
theorem entropy_tilt (hQ : Coupling μ σ Q)
    (hQfin : klDiv Q (μ.prod σ) ≠ ∞) (hf : Integrable (fun z => exp (f z)) (μ.prod σ))
    (hn : ∫ z, exp (f z) ∂μ.prod σ = 1) (hi : Integrable f Q) :
    klDiv Q ((μ.prod σ).tilted f) ≠ ∞ ∧
      (klDiv Q (μ.prod σ)).toReal = (∫ z, f z ∂Q) +
        (klDiv Q ((μ.prod σ).tilted f)).toReal := by
  let := hQ.prob
  let := isProbabilityMeasure_tilted hf
  obtain ⟨ha, ht⟩ := klDiv_ne_top_iff.mp hQfin
  have ha' := ha.trans (absolutelyContinuous_tilted hf)
  refine ⟨klDiv_ne_top ha' (integrable_llr_tilted_right ha hi ht hf), ?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp), toReal_klDiv_of_measure_eq ha' (by simp),
    integral_llr_tilted_right ha hi hf ht, hn, log_one]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] in
theorem objective_real (hε : 0 < ε) (hD : 0 ≤ᵐ[Q] D) (hfin : klDiv Q (μ.prod σ) ≠ ∞) :
    objective ε D μ σ Q ≠ ∞ ∧
    (objective ε D μ σ Q).toReal =
      (∫ z, D z ∂Q) + ε*(klDiv Q (μ.prod σ)).toReal := by
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ε)) hfin
  unfold objective
  refine ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hf⟩, ?_⟩
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal (integral_nonneg_of_ae hD),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]

theorem objective_relative (hε : 0 < ε) (hQ : Coupling μ σ Q)
    (hfin : klDiv Q (μ.prod σ) ≠ ∞) (hf : Integrable (fun z => exp (f z)) (μ.prod σ))
    (hn : ∫ z, exp (f z) ∂μ.prod σ = 1) (hi : Integrable f Q) (hD : 0 ≤ᵐ[Q] D)
    (hDi : Integrable D Q) {u : X → ℝ} {v : Y → ℝ} (hu : Integrable u μ) (hv : Integrable v σ)
    (he : ∀ᵐ z ∂Q, D z + ε*f z = u z.1 + v z.2) :
    (objective ε D μ σ Q).toReal =
      (∫ x, u x ∂μ) + (∫ y, v y ∂σ) + ε*(klDiv Q ((μ.prod σ).tilted f)).toReal := by
  have hui : Integrable (fun z => u z.1) Q := hQ.left.integrable_comp hu.aestronglyMeasurable |>.mpr hu
  have hvi : Integrable (fun z => v z.2) Q := hQ.right.integrable_comp hv.aestronglyMeasurable |>.mpr hv
  have h := integral_congr_ae he
  rw [integral_add hDi (hi.const_mul _), integral_const_mul, integral_add hui hvi,
    hQ.integral_left hu, hQ.integral_right hv] at h
  rw [(objective_real hε hD hfin).2, (entropy_tilt hQ hfin hf hn hi).2]
  linarith

theorem tilted_optimal (hε : 0 < ε) (hf : Integrable (fun z => exp (f z)) (μ.prod σ))
    (hn : ∫ z, exp (f z) ∂μ.prod σ = 1) (hP : Coupling μ σ ((μ.prod σ).tilted f))
    {u : X → ℝ} {v : Y → ℝ} (hu : Integrable u μ) (hv : Integrable v σ)
    (hall : ∀ Q, Coupling μ σ Q → Integrable f Q ∧ (0 ≤ᵐ[Q] D) ∧ Integrable D Q ∧
      ∀ᵐ z ∂Q, D z + ε*f z = u z.1 + v z.2) :
    transportCost ε D μ σ = objective ε D μ σ ((μ.prod σ).tilted f) ∧
    transportCost ε D μ σ ≠ ∞ ∧
    (transportCost ε D μ σ).toReal = (∫ x, u x ∂μ) + ∫ y, v y ∂σ := by
  let P := (μ.prod σ).tilted f
  let : IsProbabilityMeasure P := hP.prob
  obtain ⟨hi, hd, hDi, he⟩ := hall P hP
  have ha : P ≪ μ.prod σ := tilted_absolutelyContinuous _ _
  have ht : llr P (μ.prod σ) =ᵐ[P] f := by
    filter_upwards [ha.ae_le (log_rnDeriv_tilted_left_self hf)] with z hz
    simpa only [hn, Real.log_one, sub_zero, llr, P] using hz
  have hp := klDiv_ne_top ha (hi.congr ht.symm)
  have hvp : (objective ε D μ σ P).toReal = (∫ x, u x ∂μ) + ∫ y, v y ∂σ := by
    rw [objective_relative hε hP hp hf hn hi hd hDi hu hv he, klDiv_self]
    simp
  have hpf := (objective_real hε hd hp).1
  have hmin : transportCost ε D μ σ = objective ε D μ σ P := by
    apply le_antisymm (iInf₂_le_of_le P hP le_rfl)
    refine le_iInf₂ fun Q hQ => ?_
    by_cases hfin : klDiv Q (μ.prod σ) = ∞
    · simp [objective, hfin, (ENNReal.ofReal_pos.mpr hε).ne']
    obtain ⟨hi', hd', hDi', he'⟩ := hall Q hQ
    rw [← ENNReal.toReal_le_toReal hpf (objective_real hε hd' hfin).1, hvp,
      objective_relative hε hQ hfin hf hn hi' hd' hDi' hu hv he']
    exact le_add_of_nonneg_right (mul_nonneg hε.le ENNReal.toReal_nonneg)
  exact ⟨hmin, hmin.symm ▸ hpf, hmin.symm ▸ hvp⟩

end SinkhornBoundary
