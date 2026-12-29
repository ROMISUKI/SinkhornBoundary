module

public import Formalization.SinkhornBoundary.Trial
public import Formalization.SinkhornBoundary.Transport

/-! ## The continuous plan given by a symmetric scaling -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {S : Set X} {ρ a : X → ℝ} {K : X → X → ℝ} {μ : Measure X}

def law (μ : Measure X) (S : Set X) (ρ : X → ℝ) :=
  (μ.restrict S).withDensity (fun x => ENNReal.ofReal (ρ x))

def entropy (μ : Measure X) (S : Set X) (ρ : X → ℝ) := ∫ x in S, ρ x*log (ρ x) ∂μ

def scaledPlan (μ : Measure X) (S : Set X) (K : X → X → ℝ) (a : X → ℝ) :=
  ((μ.restrict S).prod (μ.restrict S)).withDensity
    (fun z => ENNReal.ofReal (CompactKernel.pair K a z))

structure Density (μ : Measure X) (S : Set X) (ρ : X → ℝ) : Prop where
  compact : IsCompact S
  cont : ContinuousOn ρ S
  pos : ∀ x ∈ S, 0 < ρ x
  mass : ∫ x in S, ρ x ∂μ = 1

theorem integrable_compact_ae [IsFiniteMeasure μ] {f : X → ℝ} (hs : IsCompact S)
    (hf : ContinuousOn f S) (hμ : ∀ᵐ x ∂μ, x ∈ S) : Integrable f μ := by
  have h : Integrable f (μ.restrict S) := hf.integrableOn_compact hs
  rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h

namespace Density

variable (p : Density μ S ρ)
include p

theorem ae : ∀ᵐ x ∂law μ S ρ, x ∈ S :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem p.compact.measurableSet)

theorem integral (f : X → ℝ) : ∫ x, f x ∂law μ S ρ = ∫ x in S, ρ x * f x ∂μ := by
  have h := (p.cont.aemeasurable p.compact.measurableSet (μ := μ)).ennreal_ofReal
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ h (.of_forall
    fun _ => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun p.compact.measurableSet
  intro x hx
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (p.pos x hx).le]

variable [IsLocallyFiniteMeasure μ]

theorem prob : IsProbabilityMeasure (law μ S ρ) := by
  have h : Integrable ρ (μ.restrict S) := p.cont.integrableOn_compact p.compact
  have hp : 0 ≤ᵐ[μ.restrict S] ρ := (ae_restrict_mem p.compact.measurableSet).mono
    fun x hx => (p.pos x hx).le
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h hp, p.mass, ENNReal.ofReal_one]

theorem integrable {f : X → ℝ} (hf : ContinuousOn f S) : Integrable f (law μ S ρ) := by
  let := p.prob
  exact integrable_compact_ae p.compact hf p.ae

theorem prod_ae :
    ∀ᵐ z ∂(law μ S ρ).prod (law μ S ρ), z ∈ S ×ˢ S := by
  let := p.prob
  exact (Measure.quasiMeasurePreserving_fst.ae p.ae).and
    (Measure.quasiMeasurePreserving_snd.ae p.ae)

omit [IsLocallyFiniteMeasure μ] in
theorem coupling_ae {Q : Measure (X × X)} (hQ : Coupling (law μ S ρ) (law μ S ρ) Q) :
    ∀ᵐ z ∂Q, z ∈ S ×ˢ S :=
  (hQ.left.quasiMeasurePreserving.ae p.ae).and (hQ.right.quasiMeasurePreserving.ae p.ae)

variable [SecondCountableTopology X]

theorem tilted_plan {f : X × X → ℝ}
    (hc : ContinuousOn f (S ×ˢ S))
    (hd : ∀ x ∈ S, ∀ y ∈ S, ρ x * ρ y * exp (f (x,y)) = a x * (K x y * a y))
    (hn : ∫ z, exp (f z) ∂(law μ S ρ).prod (law μ S ρ) = 1) :
    ((law μ S ρ).prod (law μ S ρ)).tilted f = scaledPlan μ S K a := by
  have h := (p.cont.aemeasurable p.compact.measurableSet (μ := μ)).ennreal_ofReal
  let M := (μ.restrict S).prod (μ.restrict S)
  have hs : ∀ᵐ z ∂M, z ∈ S ×ˢ S := by
    unfold M
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (p.compact.measurableSet.prod p.compact.measurableSet)
  have hf : AEMeasurable (fun z => ENNReal.ofReal (exp (f z))) M := by
    unfold M
    rw [Measure.prod_restrict]
    exact (hc.rexp.aemeasurable (p.compact.prod p.compact).measurableSet).ennreal_ofReal
  unfold Measure.tilted
  simp_rw [hn, div_one]
  have hprod : AEMeasurable (fun z => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)) M :=
    h.comp_fst.mul h.comp_snd
  rw [law, prod_withDensity₀ h h, ← withDensity_mul₀ hprod hf]
  apply withDensity_congr_ae
  filter_upwards [hs] with z hz
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (p.pos _ hz.1).le,
    ← ENNReal.ofReal_mul (mul_pos (p.pos _ hz.1) (p.pos _ hz.2)).le]
  exact congrArg ENNReal.ofReal (hd _ hz.1 _ hz.2)

theorem plan_coupling {f : X × X → ℝ}
    (pK : CompactKernel S K) (hc : ContinuousOn f (S ×ˢ S))
    (hd : ∀ x ∈ S, ∀ y ∈ S, ρ x * ρ y * exp (f (x,y)) = a x * (K x y * a y))
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    (∫ z, exp (f z) ∂(law μ S ρ).prod (law μ S ρ)) = 1 ∧
      Coupling (law μ S ρ) (law μ S ρ) (scaledPlan μ S K a) := by
  let := p.prob
  have hi := integrable_compact_ae (p.compact.prod p.compact) hc.rexp p.prod_ae
  have hrow (x : X) (hx : x ∈ S) : ∫ y, exp (f (x,y)) ∂law μ S ρ = 1 := by
    rw [p.integral]
    apply mul_left_cancel₀ (p.pos x hx).ne'
    rw [mul_one]
    conv_rhs => rw [← he x hx, row, ← integral_const_mul]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun pK.meas
    intro y hy
    simpa only [mul_assoc] using hd x hx y hy
  have hcol (x : X) (hx : x ∈ S) : ∫ y, exp (f (y,x)) ∂law μ S ρ = 1 := by
    rw [← hrow x hx]
    apply integral_congr_ae
    filter_upwards [p.ae] with y hy
    apply mul_left_cancel₀ (mul_pos (p.pos x hx) (p.pos y hy)).ne'
    rw [hd x hx y hy, mul_comm (ρ x), hd y hy x hx, pK.symm x hx y hy]
    ring
  obtain ⟨hn, hP⟩ := coupling_tilted hi (p.ae.mono hrow) (p.ae.mono hcol)
  rw [p.tilted_plan hc hd hn] at hP
  exact ⟨hn, hP⟩

end Density
end SinkhornBoundary
