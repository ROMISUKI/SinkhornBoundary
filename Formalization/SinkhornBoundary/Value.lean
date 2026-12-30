module

public import Formalization.SinkhornBoundary.Plan
public import Formalization.SinkhornBoundary.Residual
public import Formalization.SinkhornBoundary.Profile

/-! ## The exact value identity in §2 and the centered self-cost of §3 -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {S : Set X} {ρ a : X → ℝ} {K : X → X → ℝ}
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {D : X × X → ℝ} {ε κ : ℝ}

def logTilt (D : X × X → ℝ) (ρ a : X → ℝ) (ε κ : ℝ) (z : X × X) :=
  (log (a z.1)-log (ρ z.1)) + (log (a z.2)-log (ρ z.2)) + (-(D z)/ε - κ)

theorem Density.value (p : Density μ S ρ) (hε : 0 < ε) (hD : ContinuousOn D (S ×ˢ S))
    (hd : ∀ z ∈ S ×ˢ S, 0 ≤ D z) (pK : CompactKernel S K)
    (hK : ∀ x ∈ S, ∀ y ∈ S, K x y = exp (-(D (x,y))/ε - κ))
    (ha : ContinuousOn a S) (ha₀ : ∀ x ∈ S, 0 < a x)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    Coupling (law μ S ρ) (law μ S ρ) (scaledPlan μ S K a) ∧
    transportCost ε D (law μ S ρ) (law μ S ρ) =
      objective ε D (law μ S ρ) (law μ S ρ) (scaledPlan μ S K a) ∧
    transportCost ε D (law μ S ρ) (law μ S ρ) ≠ ∞ ∧
    (transportCost ε D (law μ S ρ) (law μ S ρ)).toReal / ε =
      2*(∫ x in S, ρ x * log (a x) ∂μ) - 2*entropy μ S ρ - κ := by
  let := p.prob
  let f := logTilt D ρ a ε κ
  let w := fun x => log (a x) - log (ρ x)
  have hla := ha.log (fun x hx => (ha₀ x hx).ne')
  have hlr := p.cont.log (fun x hx => (p.pos x hx).ne')
  have hw : ContinuousOn w S := hla.sub hlr
  have h₁ : ContinuousOn (fun z : X × X => w z.1) (S ×ˢ S) :=
    hw.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have h₂ : ContinuousOn (fun z : X × X => w z.2) (S ×ˢ S) :=
    hw.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hf : ContinuousOn f (S ×ˢ S) :=
    (h₁.add h₂).add ((hD.neg.div_const ε).sub continuousOn_const)
  have hdens (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) :
      ρ x * ρ y * exp (f (x,y)) = a x * (K x y * a y) := by
    have hx₀ := p.pos x hx
    have hy₀ := p.pos y hy
    unfold f logTilt
    dsimp only
    rw [exp_add, exp_add, exp_sub, exp_sub, exp_log (ha₀ x hx), exp_log (ha₀ y hy),
      exp_log hx₀, exp_log hy₀, hK x hx y hy]
    field_simp
  obtain ⟨hn, hP⟩ := p.plan_coupling pK hf hdens he
  have hplan := p.tilted_plan hf hdens hn
  have hP' := hP
  rw [← hplan] at hP'
  have hi := integrable_compact_ae (p.compact.prod p.compact) hf.rexp p.prod_ae
  have iw := p.integrable hw
  have iu := (iw.sub (integrable_const κ)).const_mul ε
  have iv := iw.const_mul ε
  have hmin := tilted_optimal hε hi hn hP' iu iv (fun Q hQ => by
    let := hQ.prob
    have hmem := p.coupling_ae hQ
    refine ⟨integrable_compact_ae (p.compact.prod p.compact) hf hmem,
      hmem.mono hd, integrable_compact_ae (p.compact.prod p.compact) hD hmem, ?_⟩
    filter_upwards with z
    dsimp only [f, logTilt, w, Pi.sub_apply]
    field_simp
    ring)
  rw [hplan] at hmin
  refine ⟨hP, hmin.1, hmin.2.1, ?_⟩
  have hew : ∫ x, w x ∂law μ S ρ = (∫ x in S, ρ x * log (a x) ∂μ) - entropy μ S ρ := by
    rw [p.integral, entropy]
    have ia : IntegrableOn (fun x => ρ x * log (a x)) S μ :=
      (p.cont.mul hla).integrableOn_compact p.compact
    have ir : IntegrableOn (fun x => ρ x * log (ρ x)) S μ :=
      (p.cont.mul hlr).integrableOn_compact p.compact
    simp_rw [w, mul_sub, integral_sub ia ir]
  rw [hmin.2.2]
  simp only [Pi.sub_apply, integral_const_mul, integral_sub iw (integrable_const κ),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hew]
  field_simp
  ring

def intervalLaw (L : ℝ) (ρ : ℝ → ℝ) := law volume (Icc 0 L) ρ
def intervalEnt (L : ℝ) (ρ : ℝ → ℝ) := entropy volume (Icc 0 L) ρ

def selfCost (h L : ℝ) (ρ : ℝ → ℝ) :=
  (entropicCost (h^2) (intervalLaw L ρ) (intervalLaw L ρ)).toReal / h^2 +
    log (h * √π) + intervalEnt L ρ

theorem gaussian_gibbs {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    gaussian h x y = exp (-(squareCost (x,y))/h^2 - log (h*√π)) := by
  simp only [gaussian, G, squareCost, div_pow, exp_sub, exp_log (by positivity : 0 < h*√π),
    neg_div]
  ring

theorem GaussianScaling.value {h L : ℝ} {a ρ : ℝ → ℝ}
    (ha : GaussianScaling (Icc 0 L) h ρ a) (hh : 0 < h)
    (p : Density volume (Icc 0 L) ρ) :
    Coupling (intervalLaw L ρ) (intervalLaw L ρ)
      (scaledPlan volume (Icc 0 L) (gaussian h) a) ∧
    entropicCost (h^2) (intervalLaw L ρ) (intervalLaw L ρ) =
      objective (h^2) squareCost (intervalLaw L ρ) (intervalLaw L ρ)
        (scaledPlan volume (Icc 0 L) (gaussian h) a) ∧
    entropicCost (h^2) (intervalLaw L ρ) (intervalLaw L ρ) ≠ ∞ ∧
    selfCost h L ρ = 2 * (∫ x in Icc 0 L, ρ x * log (a x)) - intervalEnt L ρ := by
  have ht := p.value (sq_pos_of_pos hh) (D := squareCost) (by unfold squareCost; fun_prop)
    (fun z _ => sq_nonneg _) (gaussian_compactKernel hh isCompact_Icc)
    (fun x _ y _ => gaussian_gibbs hh x y) ha.cont ha.pos ha.eq
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ?_⟩
  unfold selfCost entropicCost intervalLaw intervalEnt
  rw [ht.2.2.2]
  ring

end SinkhornBoundary
