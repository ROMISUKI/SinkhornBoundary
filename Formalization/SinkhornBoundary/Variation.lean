module

public import Formalization.SinkhornBoundary.Stream

/-! ## From a balanced perturbation to an admissible probability coupling -/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

def planDensity (h : ℝ) (a : ℝ → ℝ) := CompactKernel.pair (gaussian h) a
def variation (h : ℝ) (a : ℝ → ℝ) (B : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  B z / planDensity h a z
def variedPlan (L h : ℝ) (a : ℝ → ℝ) (B : ℝ × ℝ → ℝ) :=
  (selfPlan L h a).tilted (fun z => log (1 + variation h a B z))

variable {ρ a : ℝ → ℝ} {L h : ℝ} {B W : ℝ × ℝ → ℝ}

theorem planDensity_swap (h : ℝ) (a : ℝ → ℝ) (z : ℝ × ℝ) :
    planDensity h a z.swap = planDensity h a z := by
  simp only [planDensity, CompactKernel.pair, Prod.fst_swap, Prod.snd_swap,
    gaussian_symm h z.2 z.1]
  ring

namespace GaussianScaling

variable (ha : GaussianScaling (seg L) h ρ a) (hh : 0 < h)

include ha hh

theorem density_pos (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) : 0 < planDensity h a z :=
  mul_pos (ha.pos _ hz.1) (mul_pos (gaussian_pos hh _ _) (ha.pos _ hz.2))

theorem density_cont : ContinuousOn (planDensity h a) (seg L ×ˢ seg L) :=
  (gaussian_compactKernel hh isCompact_Icc).pair_cont ha.cont

theorem variation_cont (hb : Balanced L B) :
    ContinuousOn (variation h a B) (seg L ×ˢ seg L) :=
  hb.cont.div (ha.density_cont hh) (fun _ hz => (ha.density_pos hh _ hz).ne')

theorem varied_rows (hb : Balanced L B) (x : ℝ) (hx : x ∈ seg L) :
    (∫ y, planDensity h a (x,y) + B (x,y) ∂dx L) = ρ x ∧
    (∫ y, planDensity h a (y,x) + B (y,x) ∂dx L) = ρ x := by
  have h₁ : ContinuousOn (fun y => (x,y)) (seg L) := by fun_prop
  have h₂ : ContinuousOn (fun y => (y,x)) (seg L) := by fun_prop
  have hm₁ : MapsTo (fun y => (x,y)) (seg L) (seg L ×ˢ seg L) := fun _ hy => ⟨hx,hy⟩
  have hm₂ : MapsTo (fun y => (y,x)) (seg L) (seg L ×ˢ seg L) := fun _ hy => ⟨hy,hx⟩
  have i₁ : Integrable (fun y => planDensity h a (x,y)) (dx L) :=
    ((ha.density_cont hh).comp h₁ hm₁).integrableOn_Icc
  have i₂ : Integrable (fun y => planDensity h a (y,x)) (dx L) :=
    ((ha.density_cont hh).comp h₂ hm₂).integrableOn_Icc
  have j₁ : Integrable (fun y => B (x,y)) (dx L) := (hb.cont.comp h₁ hm₁).integrableOn_Icc
  have j₂ : Integrable (fun y => B (y,x)) (dx L) := (hb.cont.comp h₂ hm₂).integrableOn_Icc
  have he : ∫ y, planDensity h a (x,y) ∂dx L = ρ x := by
    simp only [planDensity, CompactKernel.pair, integral_const_mul]
    exact ha.eq x hx
  rw [integral_add i₁ j₁, integral_add i₂ j₂, hb.rows x hx, hb.cols x hx, add_zero, add_zero, he]
  exact ⟨rfl, (integral_congr_ae (.of_forall fun y => planDensity_swap h a (x,y))).trans he⟩

variable (hp : Density volume (seg L) ρ) (hb : Balanced L B)
  (hpos : ∀ z ∈ seg L ×ˢ seg L, 0 < 1 + variation h a B z)
include hp hb hpos

theorem varied_coupling :
    (∫ z, exp (log (1 + variation h a B z)) ∂selfPlan L h a) = 1 ∧
    Coupling (intervalLaw L ρ) (intervalLaw L ρ) (variedPlan L h a B) := by
  let μ := intervalLaw L ρ
  let := hp.prob
  let f := logTilt squareCost ρ a (h^2) (log (h*√π))
  let g := fun z => log (1 + variation h a B z)
  obtain ⟨hf, hi, hn, hP⟩ := ha.tilt hp hh
  change (μ.prod μ).tilted f = selfPlan L h a at hP
  have hg : ContinuousOn g (seg L ×ˢ seg L) :=
    (continuousOn_const.add (ha.variation_cont hh hb)).log fun _ hz => (hpos _ hz).ne'
  have hfg : ContinuousOn (f+g) (seg L ×ˢ seg L) := hf.add hg
  have hden (x : ℝ) (hx : x ∈ seg L) (y : ℝ) (hy : y ∈ seg L) :
      ρ x*ρ y * exp ((f+g) (x,y)) = planDensity h a (x,y) + B (x,y) := by
    have he : ρ x*ρ y * exp (f (x,y)) = planDensity h a (x,y) := by
      have hx₀ := hp.pos x hx
      have hy₀ := hp.pos y hy
      dsimp only [f, logTilt, planDensity, CompactKernel.pair]
      rw [exp_add, exp_add, exp_sub, exp_sub, exp_log (ha.pos x hx), exp_log (ha.pos y hy),
        exp_log hx₀, exp_log hy₀, gaussian_gibbs hh]
      field_simp
    rw [Pi.add_apply, exp_add, ← mul_assoc, he]
    unfold g
    rw [exp_log (hpos (x,y) ⟨hx,hy⟩), mul_add, mul_one, variation, mul_div_cancel₀ _
      (ha.density_pos hh (x,y) ⟨hx,hy⟩).ne']
  have ir := integrable_compact_ae (hp.compact.prod hp.compact) hfg.rexp hp.prod_ae
  have hr (x : ℝ) (hx : x ∈ seg L) :
      ∫ y, exp ((f+g) (x,y)) ∂law volume (seg L) ρ = 1 := by
    rw [hp.integral]
    apply mul_left_cancel₀ (hp.pos x hx).ne'
    rw [mul_one, ← integral_const_mul]
    conv_rhs => rw [← (ha.varied_rows hh hb x hx).1]
    exact setIntegral_congr_fun measurableSet_Icc (fun y hy => by
      simpa only [mul_assoc] using hden x hx y hy)
  have hc (x : ℝ) (hx : x ∈ seg L) :
      ∫ y, exp ((f+g) (y,x)) ∂law volume (seg L) ρ = 1 := by
    rw [hp.integral]
    apply mul_left_cancel₀ (hp.pos x hx).ne'
    rw [mul_one, ← integral_const_mul]
    conv_rhs => rw [← (ha.varied_rows hh hb x hx).2]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    dsimp only
    rw [← mul_assoc, mul_comm (ρ x), hden y hy x hx]
  obtain ⟨hn', hQ⟩ := coupling_tilted ir (hp.ae.mono hr) (hp.ae.mono hc)
  change ∫ z, exp ((f+g) z) ∂μ.prod μ = 1 at hn'
  change ∫ z, exp (f z) ∂μ.prod μ = 1 at hn
  change (∫ z, exp (g z) ∂selfPlan L h a) = 1 ∧ Coupling μ μ ((selfPlan L h a).tilted g)
  rw [← hP, integral_exp_tilted, tilted_tilted hi]
  exact ⟨by rw [hn', hn, div_one], hQ⟩

theorem varied_value (hw : ContinuousOn W (seg L ×ˢ seg L)) :
    let P := selfPlan L h a
    let Q := variedPlan L h a B
    let ξ := variation h a B
    Coupling (intervalLaw L ρ) (intervalLaw L ρ) Q ∧ klDiv Q P ≠ ∞ ∧
    (klDiv Q P).toReal + (∫ z, W z ∂Q) =
      ∫ z, (1+ξ z)*(log (1+ξ z)+W z) ∂P := by
  let P := selfPlan L h a
  let Q := variedPlan L h a B
  let g := fun z => log (1+variation h a B z)
  obtain ⟨hn, hQ⟩ := ha.varied_coupling hh hp hb hpos
  have hP : Coupling (intervalLaw L ρ) (intervalLaw L ρ) P := (ha.value hh hp).1
  let : IsProbabilityMeasure P := hP.prob
  let : IsProbabilityMeasure Q := hQ.prob
  have hg : ContinuousOn g (seg L ×ˢ seg L) :=
    (continuousOn_const.add (ha.variation_cont hh hb)).log fun _ hz => (hpos _ hz).ne'
  have he : Integrable (fun z => exp (g z)) P :=
    integrable_compact_ae (hp.compact.prod hp.compact) hg.rexp (hp.coupling_ae hP)
  have ig : Integrable g Q :=
    integrable_compact_ae (hp.compact.prod hp.compact) hg (hp.coupling_ae hQ)
  have iw : Integrable W Q :=
    integrable_compact_ae (hp.compact.prod hp.compact) hw (hp.coupling_ae hQ)
  have hac : Q ≪ P := tilted_absolutelyContinuous _ _
  change ∫ z, exp (g z) ∂P = 1 at hn
  have ht : llr Q P =ᵐ[Q] g := by
    filter_upwards [hac.ae_le (log_rnDeriv_tilted_left_self he)] with z hz
    rw [hn, log_one, sub_zero] at hz
    exact hz
  refine ⟨hQ, klDiv_ne_top hac (ig.congr ht.symm), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae ht, ← integral_add ig iw]
  change (∫ z, g z + W z ∂P.tilted g) = _
  rw [integral_tilted, hn]
  apply integral_congr_ae
  filter_upwards [hp.coupling_ae hP] with z hz
  rw [div_one, smul_eq_mul]
  unfold g
  rw [exp_log (hpos z hz)]

end GaussianScaling
end SinkhornBoundary
