module

public import Formalization.SinkhornBoundary.Reduction
public import Formalization.SinkhornBoundary.IntervalData

/-! ## Exact relative variational representation in §4

The greatest lower bound is stated in the reals over finite relative
entropy. Equivalence of finiteness is proved first; all infinite-entropy
competitors are retained in the defining extended-real infimum.
-/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

def symCost (D : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := (D z + D z.swap)/2
def skewCost (D : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := (D z - D z.swap)/2
def U (D : ℝ × ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) := (symCost D z - squareCost z)/h^2
def V (D : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) :=
  skewCost D z/h^2 - (p z.1 - p z.2)/2
def perturb (D : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) :=
  U D h z + V D p h z

def relativeValues (μ : Measure ℝ) (P : Measure (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) : Set ℝ :=
  {r | ∃ Q, Coupling μ μ Q ∧ klDiv Q P ≠ ∞ ∧ r = (klDiv Q P).toReal + ∫ z, W z ∂Q}

variable {μ : Measure ℝ} {P Q : Measure (ℝ × ℝ)} {D f W : ℝ × ℝ → ℝ}
  {ρ a p : ℝ → ℝ} {L h ε : ℝ}

theorem finite_kl_tilt [IsProbabilityMeasure μ] (hQ : Coupling μ μ Q)
    (hf : Integrable (fun z => exp (f z)) (μ.prod μ))
    (hn : ∫ z, exp (f z) ∂μ.prod μ = 1) (hi : Integrable f Q) :
    klDiv Q ((μ.prod μ).tilted f) ≠ ∞ ↔ klDiv Q (μ.prod μ) ≠ ∞ := by
  let := hQ.prob
  refine ⟨fun h => ?_, fun h => (entropy_tilt hQ h hf hn hi).1⟩
  obtain ⟨ha, ht⟩ := klDiv_ne_top_iff.mp h
  have ha' := ha.trans (tilted_absolutelyContinuous _ _)
  apply klDiv_ne_top ha'
  apply (ht.add hi).congr
  filter_upwards [llr_tilted_right ha' hf] with z hz
  rw [Pi.add_apply, hz, hn, log_one]
  ring

theorem relative_glb [IsProbabilityMeasure μ] (hε : 0 < ε) (r : ℝ)
    (he : ∀ Q, Coupling μ μ Q →
      (klDiv Q P ≠ ∞ ↔ klDiv Q (μ.prod μ) ≠ ∞) ∧
      (klDiv Q (μ.prod μ) ≠ ∞ →
        (objective ε D μ μ Q).toReal / ε - r =
          (klDiv Q P).toReal + ∫ z, W z ∂Q)) :
    IsGLB (relativeValues μ P W) ((transportCost ε D μ μ).toReal / ε - r) := by
  have hf := transport_finite ε D μ μ
  have hfin (Q) (hk : klDiv Q (μ.prod μ) ≠ ∞) : objective ε D μ μ Q ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk⟩
  constructor
  · rintro t ⟨Q,hQ,hk,rfl⟩
    have hq := (he Q hQ).1.mp hk
    rw [← (he Q hQ).2 hq]
    exact sub_le_sub (div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hfin _ hq) (iInf₂_le Q hQ)) hε.le) le_rfl
  · intro t ht
    rw [le_sub_iff_add_le, le_div_iff₀ hε, ← ENNReal.ofReal_le_iff_le_toReal hf]
    refine le_iInf₂ fun Q hQ => ?_
    by_cases hk : klDiv Q (μ.prod μ) = ∞
    · simp [objective, hk, (ENNReal.ofReal_pos.mpr hε).ne']
    rw [ENNReal.ofReal_le_iff_le_toReal (hfin _ hk), ← le_div_iff₀ hε, ← le_sub_iff_add_le,
      (he Q hQ).2 hk]
    exact ht ⟨Q, hQ, (he Q hQ).1.mpr hk, rfl⟩

theorem coupling_difference (hQ : Coupling μ μ Q) (ip : Integrable p μ)
    (iD : Integrable D Q) (ic : Integrable squareCost Q) :
    ∫ z, perturb D p h z ∂Q = ((∫ z, D z ∂Q) - (∫ z, squareCost z ∂Q))/h^2 := by
  have i₁ : Integrable (fun z => p z.1) Q :=
    (hQ.left.integrable_comp ip.aestronglyMeasurable).mpr ip
  have i₂ : Integrable (fun z => p z.2) Q :=
    (hQ.right.integrable_comp ip.aestronglyMeasurable).mpr ip
  have he (z : ℝ × ℝ) : perturb D p h z =
      (D z-squareCost z)/h^2 - (p z.1-p z.2)/2 := by
    unfold perturb U V symCost skewCost
    ring
  simp_rw [he]
  have ia : Integrable (fun z => D z-squareCost z) Q := iD.sub ic
  have ib : Integrable (fun z => p z.1-p z.2) Q := i₁.sub i₂
  rw [integral_sub (ia.div_const _) (ib.div_const _),
    integral_div, integral_div, integral_sub iD ic, integral_sub i₁ i₂,
    hQ.integral_left ip, hQ.integral_right ip, sub_self, zero_div, sub_zero]

def selfPlan (L h : ℝ) (a : ℝ → ℝ) := scaledPlan volume (seg L) (gaussian h) a

namespace GaussianScaling

variable (ha : GaussianScaling (seg L) h ρ a) (hp : Density volume (seg L) ρ) (hh : 0 < h)
include ha hp hh

theorem tilt :
    let f := logTilt squareCost ρ a (h^2) (log (h*√π))
    let μ := intervalLaw L ρ
    ContinuousOn f (seg L ×ˢ seg L) ∧ Integrable (fun z => exp (f z)) (μ.prod μ) ∧
    (∫ z, exp (f z) ∂μ.prod μ) = 1 ∧ (μ.prod μ).tilted f = selfPlan L h a := by
  let := hp.prob
  let f := logTilt squareCost ρ a (h^2) (log (h*√π))
  have hw : ContinuousOn (fun x => log (a x) - log (ρ x)) (seg L) :=
    (ha.cont.log fun _ hx => (ha.pos _ hx).ne').sub (hp.cont.log fun _ hx => (hp.pos _ hx).ne')
  have hc : ContinuousOn f (seg L ×ˢ seg L) := by
    have h₁ := hw.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.1)
    have h₂ := hw.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.2)
    have h₃ : ContinuousOn squareCost (seg L ×ˢ seg L) := by unfold squareCost; fun_prop
    exact (h₁.add h₂).add ((h₃.neg.div_const _).sub continuousOn_const)
  have hd (x : ℝ) (hx : x ∈ seg L) (y : ℝ) (hy : y ∈ seg L) :
      ρ x*ρ y * exp (f (x,y)) = a x * (gaussian h x y * a y) := by
    have hx₀ := hp.pos x hx
    have hy₀ := hp.pos y hy
    dsimp only [f, logTilt]
    rw [exp_add, exp_add, exp_sub, exp_sub, exp_log (ha.pos x hx), exp_log (ha.pos y hy),
      exp_log hx₀, exp_log hy₀, gaussian_gibbs hh]
    field_simp
  have hn := (hp.plan_coupling (gaussian_compactKernel hh hp.compact) hc hd ha.eq).1
  have hi := integrable_compact_ae (hp.compact.prod hp.compact) hc.rexp hp.prod_ae
  exact ⟨hc, hi, hn,
    hp.tilted_plan hc hd hn⟩

theorem relative (hc : ContinuousOn D (seg L ×ˢ seg L)) (hd : ∀ z ∈ seg L ×ˢ seg L, 0 ≤ D z)
    (hP : ContinuousOn p (seg L)) :
    let μ := intervalLaw L ρ
    IsGLB (relativeValues μ (selfPlan L h a) (perturb D p h))
      ((transportCost (h^2) D μ μ).toReal / h^2 - (entropicCost (h^2) μ μ).toReal / h^2) := by
  let μ := intervalLaw L ρ
  let : IsProbabilityMeasure μ := hp.prob
  let κ := log (h*√π)
  let f := logTilt squareCost ρ a (h^2) κ
  let w := fun x => log (a x) - log (ρ x)
  have hw : ContinuousOn w (seg L) :=
    (ha.cont.log fun _ hx => (ha.pos _ hx).ne').sub (hp.cont.log fun _ hx => (hp.pos _ hx).ne')
  have iw : Integrable w μ := hp.integrable hw
  have ip : Integrable p μ := hp.integrable hP
  have hε := sq_pos_of_pos hh
  obtain ⟨hf, hi, hn, hplan⟩ := ha.tilt hp hh
  change (μ.prod μ).tilted f = selfPlan L h a at hplan
  have hrel (Q) (hQ : Coupling μ μ Q) (hk : klDiv Q (μ.prod μ) ≠ ∞) :
      (objective (h^2) squareCost μ μ Q).toReal =
        (∫ x, h^2*(w x-κ) ∂μ) + (∫ x, h^2*w x ∂μ) + h^2*(klDiv Q (selfPlan L h a)).toReal := by
    let := hQ.prob
    have hs := hp.coupling_ae hQ
    have i₁ := integrable_compact_ae (hp.compact.prod hp.compact) hf hs
    have ic : Integrable squareCost Q := integrable_compact_ae (hp.compact.prod hp.compact)
      (by unfold squareCost; fun_prop) hs
    rw [← hplan]
    apply objective_relative (D := squareCost) hε hQ hk hi hn i₁ (.of_forall fun _ => sq_nonneg _) ic
      ((iw.sub (integrable_const κ)).const_mul _) (iw.const_mul _)
    filter_upwards with z
    dsimp only [logTilt, w, κ, Pi.sub_apply]
    field_simp
    ring
  have hself : entropicCost (h^2) μ μ = objective (h^2) squareCost μ μ (selfPlan L h a) :=
    (ha.value hh hp).2.1
  have hq : Coupling μ μ (selfPlan L h a) := (ha.value hh hp).1
  have hfi : klDiv (selfPlan L h a) (μ.prod μ) ≠ ∞ := by
    intro hinf
    have ht : entropicCost (h^2) μ μ ≠ ∞ := transport_finite _ _ _ _
    apply ht
    simp [hself, objective, hinf, (ENNReal.ofReal_pos.mpr hε).ne']
  let := hq.prob
  have hopt := hrel _ hq hfi
  rw [← hself, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hopt
  apply relative_glb (μ := μ) hε
  intro Q hQ
  let := hQ.prob
  have hs := hp.coupling_ae hQ
  have i₁ := integrable_compact_ae (hp.compact.prod hp.compact) hf hs
  constructor
  · rw [← hplan]
    exact finite_kl_tilt hQ hi hn i₁
  intro hk
  have ic : Integrable squareCost Q := integrable_compact_ae (hp.compact.prod hp.compact)
    (by unfold squareCost; fun_prop) hs
  have iD := integrable_compact_ae (hp.compact.prod hp.compact) hc hs
  have hr := hrel Q hQ hk
  rw [(objective_real (D := squareCost) hε (.of_forall (fun _ => sq_nonneg _)) hk).2, ← hopt] at hr
  rw [coupling_difference hQ ip iD ic, (objective_real hε (hs.mono hd) hk).2]
  field_simp
  linarith

end GaussianScaling
end SinkhornBoundary
