module

public import Formalization.SinkhornBoundary.Displacement
public import Formalization.SinkhornBoundary.ChordWeights

/-! ## Integral comparison of symmetric and one-sided weights -/

@[expose] public section
noncomputable section

open Set MeasureTheory Real
open scoped RealInnerProductSpace NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {a f : E → ℝ}
  {v : ℝ → E → ℝ} {c N h : ℝ} {K : ℝ≥0} {F G : E × E → ℝ}

def stepMeanLoss (h : ℝ) (F G : E × E → ℝ) (z : E × E) :=
  F z - (G z + G (z.1+h • z.2,-z.2))/2

def variablePair (a : E → ℝ) (T : E → E) (v : ℝ → E → ℝ) (h : ℝ) (z : E × E) :=
  v h z.1 * v h (z.1+h • z.2) * chordWeight a T h z.2 z.1

def frozenPair (a : E → ℝ) (M : E → E →L[ℝ] E) (v : ℝ → E → ℝ) (h : ℝ) (z : E × E) :=
  v h z.1 * v h (z.1+h • z.2) * endWeight a M z.2 z.1

theorem pair_loss (a : E → ℝ) (T : E → E) (M : E → E →L[ℝ] E) (v : ℝ → E → ℝ) (h : ℝ) (x u : E) :
    stepMeanLoss h (variablePair a T v h) (frozenPair a M v h) (x,u) =
      v h x*v h (x+h • u)*chordLoss a T M h u x := by
  simp only [stepMeanLoss,variablePair,frozenPair,chordLoss,smul_neg,add_neg_cancel_right,
    endWeight,localEnergy,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  ring

theorem TransportChord.pairs_cont (p : TransportChord U T M c K)
    (ha : ContinuousOn a (closure U)) (hv : Continuous (v h)) :
    ContinuousOn (variablePair a T v h) (shiftRegion (closure U) h) ∧
    ContinuousOn (frozenPair a M v h) (shiftRegion (closure U) h) := by
  let S := shiftRegion (closure U) h
  let Y := fun z : E × E => z.1+h • z.2
  have hy : Continuous Y := by unfold Y; fun_prop
  have hx : MapsTo Prod.fst S (closure U) := fun _ hz => hz.1
  have hy' : MapsTo Y S (closure U) := fun _ hz => hz.2
  have h₁ := ha.comp continuousOn_fst hx
  have h₂ := ha.comp hy.continuousOn hy'
  have h₃ := ((hv.comp continuous_fst).mul (hv.comp hy)).continuousOn (s := S)
  have hc : ContinuousOn (fun z : E × E => chordEnergy T h z.1 z.2) S :=
    (((p.cont.comp hy.continuousOn hy').sub (p.cont.comp continuousOn_fst hx)).inner
      continuousOn_snd).div_const h
  have he : ContinuousOn (fun z : E × E => localEnergy M z.2 z.1) S :=
    ((p.metric.continuous.comp continuousOn_fst hx).clm_apply continuousOn_snd).inner continuousOn_snd
  exact ⟨h₃.mul ((h₁.mul h₂).mul (continuous_exp.comp_continuousOn hc.neg)),
    h₃.mul ((h₁.pow 2).mul (continuous_exp.comp_continuousOn he.neg))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem poly_integral {B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (j : ℕ) {s : Set E}
    (H : E → ℝ) (he : ∀ᵐ u ∂volume.restrict s, |H u| ≤ B*(1+‖u‖)^j*exp (-c*‖u‖^2)) :
    |∫ u in s, H u| ≤ B*exp ((j:ℝ)^2/(2*c))*radialMass E (c/2) := by
  have h₁ := (gaussian_int E (half_pos hc)).const_mul (B*exp ((j:ℝ)^2/(2*c)))
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le h₁.integrableOn ?_).trans
  · apply (setIntegral_le_integral h₁ (.of_forall fun _ => by positivity)).trans_eq
    rw [integral_const_mul,gaussian_mass E (half_pos hc)]
  filter_upwards [he] with u hu
  rw [Real.norm_eq_abs]
  apply hu.trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (polynomial_gaussian hc (norm_nonneg _) j) hB

theorem step_mean_identity (ho : IsOpen U) (hb : Bornology.IsBounded U) (hh : 0 < h)
    (hf : ContinuousOn F (shiftRegion (closure U) h)) (hg : ContinuousOn G (shiftRegion (closure U) h)) :
    (∫ x in U, stepIntegral U h F x) - (∫ x in U, stepIntegral U h G x) =
    ∫ u, ∫ x in chordWindow U (h • u), stepMeanLoss h F G (x,u) := by
  let J := fun z : E × E => G (z.1+h • z.2,-z.2)
  have hj : ContinuousOn J (shiftRegion (closure U) h) := by
    refine hg.comp (f := fun z : E × E => (z.1+h • z.2,-z.2)) (by fun_prop) ?_
    intro z hz
    exact ⟨hz.2,by simpa using hz.1⟩
  have hc : ContinuousOn (stepMeanLoss h F G) (shiftRegion (closure U) h) :=
    hf.sub ((hg.add hj).div_const 2)
  have hi := step_int_outer ho hb hh hf
  have hk := step_int_outer ho hb hh hg
  have hl := step_int_outer ho hb hh hj
  have he : (∫ x in U, stepIntegral U h (stepMeanLoss h F G) x) =
      ∫ x in U, stepIntegral U h F x - (stepIntegral U h G x + stepIntegral U h J x)/2 := by
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    have h₁ := step_int hb hh hf (subset_closure hx)
    have h₂ := step_int hb hh hg (subset_closure hx)
    have h₃ := step_int hb hh hj (subset_closure hx)
    simp only [stepIntegral,stepMeanLoss,J]
    rw [integral_sub h₁ ((h₂.fun_add h₃).div_const _),integral_div,integral_add h₂ h₃]
  rw [← step_swap ho hb hh hc,he,integral_sub hi ((hk.fun_add hl).div_const _),
    integral_div,integral_add hk hl,show (∫ x in U, stepIntegral U h J x) =
      ∫ x in U, stepIntegral U h G x from step_reverse ho hb hh hg]
  ring

theorem TransportChord.step_difference (p : TransportChord U T M c K)
    (b : AmplitudeBound U a K N) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {σ : E → ℝ} {r : ℝ} (l : NormalLayer U σ r v) :
    ∃ C ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U,
      |stepIntegral U h (variablePair a T v h) x - stepIntegral U h (frozenPair a M v h) x| ≤
        C*h := by
  obtain ⟨B,hB,hl⟩ := l.pair_bound
  have hn := b.nn
  have hc := p.metric.cpos
  have hr := radial_mass_pos E (half_pos hc)
  let A := B*((N^2+N)*(2*N))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*exp ((↑(3:ℕ):ℝ)^2/(2*c))*radialMass E (c/2),by positivity,
    fun h hh x hx => ?_⟩
  obtain ⟨hf,hg⟩ := p.pairs_cont b.cont (l.cont h hh)
  rw [stepIntegral,stepIntegral,← integral_sub (step_int hb hh hf hx) (step_int hb hh hg hx)]
  apply (poly_integral hc (mul_nonneg hA hh.le) 3 _ ?_).trans_eq (by ring)
  filter_upwards [ae_restrict_mem (step_meas ho h x)] with u hu
  have h₁ := (p.weights b hh hx (subset_closure hu)).1
  have h₂ := hl h hh x u
  rw [actualPair,indicator_of_mem (show x+h • u ∈ U from hu)] at h₂
  simp only [variablePair,frozenPair,← mul_sub]
  rw [abs_mul]
  apply (mul_le_mul h₂ h₁ (abs_nonneg _) hB).trans_eq
  unfold A
  ring

end SinkhornBoundary
