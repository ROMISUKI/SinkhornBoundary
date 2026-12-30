module

public import Formalization.SinkhornBoundary.Residual

/-! ## A quadratic trial bound for kernels with a positive minorant

The symmetric kernel itself may have negative spectrum. Monotonicity of
the exponential in the two endpoint log-scalings gives coercivity from
any dominated positive semidefinite kernel of uniformly positive mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

private theorem log_secant {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    m*(log y-log x)^2 ≤ (y-x)*(log y-log x) := by
  have aux {a b : ℝ} (ha : m ≤ a) (hab : a ≤ b) :
      m*(log b-log a)^2 ≤ (b-a)*(log b-log a) := by
    have ha' := hm.trans_le ha
    have hp := sub_nonneg.mpr (log_le_log ha' hab)
    have ht : log b-log a ≤ (b-a)/a := by
      rw [← log_div (ha'.trans_le hab).ne' ha'.ne',← div_sub_one ha'.ne']
      exact log_le_sub_one_of_pos (div_pos (ha'.trans_le hab) ha')
    have he := (mul_le_mul_of_nonneg_left ha hp).trans ((le_div_iff₀ ha').mp ht)
    linarith only [mul_le_mul_of_nonneg_right he hp]
  rcases le_total x y with h|h
  · exact aux hx h
  · linarith only [aux hy h]

namespace CompactKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
  {S : Set X} {ρ a b w : X → ℝ} {K J : X → X → ℝ} {δ A c : ℝ}

def flux (K : X → X → ℝ) (a w : X → ℝ) (z : X × X) :=
  pair K a z*w z.1 + pair K a z.swap*w z.2

theorem flux_integral (p : CompactKernel S K) (μ : Measure X) [IsLocallyFiniteMeasure μ]
    (ha : ContinuousOn a S) (hw : ContinuousOn w S) :
    let M := (μ.restrict S).prod (μ.restrict S)
    Integrable (flux K a w) M ∧
      (∫ z, flux K a w z ∂M) = 2*∫ x in S, a x*row (μ.restrict S) K a x*w x ∂μ := by
  let F := fun z => pair K a z * w z.1
  have hi : Integrable F ((μ.restrict S).prod (μ.restrict S)) := p.pair_weight_int ha hw
  have hj : Integrable (fun z => F z.swap) ((μ.restrict S).prod (μ.restrict S)) := hi.swap
  refine ⟨hi.add hj,?_⟩
  change (∫ z, F z + F z.swap ∂(μ.restrict S).prod (μ.restrict S)) = _
  rw [integral_add hi hj,integral_prod_swap F,← two_mul]
  exact congrArg (fun t : ℝ => 2*t) (p.pair_weight_integral ha hw)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem flux_formula (p : CompactKernel S K) (a w : X → ℝ) (z : X × X) (hz : z ∈ S ×ˢ S) :
    flux K a w z = K z.1 z.2*(a z.1*a z.2)*(w z.1+w z.2) := by
  simp only [flux,pair,Prod.fst_swap,Prod.snd_swap,p.symm z.2 hz.2 z.1 hz.1]
  ring

def squareForm (J : X → X → ℝ) (w : X → ℝ) (z : X × X) := J z.1 z.2 * (w z.1+w z.2)^2

theorem minorant_energy (p : CompactKernel S J) (hp : PositiveKernel (μ.restrict S) J)
    (hm : ∀ x ∈ S, δ ≤ ∫ y in S, J x y ∂μ) (hw : ContinuousOn w S) :
    let M := (μ.restrict S).prod (μ.restrict S)
    Integrable (squareForm J w) M ∧
      2*δ*(∫ x in S, w x^2 ∂μ) ≤ ∫ z, squareForm J w z ∂M := by
  let M := (μ.restrict S).prod (μ.restrict S)
  have h₁ : ContinuousOn (fun _ : X => (1:ℝ)) S := continuousOn_const
  have hw' : ContinuousOn (fun x => w x^2) S := hw.pow 2
  obtain ⟨hi,he⟩ := p.flux_integral μ h₁ hw'
  have hj : Integrable (fun z => 2 * pair J w z) M := (p.pair_int hw).const_mul _
  have ha : ∀ᵐ z ∂M, z ∈ S ×ˢ S := by
    unfold M
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (p.meas.prod p.meas)
  have heq : squareForm J w =ᵐ[M] fun z =>
      flux J (fun _ => 1) (fun x => w x ^ 2) z + 2*pair J w z := by
    filter_upwards [ha] with z hz
    rw [p.flux_formula _ _ _ hz,squareForm,pair]
    ring
  refine ⟨(hi.add hj).congr heq.symm,?_⟩
  rw [integral_congr_ae heq,integral_add hi hj,he,integral_const_mul,p.pair_integral hw]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num)
    (hp w (hw.integrableOn_compact p.compact)))
  rw [mul_assoc,← integral_const_mul δ]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine setIntegral_mono_on ((hw'.integrableOn_compact p.compact).const_mul _)
    (((h₁.mul (p.row_cont μ h₁)).mul hw').integrableOn_compact p.compact) p.meas ?_
  intro x hx
  simp only [one_mul,row,mul_one]
  exact mul_le_mul_of_nonneg_right (hm _ hx) (sq_nonneg _)

def defect (μ : Measure X) (K : X → X → ℝ) (ρ b : X → ℝ) (x : X) :=
  b x * row μ K b x - ρ x

theorem log_coercive (p : CompactKernel S K) (j : CompactKernel S J)
    (hp : PositiveKernel (μ.restrict S) J) (hc : 0 < c)
    (hm : ∀ x ∈ S, δ ≤ ∫ y in S, J x y ∂μ)
    (hle : ∀ x ∈ S, ∀ y ∈ S, c*J x y ≤ K x y)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hA : 0 < A)
    (hla : ∀ x ∈ S, A ≤ a x) (hlb : ∀ x ∈ S, A ≤ b x)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    let w := fun x => log (b x) - log (a x)
    (c*A^2*δ)*(∫ x in S, w x^2 ∂μ) ≤
      ∫ x in S, defect (μ.restrict S) K ρ b x * w x ∂μ := by
  let w := fun x => log (b x) - log (a x)
  have ha₀ (x) (hx : x ∈ S) := hA.trans_le (hla x hx)
  have hb₀ (x) (hx : x ∈ S) := hA.trans_le (hlb x hx)
  have hw : ContinuousOn w S := (hb.log fun _ hx => (hb₀ _ hx).ne').sub
    (ha.log fun _ hx => (ha₀ _ hx).ne')
  obtain ⟨hi,hs⟩ := j.minorant_energy hp hm hw
  obtain ⟨ia,ea⟩ := p.flux_integral μ ha hw
  obtain ⟨ib,eb⟩ := p.flux_integral μ hb hw
  let M := (μ.restrict S).prod (μ.restrict S)
  have h : c*A^2*(∫ z, squareForm J w z ∂M) ≤
      (∫ z, flux K b w z ∂M) - (∫ z, flux K a w z ∂M) := by
    rw [← integral_const_mul,← integral_sub ib ia]
    apply integral_mono_ae (hi.const_mul _) (ib.sub ia)
    have hz : ∀ᵐ z ∂M, z ∈ S ×ˢ S := by
      unfold M; rw [Measure.prod_restrict]; exact ae_restrict_mem (p.meas.prod p.meas)
    filter_upwards [hz] with z ht
    have h₁ : A^2 ≤ a z.1*a z.2 := by
      rw [sq]
      exact mul_le_mul (hla _ ht.1) (hla _ ht.2) hA.le (ha₀ _ ht.1).le
    have h₂ : A^2 ≤ b z.1*b z.2 := by
      rw [sq]
      exact mul_le_mul (hlb _ ht.1) (hlb _ ht.2) hA.le (hb₀ _ ht.1).le
    have he' := log_secant (sq_pos_of_pos hA) h₁ h₂
    rw [log_mul (hb₀ _ ht.1).ne' (hb₀ _ ht.2).ne',
      log_mul (ha₀ _ ht.1).ne' (ha₀ _ ht.2).ne',
      show log (b z.1) + log (b z.2) - (log (a z.1) + log (a z.2)) = w z.1 + w z.2 by
        unfold w; ring] at he'
    rw [squareForm,Pi.sub_apply,p.flux_formula _ _ _ ht,p.flux_formula _ _ _ ht]
    linarith only [mul_le_mul_of_nonneg_left he' (p.nonneg _ ht.1 _ ht.2),
      mul_le_mul_of_nonneg_right (hle _ ht.1 _ ht.2)
        (show 0 ≤ A^2*(w z.1+w z.2)^2 by positivity)]
  rw [eb,ea] at h
  have hd : (∫ x in S, defect (μ.restrict S) K ρ b x * w x ∂μ) =
      (∫ x in S, b x*row (μ.restrict S) K b x*w x ∂μ) -
      (∫ x in S, a x*row (μ.restrict S) K a x*w x ∂μ) := by
    have i₁ : IntegrableOn (fun x => b x*row (μ.restrict S) K b x*w x) S μ :=
      ((hb.mul (p.row_cont μ hb)).mul hw).integrableOn_compact p.compact
    have i₂ : IntegrableOn (fun x => a x*row (μ.restrict S) K a x*w x) S μ :=
      ((ha.mul (p.row_cont μ ha)).mul hw).integrableOn_compact p.compact
    rw [← integral_sub i₁ i₂]
    exact setIntegral_congr_fun p.meas fun x hx => by rw [defect,sub_mul,he x hx]
  change (c*A^2*δ)*(∫ x in S, w x^2 ∂μ) ≤
      ∫ x in S, defect (μ.restrict S) K ρ b x * w x ∂μ
  rw [hd]
  linarith only [h,mul_le_mul_of_nonneg_left hs (show 0 ≤ c*A^2 by positivity)]

theorem trial_minorant (p : CompactKernel S K) (j : CompactKernel S J)
    (hp : PositiveKernel (μ.restrict S) J) (hc : 0 < c) (hδ : 0 < δ)
    (hm : ∀ x ∈ S, δ ≤ ∫ y in S, J x y ∂μ)
    (hle : ∀ x ∈ S, ∀ y ∈ S, c*J x y ≤ K x y) (hρ : ContinuousOn ρ S)
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) (hA : 0 < A)
    (hla : ∀ x ∈ S, A ≤ a x) (hlb : ∀ x ∈ S, A ≤ b x)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    0 ≤ trialGain (μ.restrict S) K ρ a b ∧ trialGain (μ.restrict S) K ρ a b ≤
      2*(∫ x in S, defect (μ.restrict S) K ρ b x ^ 2 ∂μ)/(c*A^2*δ) := by
  let w := fun x => log (b x)-log (a x)
  let d := defect (μ.restrict S) K ρ b
  let k := c*A^2*δ
  have hk : 0 < k := by unfold k; positivity
  have ha₀ (x) (hx : x ∈ S) := hA.trans_le (hla x hx)
  have hb₀ (x) (hx : x ∈ S) := hA.trans_le (hlb x hx)
  have hw : ContinuousOn w S := (hb.log fun _ hx => (hb₀ _ hx).ne').sub
    (ha.log fun _ hx => (ha₀ _ hx).ne')
  have hd : ContinuousOn d S := (hb.mul (p.row_cont μ hb)).sub hρ
  obtain ⟨h₁,h₂⟩ := p.gain_bounds hρ ha hb ha₀ hb₀ he
  have h₃ := p.log_coercive j hp hc hm hle ha hb hA hla hlb he
  have ht : (∫ x in S, b x*residual (μ.restrict S) K ρ b x*w x ∂μ) = ∫ x in S, d x*w x ∂μ :=
    setIntegral_congr_fun p.meas fun x hx => by
      unfold d defect residual
      rw [mul_sub (b x),mul_div_cancel₀ _ (hb₀ _ hx).ne']
  rw [ht] at h₂
  have hy : 2*k*(∫ x in S, d x*w x ∂μ) ≤
      (∫ x in S, d x^2 ∂μ) + k^2*(∫ x in S, w x^2 ∂μ) := by
    have hi : IntegrableOn (fun x => d x^2) S μ := (hd.pow 2).integrableOn_compact p.compact
    have hj : IntegrableOn (fun x => k^2*w x^2) S μ :=
      ((hw.pow 2).integrableOn_compact (μ := μ) p.compact).const_mul (k^2)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
    refine setIntegral_mono_on (((hd.mul hw).integrableOn_compact p.compact).const_mul _)
      (hi.fun_add hj) p.meas fun x _ => ?_
    linarith only [sq_nonneg (d x-k*w x)]
  refine ⟨h₁,h₂.trans ((le_div_iff₀ hk).mpr ?_)⟩
  change k*(∫ x in S, w x^2 ∂μ) ≤ ∫ x in S, d x*w x ∂μ at h₃
  linarith only [hy,mul_le_mul_of_nonneg_left h₃ hk.le]

end CompactKernel
end SinkhornBoundary
