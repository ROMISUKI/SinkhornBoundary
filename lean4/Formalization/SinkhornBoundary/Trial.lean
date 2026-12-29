module

public import Formalization.SinkhornBoundary.Scaling
public import Mathlib.MeasureTheory.Integral.Prod

/-! ## The tangent inequalities for the trial functional (Lemma 2.2)

All integrals are on the compact support. In particular the tangent
inequality is for continuous functions, with the two marginals obtained
from Fubini and symmetry.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {S : Set X} {K : X → X → ℝ} {a b ρ : X → ℝ}
  {μ : Measure X} [IsLocallyFiniteMeasure μ]

def residual (μ : Measure X) (K : X → X → ℝ) (ρ b : X → ℝ) (x : X) :=
  row μ K b x - ρ x / b x

def trialGain (μ : Measure X) (K : X → X → ℝ) (ρ a b : X → ℝ) :=
  2 * (∫ x, ρ x * log (a x) ∂μ) -
    (2 * (∫ x, ρ x * log (b x) ∂μ) + (∫ x, ρ x ∂μ) - ∫ x, b x * row μ K b x ∂μ)

structure CompactKernel (S : Set X) (K : X → X → ℝ) : Prop where
  compact : IsCompact S
  cont : ContinuousOn (fun z : X × X => K z.1 z.2) (S ×ˢ S)
  nonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ K x y
  symm : ∀ x ∈ S, ∀ y ∈ S, K x y = K y x

namespace CompactKernel

variable (p : CompactKernel S K)

include p

omit [SecondCountableTopology X] in
theorem meas : MeasurableSet S := p.compact.measurableSet

omit [SecondCountableTopology X] in
theorem row_cont (μ : Measure X) [IsLocallyFiniteMeasure μ] (ha : ContinuousOn a S) :
    ContinuousOn (row (μ.restrict S) K a) S := by
  let F := fun z : X × X => K z.1 z.2 * a z.2
  have hc : ContinuousOn F (S ×ˢ S) :=
    p.cont.mul (ha.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  obtain ⟨M, hM⟩ := (p.compact.prod p.compact).bddAbove_image hc.norm
  refine continuousOn_of_dominated (F := fun x y => K x y * a y) (bound := fun _ => M)
    (fun x hx => ?_) ?_ (integrableOn_const p.compact.measure_ne_top) ?_
  · exact (hc.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
      (fun y hy => ⟨hx, hy⟩)).aestronglyMeasurable p.meas
  · intro x hx
    filter_upwards [ae_restrict_mem p.meas] with y hy
    exact hM (mem_image_of_mem _ (show (x,y) ∈ S ×ˢ S from ⟨hx, hy⟩))
  · filter_upwards [ae_restrict_mem p.meas] with y hy
    exact hc.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
      (fun x hx => ⟨hx, hy⟩)

omit [SecondCountableTopology X] in
theorem row_mul_int (ha : ContinuousOn a S) {x : X} (hx : x ∈ S) :
    IntegrableOn (fun y => K x y * a y) S μ := by
  have h : ContinuousOn (K x) S := p.cont.comp
    ((continuous_const (y := x)).prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
  exact (h.mul ha).integrableOn_compact p.compact

omit [SecondCountableTopology X] in
theorem residual_cont (μ : Measure X) [IsLocallyFiniteMeasure μ] (hr : ContinuousOn ρ S)
    (hb : ContinuousOn b S) (hp : ∀ x ∈ S, 0 < b x) :
    ContinuousOn (residual (μ.restrict S) K ρ b) S :=
  (p.row_cont μ hb).sub (hr.div hb fun x hx => (hp x hx).ne')

def pair (K : X → X → ℝ) (a : X → ℝ) (z : X × X) := a z.1 * (K z.1 z.2 * a z.2)

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem pair_cont (ha : ContinuousOn a S) : ContinuousOn (pair K a) (S ×ˢ S) := by
  have h₁ : ContinuousOn (fun z : X × X => a z.1) (S ×ˢ S) :=
    ha.comp continuous_fst.continuousOn fun _ hz => hz.1
  exact h₁.mul (p.cont.mul (ha.comp continuous_snd.continuousOn (fun _ hz => hz.2)))

theorem pair_int (ha : ContinuousOn a S) :
    Integrable (pair K a) ((μ.restrict S).prod (μ.restrict S)) := by
  rw [Measure.prod_restrict]
  exact (p.pair_cont ha).integrableOn_compact (p.compact.prod p.compact)

theorem pair_weight_int {w : X → ℝ} (ha : ContinuousOn a S) (hw : ContinuousOn w S) :
    Integrable (fun z => pair K a z * w z.1) ((μ.restrict S).prod (μ.restrict S)) := by
  rw [Measure.prod_restrict]
  exact ((p.pair_cont ha).mul (hw.comp continuous_fst.continuousOn fun _ hz => hz.1))
    |>.integrableOn_compact (p.compact.prod p.compact)

theorem pair_integral (ha : ContinuousOn a S) :
    ∫ z, pair K a z ∂(μ.restrict S).prod (μ.restrict S) =
      ∫ x in S, a x * row (μ.restrict S) K a x ∂μ := by
  rw [integral_prod _ (p.pair_int ha)]
  simp only [pair, integral_const_mul, row]

theorem pair_weight_integral {w : X → ℝ} (ha : ContinuousOn a S) (hw : ContinuousOn w S) :
    ∫ z, pair K a z * w z.1 ∂(μ.restrict S).prod (μ.restrict S) =
      ∫ x in S, a x * row (μ.restrict S) K a x * w x ∂μ := by
  rw [integral_prod _ (p.pair_weight_int ha hw)]
  simp only [pair, integral_mul_const, integral_const_mul, row]

omit p in
theorem product_tangent {x y r s : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hs : 0 < s) :
    x*y + x*y*(log r-log x) + x*y*(log s-log y) ≤ r*s := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr hs) (mul_pos hx hy))
  rw [log_div (mul_pos hr hs).ne' (mul_pos hx hy).ne', log_mul hr.ne' hs.ne',
    log_mul hx.ne' hy.ne', le_sub_iff_add_le, le_div_iff₀ (mul_pos hx hy)] at h
  linarith

theorem tangent (μ : Measure X) [IsLocallyFiniteMeasure μ] (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (ha₀ : ∀ x ∈ S, 0 < a x) (hb₀ : ∀ x ∈ S, 0 < b x) :
    (∫ x in S, a x * row (μ.restrict S) K a x ∂μ) +
      2 * (∫ x in S, a x * row (μ.restrict S) K a x * (log (b x) - log (a x)) ∂μ) ≤
      ∫ x in S, b x * row (μ.restrict S) K b x ∂μ := by
  let w := fun x => log (b x) - log (a x)
  have hw : ContinuousOn w S :=
    (hb.log (fun x hx => (hb₀ x hx).ne')).sub (ha.log (fun x hx => (ha₀ x hx).ne'))
  let F := fun z => pair K a z * w z.1
  let M := (μ.restrict S).prod (μ.restrict S)
  have hF : Integrable F M := p.pair_weight_int ha hw
  have hS : Integrable (fun z => F z.swap) M := hF.swap
  have hT : Integrable (fun z => pair K a z + F z) M := (p.pair_int ha).add hF
  have h : ∫ z, pair K a z + F z + F z.swap ∂M ≤ ∫ z, pair K b z ∂M := by
    apply integral_mono_ae (hT.add hS) (p.pair_int hb)
    have hz : ∀ᵐ z ∂M, z ∈ S ×ˢ S := by
      unfold M
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (p.meas.prod p.meas)
    filter_upwards [hz] with z hze
    have hh := product_tangent (ha₀ _ hze.1) (ha₀ _ hze.2) (hb₀ _ hze.1) (hb₀ _ hze.2)
    simp only [Pi.add_apply, F, w, pair, Prod.fst_swap, Prod.snd_swap, p.symm z.2 hze.2 z.1 hze.1]
    linarith only [mul_le_mul_of_nonneg_left hh (p.nonneg _ hze.1 _ hze.2)]
  rw [integral_add hT hS, integral_add (p.pair_int ha) hF, integral_prod_swap F,
    p.pair_integral ha, p.pair_integral hb] at h
  have he : ∫ z, F z ∂M = ∫ x in S, a x * row (μ.restrict S) K a x *
      (log (b x) - log (a x)) ∂μ := p.pair_weight_integral ha hw
  rw [he] at h
  linarith

theorem gain_bounds (hr : ContinuousOn ρ S) (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (ha₀ : ∀ x ∈ S, 0 < a x) (hb₀ : ∀ x ∈ S, 0 < b x)
    (he : ∀ x ∈ S, a x * row (μ.restrict S) K a x = ρ x) :
    0 ≤ trialGain (μ.restrict S) K ρ a b ∧ trialGain (μ.restrict S) K ρ a b ≤
      2 * ∫ x in S, b x * residual (μ.restrict S) K ρ b x * (log (b x) - log (a x)) ∂μ := by
  have hla := ha.log (fun x hx => (ha₀ x hx).ne')
  have hlb := hb.log (fun x hx => (hb₀ x hx).ne')
  have ia : IntegrableOn (fun x => ρ x*log (a x)) S μ :=
    (hr.mul hla).integrableOn_compact p.compact
  have ib : IntegrableOn (fun x => ρ x*log (b x)) S μ :=
    (hr.mul hlb).integrableOn_compact p.compact
  have hmass : (∫ x in S, a x * row (μ.restrict S) K a x ∂μ) = ∫ x in S, ρ x ∂μ :=
    setIntegral_congr_fun p.meas (fun x hx => he x hx)
  have hlog : (∫ x in S, a x * row (μ.restrict S) K a x * (log (b x)-log (a x)) ∂μ) =
      (∫ x in S, ρ x*log (b x) ∂μ) - (∫ x in S, ρ x*log (a x) ∂μ) := by
    rw [← integral_sub ib ia]
    exact setIntegral_congr_fun p.meas fun x hx => by rw [he x hx, mul_sub]
  have ht := p.tangent μ ha hb ha₀ hb₀
  rw [hmass, hlog] at ht
  unfold trialGain
  refine ⟨by linarith, ?_⟩
  have hi : IntegrableOn (fun x => b x * row (μ.restrict S) K b x * (log (a x)-log (b x)))
      S μ := ((hb.mul (p.row_cont μ hb)).mul (hla.sub hlb)).integrableOn_compact p.compact
  have hu := p.tangent μ hb ha hb₀ ha₀
  rw [hmass] at hu
  have hR : (∫ x in S, b x * residual (μ.restrict S) K ρ b x * (log (b x) - log (a x)) ∂μ) =
      (∫ x in S, ρ x*log (a x) ∂μ) - (∫ x in S, ρ x*log (b x) ∂μ) -
        ∫ x in S, b x * row (μ.restrict S) K b x * (log (a x)-log (b x)) ∂μ := by
    rw [← integral_sub ia ib, ← integral_sub (ia.fun_sub ib) hi]
    apply setIntegral_congr_fun p.meas
    intro x hx
    dsimp only [residual]
    rw [mul_sub (b x), mul_div_cancel₀ _ (hb₀ x hx).ne']
    ring
  rw [hR]
  linarith

end CompactKernel
end SinkhornBoundary
