module

public import Formalization.SinkhornBoundary.Primitive
public import Formalization.SinkhornBoundary.Self

/-! ## Quantiles, entropy, Fisher information and the endpoint chain rule -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace SinkhornBoundary

structure Quantile (L : ℝ) (f : ℝ → ℝ) (X : ℝ ≃o ℝ) : Prop where
  cdf : Parametrization L 1 f X.symm
  smooth : ContDiffOn ℝ 2 f (seg L)

def traceDensity (f : ℝ → ℝ) (X : ℝ ≃o ℝ) (s : ℝ) := f (X s)
def shiftedLaw (L : ℝ) (f : ℝ → ℝ) (a : ℝ) := translate (intervalLaw L f) a
def position (X Z : ℝ ≃o ℝ) (a z : ℝ) := X (Z.symm z) + a

variable {L R : ℝ} {f g p : ℝ → ℝ} {X Z : ℝ ≃o ℝ}

theorem quantile_exists (hL : 0 < L) (hp : Density volume (seg L) f)
    (hf : ContDiffOn ℝ 2 f (seg L)) : ∃ X, Quantile L f X := by
  obtain ⟨Y,hy⟩ := primitive_iso hL hp.cont hp.pos
  have hm : ∫ x, f x ∂dx L = 1 := hp.mass
  rw [hm] at hy
  exact ⟨Y.symm,hy,hf⟩

namespace Quantile

variable (q : Quantile L f X)
include q

theorem length : 0 < L := q.cdf.length

theorem density : Density volume (seg L) f := by
  refine ⟨isCompact_Icc,q.smooth.continuousOn,q.cdf.pos,?_⟩
  have ht := q.cdf.integral (fun _ => 1)
  rw [seg_const zero_le_one,one_mul] at ht
  simpa only [mul_one] using ht.symm

theorem forward : Parametrization 1 L (fun s => (traceDensity f X s)⁻¹) X :=
  q.cdf.inverse

theorem X_smooth : ContDiffOn ℝ 2 X (seg 1) :=
  q.cdf.inverse_smooth (q.smooth.of_le (by norm_num))

theorem trace_smooth : ContDiffOn ℝ 2 (traceDensity f X) (seg 1) :=
  q.smooth.comp q.X_smooth q.forward.maps

theorem trace_pos (s : ℝ) (hs : s ∈ seg 1) : 0 < traceDensity f X s :=
  q.cdf.pos _ (q.forward.maps hs)

theorem trace_left : traceDensity f X 0 = f 0 := by rw [traceDensity,q.forward.left]
theorem trace_right : traceDensity f X 1 = f L := by rw [traceDensity,q.forward.right]

theorem distribution (x : ℝ) (hx : x ∈ seg L) :
    X.symm x = ∫ t, f t ∂dx x := by
  rw [dx,seg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1,
    seg_ftc q.density.cont (fun t ht => (q.cdf.deriv t ht).hasDerivWithinAt)
      (left_mem_Icc.mpr q.length.le) hx, q.cdf.left, sub_zero]

theorem identity (s : ℝ) (hs : s ∈ seg 1) :
    (∫ t, f t ∂dx (X s)) = s := by
  rw [← q.distribution _ (q.forward.maps hs), X.symm_apply_apply]

theorem change (F : ℝ → ℝ) :
    (∫ x, f x * F x ∂dx L) = ∫ s, F (X s) ∂dx 1 := by
  rw [q.forward.integral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  exact inv_mul_cancel_left₀ (q.trace_pos _ hs).ne' _

theorem law_integral (F : ℝ → ℝ) :
    (∫ x, F x ∂intervalLaw L f) = ∫ s, F (X s) ∂dx 1 := by
  rw [intervalLaw,q.density.integral]
  exact q.change F

theorem map : (dx 1).map X = intervalLaw L f := by
  have hm := X.continuous.measurable
  let : IsProbabilityMeasure (intervalLaw L f) := q.density.prob
  ext S hS
  rw [← ofReal_setIntegral_one _ S, ← ofReal_setIntegral_one (intervalLaw L f) S,
    ← integral_indicator hS, ← integral_indicator hS,
    integral_map hm.aemeasurable ((measurable_const.indicator hS).aestronglyMeasurable),
    q.law_integral]

theorem reversible (r : Quantile R g Z) (a : ℝ) :
    Reversible (intervalLaw R g) (shiftedLaw L f a) (position X Z a) := by
  have hm : Measurable (position X Z a) :=
    ((X.continuous.comp Z.symm.continuous).add continuous_const).measurable
  have hn : Measurable (affine 1 a) := by unfold affine; fun_prop
  refine ⟨hm,?_,fun y => Z (X.symm (y-a)),
    (Z.continuous.comp (X.symm.continuous.comp (continuous_id.sub continuous_const))).measurable,?_⟩
  · rw [shiftedLaw,translate,← r.map,← q.map,Measure.map_map hm Z.continuous.measurable,
      Measure.map_map hn X.continuous.measurable]
    congr 1
    ext t
    simp [position,affine]
  · filter_upwards with z
    simp [position]

theorem entropy : intervalEnt L f = ∫ s, log (traceDensity f X s) ∂dx 1 :=
  q.change (fun x => log (f x))

theorem slope_change (hp : ContDiffOn ℝ 2 p (seg L)) (s : ℝ) (hs : s ∈ seg 1) :
    slope L p (X s) = traceDensity f X s * slope 1 (p ∘ X) s := by
  have hi := (hp.differentiableOn (by norm_num) _ (q.forward.maps hs)).hasDerivWithinAt
  have hd := hi.comp s (q.forward.deriv s hs).hasDerivWithinAt q.forward.maps
  have he := hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  rw [slope,slope,he]
  have hh := q.trace_pos s hs
  field_simp

theorem slope_trace (s : ℝ) (hs : s ∈ seg 1) :
    slope L f (X s) = traceDensity f X s * slope 1 (traceDensity f X) s :=
  q.slope_change q.smooth s hs

theorem inward :
    inwardSum L f = traceDensity f X 0 * slope 1 (traceDensity f X) 0 -
      traceDensity f X 1 * slope 1 (traceDensity f X) 1 := by
  rw [← q.slope_trace 0 (left_mem_Icc.mpr zero_le_one),
    ← q.slope_trace 1 (right_mem_Icc.mpr zero_le_one),q.forward.left,q.forward.right,inwardSum]

theorem fisher_eq :
    fisher L f = ∫ s, slope 1 (traceDensity f X) s^2 ∂dx 1 := by
  rw [fisher,q.forward.integral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [q.slope_trace s hs]
  have hh := q.trace_pos s hs
  change (traceDensity f X s)⁻¹ * ((traceDensity f X s * _)^2 / traceDensity f X s) = _
  field_simp

end Quantile
end SinkhornBoundary
