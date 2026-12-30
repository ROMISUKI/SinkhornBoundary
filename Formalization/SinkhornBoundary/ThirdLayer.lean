module

public import Formalization.SinkhornBoundary.DefectLimit
public import Mathlib.Analysis.Calculus.Taylor

/-! ## The third term in the integral of the two logarithmic layers

The derivatives at zero and at the far endpoint are taken within the
original segment. The extension by zero only occurs under the integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped Topology

namespace SinkhornBoundary

def secondSlope (L : ℝ) (f : ℝ → ℝ) := slope L (slope L f)

variable {f : ℝ → ℝ} {x L A : ℝ}

theorem ray_start : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem seg_start (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h*s ∈ seg L := by
  have ht : Tendsto (fun h : ℝ => h*s) (𝓝[>] 0) (𝓝 0) := by simpa using ray_start.mul_const s
  filter_upwards [ht.eventually (gt_mem_nhds hL),self_mem_nhdsWithin] with h hh hp
  exact ⟨mul_nonneg (le_of_lt hp) hs,hh.le⟩

theorem seg_indicator_meas (hf : ContinuousOn f (seg L)) :
    Measurable ((seg L).indicator f) := by
  classical
  convert hf.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Icc using 1
  ext x
  by_cases hx : x ∈ seg L <;> simp [hx]

/-- Second-order Peano expansion along a fixed feasible direction.
In particular the direction may be zero. -/
theorem slope_limit (hf : ContDiffOn ℝ 2 f (seg L)) (hx : x ∈ seg L) {s : ℝ}
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, x+h*s ∈ seg L) :
    Tendsto (fun h => (f (x+h*s)-f x-slope L f x*(h*s))/h^2)
      (𝓝[>] 0) (𝓝 (secondSlope L f x/2*s^2)) := by
  have ht : Tendsto (fun h : ℝ => x+h*s) (𝓝[>] 0) (𝓝[seg L] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hs⟩
    simpa using (ray_start.mul_const s).const_add x
  have h₀ := (taylor_isLittleO (n := 2) (convex_Icc _ _) hx hf).tendsto_div_nhds_zero.comp ht
  have he (y : ℝ) : taylorWithinEval f 2 (seg L) x y =
      f x + slope L f x*(y-x) + secondSlope L f x/2*(y-x)^2 := by
    rw [show 2 = 1+1 from rfl,taylorWithinEval_succ,taylorWithinEval_succ,
      taylor_within_zero_eval,iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one]
    norm_num [secondSlope,slope,smul_eq_mul]
    ring
  by_cases hz : s = 0
  · simp [hz]
  have h₁ := (h₀.mul_const (s^2)).add_const (secondSlope L f x/2*s^2)
  rw [zero_mul,zero_add] at h₁
  apply h₁.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [Function.comp_apply,he,add_sub_cancel_left]
  field_simp
  ring

def folded (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x + f (L-x)

theorem folded_cont (hf : ContinuousOn f (seg L)) : ContinuousOn (folded L f) (seg L) :=
  hf.add (hf.comp (f := fun x => L-x) (by fun_prop) fun _ hx => reflect_mem hx)

def layerQuot (L : ℝ) (f : ℝ → ℝ) (h s : ℝ) :=
  ((seg L).indicator (folded L f) (h*s) - endpointSum L f - inwardSum L f*(h*s))/h^2

theorem layerQuot_limit (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (seg L)) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun h => layerQuot L f h s) (𝓝[>] 0)
      (𝓝 (endpointSum L (secondSlope L f)/2*s^2)) := by
  have ht := seg_start hL s hs
  have ha := slope_limit hf (left_mem_Icc.mpr hL.le) (s := s) (by simpa using ht)
  have hb := slope_limit hf (right_mem_Icc.mpr hL.le) (s := -s)
    (by simpa only [mul_neg,← sub_eq_add_neg] using ht.mono fun _ h => reflect_mem h)
  rw [neg_sq] at hb
  rw [endpointSum,add_div,add_mul]
  apply (ha.add hb).congr'
  filter_upwards [ht] with h hh
  simp only [layerQuot,indicator_of_mem hh,folded,endpointSum,inwardSum,zero_add,mul_neg,
    ← sub_eq_add_neg]
  ring

theorem layerQuot_bound (hL : 0 < L) (p : SmoothBounds L f A) :
    ∃ W : ℝ, ∀ h : ℝ, 0 < h → ∀ s, 0 ≤ s → |layerQuot L f h s| ≤ W*s^2 := by
  let a := endpointSum L f
  let b := inwardSum L f
  let W := 2*A + |a|/L^2 + |b|/L
  have hp := p.pos
  have ht (x : ℝ) (hx : 0 ≤ x) :
      |(seg L).indicator (folded L f) x - a - b*x| ≤ W*x^2 := by
    by_cases hy : x ∈ seg L
    · rw [indicator_of_mem hy]
      have hl := p.taylor 0 (left_mem_Icc.mpr hL.le) x hy
      have hr := p.taylor L (right_mem_Icc.mpr hL.le) (L-x) (reflect_mem hy)
      rw [sub_zero] at hl
      rw [show L-x-L = -x by ring,neg_sq] at hr
      rw [show folded L f x-a-b*x = (f x-f 0-slope L f 0*x) +
        (f (L-x)-f L-slope L f L*(-x)) by unfold folded a b endpointSum inwardSum; ring]
      apply ((abs_add_le _ _).trans (add_le_add hl hr)).trans
      rw [← add_mul,← two_mul]
      have hw : 2*A ≤ W := le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity)
      exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    have hx' : L < x := lt_of_not_ge fun h => hy ⟨hx,h⟩
    rw [indicator_of_notMem hy,show 0-a-b*x = -(a+b*x) by ring,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hx]
    have h₁ : |a| ≤ |a|/L^2*x^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; gcongr
    have h₂ : |b| * x ≤ |b|/L*x^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hL,mul_assoc,sq]; gcongr
    unfold W
    linarith only [h₁,h₂,mul_nonneg hp.le (sq_nonneg x)]
  refine ⟨W,fun h hh s hs => ?_⟩
  rw [layerQuot,abs_div,abs_of_pos (pow_pos hh 2),div_le_iff₀ (by positivity)]
  exact (ht _ (mul_nonneg hh.le hs)).trans_eq (by ring)

theorem layer_third (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (seg L)) :
    Tendsto (fun h => (layerTerm L h f -
      (2*C*h*endpointSum L f + h^2*(2*C₁*inwardSum L f)))/h^3)
      (𝓝[>] 0) (𝓝 (C₂*endpointSum L (secondSlope L f))) := by
  obtain ⟨A,p⟩ := smooth_bounds hL hf
  obtain ⟨W,hw⟩ := layerQuot_bound hL p
  let F := fun h s => layerQuot L f h s * log (profile s)
  let a := endpointSum L (secondSlope L f)/2
  have hi : Integrable (fun s => s^2 * log (profile s)) ν :=
    isProfile_profile.log_moment_integrable 2
  have ht := seg_indicator_meas (folded_cont p.cont)
  have hmeas (h : ℝ) : AEStronglyMeasurable (F h) ν := by
    have hq : Measurable (layerQuot L f h) := by unfold layerQuot; fun_prop
    exact hq.aestronglyMeasurable.mul log_integrable.aestronglyMeasurable
  have hlim : Tendsto (fun h => ∫ s, F h s ∂ν) (𝓝[>] 0) (𝓝 (a*C₂)) := by
    rw [show C₂ = ∫ s, s^2*log (profile s) ∂ν from rfl,← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => W*|s^2*log (profile s)|) (.of_forall hmeas) ?_ (hi.abs.const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [ae_ray] with s hs
      unfold F
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg s),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw h hh s hs) (abs_nonneg _)
    · filter_upwards [ae_ray] with s hs
      rw [← mul_assoc]
      exact (layerQuot_limit hL hf s hs).mul_const _
  rw [show C₂ * endpointSum L (secondSlope L f) = 2*(a*C₂) by unfold a; ring]
  apply (hlim.const_mul 2).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  let T := (seg L).indicator (folded L f)
  have i₀ : Integrable (fun s => T (h*s)*log (profile s)) ν := by
    refine log_integrable.bdd_mul (c := A+A)
      (ht.comp (measurable_const.mul measurable_id)).aestronglyMeasurable (.of_forall fun s => ?_)
    unfold T
    by_cases hs : h*s ∈ seg L
    · rw [indicator_of_mem hs,Real.norm_eq_abs,folded]
      exact (abs_add_le _ _).trans (add_le_add (p.size _ hs) (p.size _ (reflect_mem hs)))
    rw [indicator_of_notMem hs,norm_zero]
    exact add_nonneg p.pos.le p.pos.le
  have i₁ := log_integrable.const_mul (endpointSum L f)
  have i₂ : Integrable (fun s => inwardSum L f*h*(s*log (profile s))) ν := by
    simpa only [pow_one] using (isProfile_profile.log_moment_integrable 1).const_mul (inwardSum L f*h)
  have he (s) : F h s = (T (h*s)*log (profile s) - endpointSum L f*log (profile s) -
      inwardSum L f*h*(s*log (profile s)))/h^2 := by unfold F layerQuot T; ring
  have h₁ : ∫ s, s*log (profile s) ∂ν = C₁ := by simp [C₁,logMoment,ν,ray]
  have i₃ : Integrable (fun s => T (h*s)*log (profile s) - endpointSum L f*log (profile s)) ν :=
    i₀.sub i₁
  simp_rw [he]
  rw [integral_div,integral_sub i₃ i₂,integral_sub i₀ i₁,integral_const_mul,
    integral_const_mul,log_integral,h₁,layerTerm_eq hL.le hp p.cont,dilated_log hL.le hp]
  unfold T folded
  field_simp
  ring

end SinkhornBoundary
