module

public import Formalization.SinkhornBoundary.ThirdLayer

/-! ## Uniform moment estimates along a finite segment of a normal ray -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

variable {r h a b D : ℝ} {w F : ℝ → ℝ}

def absoluteRayMoment (F : ℝ → ℝ) (n : ℕ) := ∫ s, |s^n * F s| ∂ν

theorem absoluteRayMoment_nn (F : ℝ → ℝ) (n : ℕ) : 0 ≤ absoluteRayMoment F n :=
  integral_nonneg fun _ => abs_nonneg _

theorem dilated_ray (hr : 0 ≤ r) (hh : 0 < h) (w F : ℝ → ℝ) :
    (∫ t, w t * F (t/h) ∂dx r) = h * ∫ s, (seg r).indicator w (h*s) * F s ∂ν := by
  have he := seg_scale hr hh (fun s => w (h*s) * F s)
  simp only [mul_div_cancel₀ _ hh.ne'] at he
  rw [he]
  congr 1
  have hs : seg (r/h) ⊆ ray := fun _ hx => hx.1
  rw [dx,← Measure.restrict_restrict_of_subset hs,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s h₀
  have hi : h*s ∈ seg r ↔ s ∈ seg (r/h) := by
    simp only [seg,mem_Icc,mul_nonneg hh.le (show 0 ≤ s from h₀),true_and,
      show 0 ≤ s from h₀,le_div_iff₀ hh,mul_comm s h]
  by_cases ht : s ∈ seg (r/h)
  · rw [indicator_of_mem ht,indicator_of_mem (hi.mpr ht)]
  simp only [indicator_of_notMem ht,indicator_of_notMem (mt hi.mp ht),zero_mul]

theorem normal_moments (hr : 0 < r) (hh : 0 < h) (hw : ContinuousOn w (seg r))
    (n : ℕ) (hF : Integrable F ν) (h₁ : Integrable (fun s => s*F s) ν)
    (hn : Integrable (fun s => s^n * F s) ν)
    (he : ∀ t : ℝ, 0 ≤ t → |(seg r).indicator w t - a - b*t| ≤ D*t^n) :
    |(∫ t, w t * F (t/h) ∂dx r) -
      (h*(∫ s, F s ∂ν)*a + h^2*(∫ s, s*F s ∂ν)*b)| ≤ D*absoluteRayMoment F n*h^(n+1) := by
  let g := fun s => (seg r).indicator w (h*s)
  have hi : Integrable (fun s => g s*F s) ν := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    have hb := (norm_nonneg _).trans (hB _ (left_mem_Icc.mpr hr.le))
    have hg : Measurable g := (seg_indicator_meas hw).comp (measurable_const.mul measurable_id)
    apply hF.bdd_mul (c := B) hg.aestronglyMeasurable
    filter_upwards with s
    unfold g
    by_cases hs : h*s ∈ seg r
    · rw [indicator_of_mem hs]; exact hB _ hs
    rw [indicator_of_notMem hs,norm_zero]; exact hb
  rw [dilated_ray hr.le hh,show h*(∫ s, F s ∂ν)*a + h^2*(∫ s, s*F s ∂ν)*b =
    h * (a*(∫ s, F s ∂ν) + b*h*(∫ s, s*F s ∂ν)) by ring,← mul_sub,abs_mul,abs_of_pos hh,
    show D*absoluteRayMoment F n*h^(n+1) = h*(D*h^n*absoluteRayMoment F n) by ring]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hF.const_mul _) (h₁.const_mul _),
    ← integral_sub hi ((hF.const_mul _).fun_add (h₁.const_mul _)),← Real.norm_eq_abs,
    absoluteRayMoment,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hn.abs.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs,show g s*F s - (a*F s+b*h*(s*F s)) =
      (g s-a-b*(h*s))*F s by ring,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (show 0 ≤ s from hs) n)]
  have hd := he _ (mul_nonneg hh.le hs)
  rw [mul_pow] at hd
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans_eq (by ring)

theorem normal_log_moments (hr : 0 < r) (hh : 0 < h) (hw : ContinuousOn w (seg r))
    (n : ℕ) (he : ∀ t : ℝ, 0 ≤ t → |(seg r).indicator w t - a - b*t| ≤ D*t^n) :
    |(∫ t, w t * log (profile (t/h)) ∂dx r) - (h*C*a + h^2*C₁*b)| ≤
      D*absoluteRayMoment (fun s => log (profile s)) n*h^(n+1) := by
  have h₁ : Integrable (fun s => s*log (profile s)) ν := by
    change IntegrableOn (fun s => s*log (profile s)) (Ici 0)
    simpa only [pow_one] using isProfile_profile.log_moment_integrable 1
  have hs : ∫ s, s*log (profile s) ∂ν = C₁ := by simp [C₁,logMoment,ν,ray]
  simpa only [log_integral,hs] using normal_moments hr hh hw n log_integrable h₁
    (isProfile_profile.log_moment_integrable n) he

theorem extend_linear (hr : 0 < r) (hd : 0 ≤ D) {B : ℝ} (ha : |a| ≤ B)
    (hw : ∀ t ∈ seg r, |w t - a| ≤ D*t) :
    ∀ t : ℝ, 0 ≤ t → |(seg r).indicator w t - a - 0*t| ≤ (D+B/r)*t^1 := by
  intro t ht
  rw [zero_mul,sub_zero,pow_one,add_mul]
  have hb := (abs_nonneg _).trans ha
  by_cases h : t ≤ r
  · rw [indicator_of_mem (show t ∈ seg r from ⟨ht,h⟩)]
    exact (hw t ⟨ht,h⟩).trans (le_add_of_nonneg_right (by positivity))
  rw [indicator_of_notMem (show t ∉ seg r from fun hx => h hx.2),zero_sub,abs_neg]
  apply le_add_of_nonneg_of_le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  exact mul_le_mul ha (le_of_not_ge h) hr.le hb

theorem extend_quadratic (hr : 0 < r) (hd : 0 ≤ D) {B L : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ L)
    (hw : ∀ t ∈ seg r, |w t - a - b*t| ≤ D*t^2) :
    ∀ t : ℝ, 0 ≤ t → |(seg r).indicator w t - a - b*t| ≤ (D+B/r^2+L/r)*t^2 := by
  intro t ht
  have hB := (abs_nonneg _).trans ha
  have hL := (abs_nonneg _).trans hb
  by_cases h : t ≤ r
  · rw [indicator_of_mem (show t ∈ seg r from ⟨ht,h⟩)]
    exact (hw t ⟨ht,h⟩).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) (sq_nonneg _))
  rw [indicator_of_notMem (show t ∉ seg r from fun hx => h hx.2),
    show 0-a-b*t = -(a+b*t) by ring,abs_neg,add_mul,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht]
  have hrt := le_of_not_ge h
  apply add_le_add
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    gcongr
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,sq,mul_assoc]
  gcongr

end SinkhornBoundary
