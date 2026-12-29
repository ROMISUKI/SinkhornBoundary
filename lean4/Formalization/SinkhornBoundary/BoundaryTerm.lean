module

public import Formalization.SinkhornBoundary.LayerMoments

/-! ## The two logarithmic moments in the self-cost

The interval is dilated to the positive ray and the test function is
extended by zero. Its first-order Taylor error is still quadratically
bounded beyond the far endpoint, where the argument is at least `L`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def endpointSum (L : ℝ) (ρ : ℝ → ℝ) := ρ 0 + ρ L
def inwardSum (L : ℝ) (ρ : ℝ → ℝ) := slope L ρ 0 - slope L ρ L
def layerTerm (L h : ℝ) (ρ : ℝ → ℝ) := 2 * ∫ x, ρ x * log (layer profile L h x) ∂dx L

variable {L h A : ℝ} {ρ f : ℝ → ℝ}

theorem reflect_mem {x : ℝ} (hx : x ∈ seg L) : L-x ∈ seg L :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem layerTerm_eq (hL : 0 ≤ L) (hh : 0 < h) (hf : ContinuousOn ρ (seg L)) :
    layerTerm L h ρ = 2 * (∫ x, (ρ x + ρ (L-x)) * log (profile (x/h)) ∂dx L) := by
  have hm := isProfile_profile
  have hl : ContinuousOn (fun x => log (profile x)) ray :=
    hm.cont.log (fun x hx => (hm.pos _ hx).ne')
  have hi : Integrable (fun x => ρ x * log (profile (x/h))) (dx L) :=
    (hf.mul (hl.comp (f := fun x => x/h) (by fun_prop)
      (fun _ hx => div_nonneg hx.1 hh.le))).integrableOn_Icc
  have hj : Integrable (fun x => ρ x * log (profile ((L-x)/h))) (dx L) :=
    (hf.mul (hl.comp (f := fun x => (L-x)/h) (by fun_prop)
      (fun _ hx => div_nonneg (sub_nonneg.mpr hx.2) hh.le))).integrableOn_Icc
  have hk : Integrable (fun x => ρ (L-x) * log (profile (x/h))) (dx L) :=
    ((hf.comp (f := fun x => L-x) (by fun_prop) (fun _ hx => reflect_mem hx)).mul
      (hl.comp (f := fun x => x/h) (by fun_prop)
        (fun _ hx => div_nonneg hx.1 hh.le))).integrableOn_Icc
  unfold layerTerm
  congr 1
  simp_rw [add_mul, integral_add hi hk]
  rw [← seg_reflect hL (fun x => ρ (L-x) * log (profile (x/h)))]
  simp only [sub_sub_cancel]
  rw [← integral_add hi hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [layer, log_mul (hm.pos _ (div_nonneg hx.1 hh.le)).ne'
    (hm.pos _ (div_nonneg (sub_nonneg.mpr hx.2) hh.le)).ne', mul_add]

theorem log_integrable : Integrable (fun x => log (profile x)) ν := by
  change IntegrableOn (fun x => log (profile x)) (Ici 0) volume
  simpa only [pow_zero, one_mul] using isProfile_profile.log_moment_integrable 0

theorem log_integral : ∫ x, log (profile x) ∂ν = C := by simp [C, logMoment, ν, ray]

theorem dilated_log (hL : 0 ≤ L) (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ x, f x * log (profile (x/h)) ∂dx L) =
      h * ∫ s, (seg L).indicator f (h*s) * log (profile s) ∂ν := by
  have he := seg_scale hL hh (fun s => f (h*s) * log (profile s))
  simp only [mul_div_cancel₀ _ hh.ne'] at he
  rw [he]
  congr 1
  have hs : seg (L/h) ⊆ ray := fun _ hx => hx.1
  rw [dx, ← Measure.restrict_restrict_of_subset hs, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s h₀
  have hi : h*s ∈ seg L ↔ s ∈ seg (L/h) := by
    simp only [seg, mem_Icc, mul_nonneg hh.le (show 0 ≤ s from h₀), true_and,
      show 0 ≤ s from h₀, le_div_iff₀ hh, mul_comm s h]
  by_cases ht : s ∈ seg (L/h)
  · rw [indicator_of_mem ht, indicator_of_mem (hi.mpr ht)]
  simp only [indicator_of_notMem ht, indicator_of_notMem (mt hi.mp ht), zero_mul]

theorem log_layer_taylor (hL : 0 < L) (hf : ContinuousOn f (seg L)) {a b T : ℝ}
    (ht : ∀ x ∈ seg L, |f x - a - b*x| ≤ T*x^2) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h →
      |(∫ x, f x * log (profile (x/h)) ∂dx L) - (h*C*a + h^2*C₁*b)| ≤ D*h^3 := by
  let W := |T| + |a| / L^2 + |b| / L
  have hw : 0 ≤ W := by unfold W; positivity
  have ht' (x : ℝ) (hx : 0 ≤ x) :
      |(seg L).indicator f x - a - b*x| ≤ W*x^2 := by
    by_cases hy : x ≤ L
    · rw [indicator_of_mem (show x ∈ seg L from ⟨hx,hy⟩)]
      have hTW : T ≤ W := (le_abs_self T).trans (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity))
      exact (ht x ⟨hx,hy⟩).trans (mul_le_mul_of_nonneg_right hTW (sq_nonneg _))
    rw [indicator_of_notMem (show x ∉ seg L from fun h => hy h.2),
      show 0-a-b*x = -(a+b*x) by ring, abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hx]
    have hx' := le_of_not_ge hy
    have h₁ : |a| ≤ |a| / L^2 * x^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      gcongr
    have h₂ : |b| * x ≤ |b| / L * x^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_assoc, sq]
      gcongr
    unfold W
    linarith only [h₁, h₂, mul_nonneg (abs_nonneg T) (sq_nonneg x)]
  let M := ∫ s, |s^2 * log (profile s)| ∂ν
  have hm : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨W*M, by positivity, fun h hh => ?_⟩
  let g := fun s => (seg L).indicator f (h*s)
  have hi : Integrable (fun s => g s * log (profile s)) ν := by
    obtain ⟨B, hb⟩ := isCompact_Icc.bddAbove_image hf.abs
    have hb₀ : 0 ≤ B := (abs_nonneg _).trans
      (hb (mem_image_of_mem _ (left_mem_Icc.mpr hL.le)))
    have hg : Measurable g := by
      classical
      have h : Measurable ((seg L).indicator f) := by
        convert hf.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Icc using 1
        ext x
        by_cases hx : x ∈ seg L <;> simp [hx]
      exact h.comp (measurable_const.mul measurable_id)
    refine log_integrable.bdd_mul (c := B) hg.aestronglyMeasurable (.of_forall fun s => ?_)
    unfold g
    by_cases hs : h*s ∈ seg L
    · rw [indicator_of_mem hs]; exact hb (mem_image_of_mem _ hs)
    rw [indicator_of_notMem hs, norm_zero]; exact hb₀
  have hj : Integrable (fun s => a * log (profile s)) ν := log_integrable.const_mul _
  have hk : Integrable (fun s => b*h * (s * log (profile s))) ν := by
    simpa only [pow_one] using (isProfile_profile.log_moment_integrable 1).const_mul (b*h)
  have h₂ : Integrable (fun s => |s^2 * log (profile s)|) ν :=
    (isProfile_profile.log_moment_integrable 2).abs
  have h₁ : ∫ s, s * log (profile s) ∂ν = C₁ := by simp [C₁, logMoment, ν, ray]
  rw [dilated_log hL.le hh, show h*C*a + h^2*C₁*b = h*(a*C + b*h*C₁) by ring,
    ← mul_sub, abs_mul, abs_of_pos hh, show W*M*h^3 = h*(W*h^2*M) by ring]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [← log_integral, ← h₁, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hj hk, ← integral_sub hi (hj.fun_add hk), ← Real.norm_eq_abs]
  unfold M
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (h₂.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs, show g s * log (profile s) -
      (a * log (profile s) + b*h*(s * log (profile s))) =
      (g s - a - b*(h*s))*log (profile s) by ring, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
  have hh' := ht' _ (mul_nonneg hh.le hs)
  rw [mul_pow] at hh'
  exact (mul_le_mul_of_nonneg_right hh' (abs_nonneg _)).trans_eq (by ring)

theorem layer_expansion (hL : 0 < L) (p : SmoothBounds L ρ A) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h →
      |layerTerm L h ρ - (2*C*h*endpointSum L ρ + h^2*(2*C₁*inwardSum L ρ))| ≤ D*h^3 := by
  let f := fun x => ρ x + ρ (L-x)
  have hf : ContinuousOn f (seg L) :=
    p.cont.add (p.cont.comp (f := fun x => L-x) (by fun_prop) (fun _ hx => reflect_mem hx))
  have ht (x : ℝ) (hx : x ∈ seg L) :
      |f x - endpointSum L ρ - inwardSum L ρ*x| ≤ 2*A*x^2 := by
    have hl := p.taylor 0 (left_mem_Icc.mpr hL.le) x hx
    have hr := p.taylor L (right_mem_Icc.mpr hL.le) (L-x) (reflect_mem hx)
    rw [sub_zero] at hl
    rw [show L-x-L = -x by ring, neg_sq] at hr
    unfold f endpointSum inwardSum
    rw [show ρ x+ρ (L-x)-(ρ 0+ρ L)-(slope L ρ 0-slope L ρ L)*x =
        (ρ x-ρ 0-slope L ρ 0*x) + (ρ (L-x)-ρ L-slope L ρ L*(-x)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))
  obtain ⟨D, hd, h⟩ := log_layer_taylor hL hf ht
  refine ⟨2*D, by positivity, fun h' hh => ?_⟩
  rw [layerTerm_eq hL.le hh p.cont, show 2*C*h'*endpointSum L ρ +
    h'^2*(2*C₁*inwardSum L ρ) = 2*(h'*C*endpointSum L ρ + h'^2*C₁*inwardSum L ρ) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc 2 D]
  exact mul_le_mul_of_nonneg_left (h h' hh) (by norm_num)

end SinkhornBoundary
