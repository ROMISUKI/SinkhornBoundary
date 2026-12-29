module
public import Formalization.SinkhornBoundary.Supplement.AreaIdentity
public import Formalization.SinkhornBoundary.Supplement.Curvature
public import Formalization.SinkhornBoundary.ThirdLayer
public import Formalization.SinkhornBoundary.RayResponse
public import Formalization.SinkhornBoundary.RowTaylor

/-! Uniform integration of Taylor estimates on inward normal segments.
The upper endpoint of the segment can be fixed independently of the
boundary point. Extension by zero accounts for the tail of each moment. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Real Metric
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

def LocalizedWeight (g : ℝ → ℝ) : Prop :=
  ContinuousOn g ray ∧ ∃ c > 0, ∃ D > 0, ∀ s, 0 ≤ s → |g s| ≤ D*exp (-c*s)

def moment (g : ℝ → ℝ) (i : ℕ) : ℝ := ∫ s, s^i*g s ∂ν
def absMoment (g : ℝ → ℝ) (i : ℕ) : ℝ := ∫ s, |s^i*g s| ∂ν

theorem log_local : LocalizedWeight (fun s ↦ log (profile s)) :=
  ⟨isProfile_profile.log_cont,isProfile_profile.log_decay⟩

theorem flux_local : LocalizedWeight (flux profile) := by
  have he : flux profile = fun s ↦ -2 * rayDrift profile s := by
    funext s
    rw [rayDrift_eq]
    ring
  rw [he]
  obtain ⟨c,hc,D,hD,hd⟩ := isProfile_profile.drift_decay
  refine ⟨continuousOn_const.mul isProfile_profile.drift_cont,c,hc,2*D,by positivity,
    fun s hs ↦ ?_⟩
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd s hs) (by norm_num)

theorem flux_moment : moment (flux profile) 0 = 1/2 := by
  simpa [moment] using isProfile_profile.integral_flux

theorem exp_local {c : ℝ} (hc : 0 < c) : LocalizedWeight (fun s ↦ exp (-c*s)) :=
  ⟨by fun_prop,c,hc,1,one_pos,fun s _ ↦ by rw [abs_of_pos (exp_pos _),one_mul]⟩

variable {g w : ℝ → ℝ} {a b A B T d h : ℝ} {m : ℕ}

namespace LocalizedWeight
variable (hg : LocalizedWeight g)
include hg

theorem int (j : ℕ) : Integrable (fun s ↦ s^j*g s) ν := by
  obtain ⟨hc,c,hc',_,_,hd⟩ := hg
  exact (moment_of_decay hc' hc hd j).1

theorem mass : Integrable g ν := by simpa using hg.int 0

theorem tail (hd : 0 < d) (j : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h → ∀ t ≥ d, |g (t/h)| ≤ D*h^j := by
  obtain ⟨_,c,hc,K,hK,hg'⟩ := hg
  refine ⟨K*(j.factorial/(c*d)^j),by positivity,fun h hh t ht ↦ ?_⟩
  apply (hg' _ (div_nonneg (hd.le.trans ht) hh.le)).trans
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply le_trans _ (exp_tail_pow (mul_pos hc hd) hh j)
  rw [exp_le_exp,← mul_div_assoc,neg_mul,neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le) hh.le)

omit hg in
private theorem extend_error (hd : 0 < d) (ha : |a| ≤ A) (hb : |b| ≤ B) (hT : 0 ≤ T)
    (hw : ∀ t ∈ seg d, |w t-a-b*t| ≤ T*t^(m+1)) (t : ℝ) (ht : 0 ≤ t) :
    |(seg d).indicator w t-a-b*t| ≤ (T+A/d^(m+1)+B/d^m)*t^(m+1) := by
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans hb
  by_cases h : t ≤ d
  · rw [indicator_of_mem (show t ∈ seg d from ⟨ht,h⟩)]
    apply (hw _ ⟨ht,h⟩).trans
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity :
      0 ≤ A/d^(m+1))).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  have hdt := le_of_not_ge h
  rw [indicator_of_notMem (show t ∉ seg d from fun ht ↦ h ht.2),
    show 0-a-b*t = -(a+b*t) by ring,abs_neg,add_mul,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ht]
  apply add_le_add
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    gcongr
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),pow_succ,mul_right_comm |b|,
    ← mul_assoc]
  gcongr

theorem line (hd : 0 < d) (hh : 0 < h) (hc : ContinuousOn w (seg d))
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hT : 0 ≤ T)
    (hw : ∀ t ∈ seg d, |w t-a-b*t| ≤ T*t^(m+1)) :
    |(∫ t in Ioo 0 d, w t * g (t/h)) -
      (h*moment g 0*a + h^2*moment g 1*b)| ≤
      (T+A/d^(m+1)+B/d^m)*absMoment g (m+1)*h^(m+2) := by
  let W := T + A/d^(m+1) + B/d^m
  let f := fun s ↦ (seg d).indicator w (h*s)
  have hf : Measurable f := (seg_indicator_meas hc).comp (measurable_const.mul measurable_id)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : Integrable (fun s ↦ f s*g s) ν := by
    apply hg.mass.bdd_mul (c := |R|) hf.aestronglyMeasurable
    filter_upwards with s
    unfold f
    by_cases hs : h*s ∈ seg d
    · rw [indicator_of_mem hs]; exact (hR _ hs).trans (le_abs_self R)
    rw [indicator_of_notMem hs,norm_zero]; exact abs_nonneg _
  have hj := hg.mass.const_mul a
  have hk : Integrable (fun s ↦ b*h*(s*g s)) ν := by simpa using (hg.int 1).const_mul (b*h)
  have he : (∫ t in Ioo 0 d, w t * g (t/h)) = h*∫ s, f s*g s ∂ν := by
    rw [← integral_Icc_eq_integral_Ioo]
    exact (div_eq_iff hh.ne').mp (endpoint_dilation hd hh w (fun s _ ↦ g s)) |>.trans
      (mul_comm _ h)
  have h₀ : moment g 0 = ∫ s, g s ∂ν := by simp [moment]
  have h₁ : moment g 1 = ∫ s, s*g s ∂ν := by simp [moment]
  rw [he,show h*moment g 0*a + h^2*moment g 1*b = h*(a*moment g 0+b*h*moment g 1) by ring,
    ← mul_sub,abs_mul,abs_of_pos hh,show W*absMoment g (m+1)*h^(m+2) =
      h*(W*h^(m+1)*absMoment g (m+1)) by ring]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [h₀,h₁,← integral_const_mul,← integral_const_mul,← integral_add hj hk,
    ← integral_sub hi (hj.fun_add hk),← Real.norm_eq_abs,absMoment,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hg.int (m+1)).abs.const_mul _)
  filter_upwards [ae_ray] with s hs
  rw [Real.norm_eq_abs,show f s*g s - (a*g s+b*h*(s*g s)) =
    (f s-a-b*(h*s))*g s by ring,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hs _)]
  have ht := extend_error hd ha hb hT hw (h*s) (mul_nonneg hh.le hs)
  rw [mul_pow] at ht
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (by unfold W; ring)

end LocalizedWeight
end SinkhornBoundary.Collar
