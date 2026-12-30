module

public import Formalization.SinkhornBoundary.SkewEnergy

/-! ## The coefficient `1/48` for the oriented transport cost -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped Topology

namespace SinkhornBoundary

def skewPolynomial (r : ℝ) := r^4/12 - (H r)^2/2
def skewEnvelope (r : ℝ) := |r|^4 + (poly3 r)^2
def skewIntegral (L : ℝ) (ρ p : ℝ → ℝ) := ∫ z, ρ z * slope L p z^2 ∂dx L

theorem skew_weight : Weight skewEnvelope :=
  (Weight.linear.pow 4).add (poly_weight.pow 2)

theorem skew_poly_bound (r : ℝ) : |skewPolynomial r| ≤ skewEnvelope r := by
  unfold skewPolynomial skewEnvelope
  apply (abs_sub _ _).trans
  simp only [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<12)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) (hermite_bound r) 2
  linarith [show 0 ≤ |r|^4 by positivity, sq_nonneg |H r|]

theorem skew_moment : ∫ r, skewPolynomial r * G r = 1/48 := by
  have hi : Integrable (fun r => (H r)^2 * G r) := by
    apply (poly_weight.pow 2).gaussian.int.mono' (by unfold H G; fun_prop)
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (G_pos _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hermite_bound _) 2)
      (G_pos _).le
  have he (r : ℝ) : skewPolynomial r * G r = r^4*G r/12 - H r^2*G r/2 := by
    unfold skewPolynomial; ring
  simp_rw [he]
  rw [integral_sub ((G_pow_int 4).div_const 12) (hi.div_const 2),
    integral_div,integral_div,skew_gaussian_coefficient]

variable {L A B D h : ℝ} {ρ a p x y : ℝ → ℝ}

theorem Localized.leading_integral (u : Localized L A h ρ a) (q : SmoothBounds L p D) :
    |(∫ z, leading L h p z ∂selfPlan L h a) - h^2/48*skewIntegral L ρ p| ≤
      replaceConst A skewEnvelope * D^2 * h^3 := by
  have hf : ContinuousOn (fun x => slope L p x ^ 2) (seg L) := q.slope_cont.pow 2
  have ht := u.replace (show Continuous skewPolynomial by unfold skewPolynomial H; fun_prop)
    skew_weight skew_poly_bound (hf.aestronglyMeasurable measurableSet_Icc) (sq_nonneg D)
    (fun x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (q.slope_size x hx) _)
  rw [skew_moment] at ht
  have he (z : ℝ × ℝ) : leading L h p z =
      h^2 * (slope L p z.1 ^ 2 * skewPolynomial (disp h z)) := by
    unfold leading evenTerm oddTerm skewPolynomial; ring
  simp_rw [he,integral_const_mul]
  rw [show h^2/48 * skewIntegral L ρ p = h^2*(skewIntegral L ρ p*(1/48)) by ring,
    ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg h)).trans_eq (by ring)

theorem skew_estimate (e : Aligned L p x y) (hp : Density volume (seg L) ρ)
    (hr : ContDiffOn ℝ 2 ρ (seg L)) (hd : ContDiffOn ℝ 2 p (seg L)) :
    ∃ E ≥ 0, ∀ h : ℝ, 0 < h → h ≤ min L 1 →
      |skewGap L h ρ p - h^2/48 * skewIntegral L ρ p| ≤ E*h^3 := by
  obtain ⟨A,ha,hu⟩ := localized e.length hp hr
  obtain ⟨B,v⟩ := current_bounds e.length hr hd
  obtain ⟨D,q⟩ := smooth_bounds e.length hd
  have ha' := zero_le_one.trans ha
  refine ⟨skewError A B D + replaceConst A skewEnvelope*D^2,
    add_nonneg (skewError_nn ha' v.pos.le q.pos.le)
      (mul_nonneg (replaceConst_nn ha' skew_weight) (sq_nonneg _)), fun h hh hs => ?_⟩
  obtain ⟨⟨a,hi⟩,ht⟩ := hu h hh hs
  have u := ht a hi
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (u.gap_leading v e q) (u.leading_integral q))

theorem skew_expansion (e : Aligned L p x y) (hp : Density volume (seg L) ρ)
    (hr : ContDiffOn ℝ 2 ρ (seg L)) (hd : ContDiffOn ℝ 2 p (seg L)) :
    (fun h => skewGap L h ρ p - h^2/48 * skewIntegral L ρ p) =O[𝓝[>] 0] (fun h => h^3) := by
  obtain ⟨E,_,he⟩ := skew_estimate e hp hr hd
  refine isBigO_iff.mpr ⟨E, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min e.length zero_lt_one)] with h hh
  simp only [Real.norm_eq_abs,abs_of_pos (pow_pos hh.1 3)]
  exact he _ hh.1 hh.2

end SinkhornBoundary
