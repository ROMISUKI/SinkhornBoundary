module

public import Formalization.SinkhornBoundary.IntervalData
public import Formalization.SinkhornBoundary.LayerRows

/-! ## Moments of the approximate self-plan, in physical coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def absMoment (n : ℕ) := ∫ r, |r|^n * G r

theorem absMoment_nn (n : ℕ) : 0 ≤ absMoment n :=
  integral_nonneg fun r => mul_nonneg (pow_nonneg (abs_nonneg r) n) (G_pos _).le

theorem full_first : ∫ r, r * G r = 0 := by
  have h := integral_neg_eq_self (fun r => r * G r) volume
  simp only [G_even, neg_mul, integral_neg] at h
  exact eq_zero_of_neg_eq h

theorem full_second : ∫ r, r^2 * G r = 1/2 := by
  have h := integral_comp_abs (f := fun r => r^2 * G r)
  have he (r : ℝ) : G |r| = G r := by simp [G]
  simp only [he, sq_abs, ← integral_Ici_eq_integral_Ioi] at h
  have h₂ : ∫ r in Ici (0:ℝ), r^2 * G r = 1/4 := G_second
  linarith

theorem G_pow_int (n : ℕ) : Integrable (fun r => r^n * G r) := by
  refine (G_abs_int n).mono' (by unfold G; fun_prop) (.of_forall fun r => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (G_pos _), le_refl]

variable {m : ℝ → ℝ} {s t x h L c B : ℝ}

namespace WallBounds

variable (p : WallBounds m c B)
include p

theorem bridge_size (hs : 0 ≤ s) (ht : 0 ≤ t) (r : ℝ) : |bridge m s t r| ≤ B^2 := by
  rw [bridge, abs_mul, sq]
  exact mul_le_mul (p.bound _ hs r).1 (p.bound _ ht (-r)).1
    (abs_nonneg _) (zero_le_one.trans p.size)

theorem signed_moment (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    |(∫ r, r^n * G r * bridge m s t r) - (∫ r, r^n * G r)| ≤
      B^2 * (exp (-c*s)+exp (-c*t)) * envelopeMoment c n := by
  have hi := (G_pow_int n).mul_bdd (c := B^2) (p.profile.bridge_meas s t).aestronglyMeasurable
    (.of_forall fun r => p.bridge_size hs ht r)
  rw [← integral_sub hi (G_pow_int n), ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  simp_rw [← mul_sub_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (G_pos _)]
  exact p.moment_error hs ht n

theorem physical_moment (hh : 0 < h) (hx : x ∈ seg L) (n : ℕ) :
    |(∫ y, J m L h x y * (y-x)^n ∂dx L) - (-h)^n * (∫ r, r^n * G r)| ≤
      h^n * (B^2 * (stripWeight c L h x) * envelopeMoment c n) := by
  have hs := div_nonneg hx.1 hh.le
  have ht := div_nonneg (sub_nonneg.mpr hx.2) hh.le
  have he : (∫ y, J m L h x y * (y-x)^n ∂dx L) =
      (-h)^n * ∫ r, r^n * G r * bridge m (x/h) ((L-x)/h) r := by
    rw [dx, seg, J_scale m hh L x (fun y => (y-x)^n), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    rw [show x-h*r-x = -h*r by ring, mul_pow]
    ring
  rw [he, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (p.signed_moment hs ht n) (pow_nonneg hh.le _)

theorem physical_abs (hh : 0 < h) (hx : x ∈ seg L) (n : ℕ) :
    ∫ y, J m L h x y * |y-x|^n ∂dx L ≤ h^n * (B^2 * absMoment n) := by
  have hs := div_nonneg hx.1 hh.le
  have ht := div_nonneg (sub_nonneg.mpr hx.2) hh.le
  rw [dx, seg, J_scale m hh L x (fun y => |y-x|^n)]
  have hi := ((G_abs_int n).const_mul (B^2)).const_mul (h^n)
  unfold absMoment
  rw [← integral_const_mul (B^2), ← integral_const_mul (h^n)]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with r
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_pos (G_pos _),
    show x-h*r-x = -(h*r) by ring, abs_neg, abs_of_pos hh, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (p.bridge_size hs ht r)
    (show 0 ≤ G r * h^n * |r|^n by have := G_pos r; positivity)]

theorem first_error (hh : 0 < h) (hx : x ∈ seg L) :
    |∫ y, J m L h x y * (y-x) ∂dx L| ≤ h*(B^2*stripWeight c L h x*envelopeMoment c 1) := by
  simpa only [pow_one, full_first, mul_zero, sub_zero] using p.physical_moment hh hx 1

theorem second_error (hh : 0 < h) (hx : x ∈ seg L) :
    |(∫ y, J m L h x y * (y-x)^2 ∂dx L) - h^2/2| ≤
      h^2*(B^2*stripWeight c L h x*envelopeMoment c 2) := by
  simpa only [neg_sq, full_second, mul_one_div] using p.physical_moment hh hx 2

end WallBounds

theorem seg_reflect (hL : 0 ≤ L) (f : ℝ → ℝ) :
    ∫ x, f (L-x) ∂dx L = ∫ x, f x ∂dx L := by
  unfold dx seg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le hL, integral_Icc_eq_integral_Ioc]

theorem seg_scale (hL : 0 ≤ L) (hh : 0 < h) (f : ℝ → ℝ) :
    ∫ x, f (x/h) ∂dx L = h * ∫ x, f x ∂dx (L/h) := by
  unfold dx seg
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_div f hh.ne', zero_div, smul_eq_mul,
    intervalIntegral.integral_of_le (div_nonneg hL hh.le), integral_Icc_eq_integral_Ioc]

theorem stripWeight_le (hc : 0 < c) (hh : 0 < h) (hx : x ∈ seg L) :
    stripWeight c L h x ≤ 2 := by
  have hl := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
    (div_nonneg hx.1 hh.le))
  have hr := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
    (div_nonneg (sub_nonneg.mpr hx.2) hh.le))
  unfold stripWeight
  linarith

theorem stripWeight_integral (hc : 0 < c) (hh : 0 < h) (hL : 0 ≤ L) :
    ∫ x, stripWeight c L h x ∂dx L ≤ 2*h/c := by
  let f := fun x => exp (-c*x)
  have hi : IntegrableOn f (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) _
  have h₁ : ∫ x, f x ∂dx (L/h) ≤ 1/c := by
    have ht := setIntegral_mono_set hi
      (.of_forall fun x => (Real.exp_pos _).le)
      (show seg (L/h) ≤ᵐ[volume] Ici 0 from .of_forall fun _ hx => hx.1)
    apply ht.trans
    unfold f
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
    simp
  have ii : Integrable (fun x => f (x/h)) (dx L) :=
    ContinuousOn.integrableOn_Icc (by unfold f; fun_prop)
  have ij : Integrable (fun x => f ((L-x)/h)) (dx L) :=
    ContinuousOn.integrableOn_Icc (by unfold f; fun_prop)
  unfold stripWeight
  rw [integral_add ii ij, seg_reflect hL (fun x => f (x/h)), seg_scale hL hh f]
  rw [show 2*h/c = 2*(h*(1/c)) by ring]
  linarith only [mul_le_mul_of_nonneg_left h₁ hh.le]

end SinkhornBoundary
