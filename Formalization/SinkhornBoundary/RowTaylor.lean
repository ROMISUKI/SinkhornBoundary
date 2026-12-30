module

public import Formalization.SinkhornBoundary.LayerMoments

/-! ## Taylor estimates under the two-ended kernel -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

variable {m f ρ : ℝ → ℝ} {s t x h L c B A : ℝ}

theorem seg_const (hL : 0 ≤ L) (u : ℝ) : ∫ _ : ℝ, u ∂dx L = L*u := by
  rw [dx, seg, setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
    max_eq_left hL]

theorem exp_tail_pow (hc : 0 < c) (hh : 0 < h) (n : ℕ) :
    exp (-c/h) ≤ (n.factorial:ℝ)/c^n * h^n := by
  have he := Real.pow_div_factorial_le_exp (c/h) (div_pos hc hh).le n
  rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  convert he using 1
  rw [div_pow]
  field_simp

theorem strip_integral (hL : 0 ≤ L) (hc : 0 < c) (hh : 0 < h) {u v : ℝ} (hv : 0 ≤ v)
    (hb : ∀ x ∈ seg L, |f x| ≤ u + v*stripWeight c L h x) :
    |∫ x, f x ∂dx L| ≤ L*u + v*(2*h/c) := by
  have hi : Integrable (fun _ : ℝ => u) (dx L) := integrable_const _
  have hj : Integrable (stripWeight c L h) (dx L) :=
    ContinuousOn.integrableOn_Icc (by unfold stripWeight; fun_prop)
  apply le_trans _ (add_le_add (le_of_eq (seg_const hL u))
    (mul_le_mul_of_nonneg_left (stripWeight_integral hc hh hL) hv))
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul _), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hi.add (hj.const_mul _))
    ((ae_restrict_mem measurableSet_Icc).mono hb)

theorem trial_mul (m ρ : ℝ → ℝ) (L h x : ℝ) :
    trial m ρ L h x * row (dx L) (gaussian h) (trial m ρ L h) x =
      root ρ x * row (dx L) (J m L h) (root ρ) x := by
  unfold row
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold trial J
  ring

def energyRow (L : ℝ) (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, K x y * (f y - f x)^2 ∂dx L

namespace WallBounds

variable (p : WallBounds m c B)
include p

theorem smooth_row (q : SmoothBounds L f A) (hh : 0 < h) (hx : x ∈ seg L) :
    |row (dx L) (J m L h) f x - f x| ≤
      A * ((2*B^2*envelopeMoment c 0) * exp (-(c*L)/h)) +
      A * (h*(B^2*stripWeight c L h x*envelopeMoment c 1)) +
      A * (h^2*(B^2*absMoment 2)) := by
  let K := J m L h
  have hk : CompactKernel (seg L) K := J_compact p.profile hh
  have hi : Integrable (K x) (dx L) := by
    change IntegrableOn (fun y => K x y) (seg L) volume
    simpa only [mul_one] using hk.row_mul_int (μ := volume) (continuousOn_const (c := (1:ℝ))) hx
  have hj : Integrable (fun y => K x y * (y-x)) (dx L) :=
    hk.row_mul_int (by fun_prop) hx
  have h₂ : Integrable (fun y => K x y * |y-x|^2) (dx L) :=
    hk.row_mul_int (by fun_prop) hx
  let u := ∫ y, K x y ∂dx L
  let v := ∫ y, K x y * (y-x) ∂dx L
  let d := slope L f x
  have ht : |row (dx L) K f x - f x * u - d * v| ≤ A * (h^2*(B^2*absMoment 2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (p.physical_abs hh hx 2) q.pos.le)
    have hu : Integrable (fun y => K x y * f y - f x * K x y) (dx L) :=
      (hk.row_mul_int q.cont hx).sub (hi.const_mul _)
    unfold row u v
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hk.row_mul_int q.cont hx) (hi.const_mul _),
      ← integral_sub hu (hj.const_mul _), ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (h₂.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hn := hk.nonneg x hx y hy
    rw [Real.norm_eq_abs, show K x y*f y - f x*K x y - d*(K x y*(y-x)) =
      K x y * (f y - f x - d*(y-x)) by ring, abs_mul, abs_of_nonneg hn, sq_abs]
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (q.taylor x hx y hy) hn
  have h₁ := mul_le_mul (q.size x hx) (p.row_error hh hx) (abs_nonneg _) q.pos.le
  have h₃ := mul_le_mul (q.slope_size x hx) (p.first_error hh hx) (abs_nonneg _) q.pos.le
  rw [← abs_mul] at h₁ h₃
  rw [show row (dx L) (J m L h) f x - f x =
    f x*(u-1) + d*v + (row (dx L) K f x - f x*u - d*v) by unfold K; ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₃)) ht)

theorem energy_row (q : SmoothBounds L f A) (hh : 0 < h) (hx : x ∈ seg L) :
    |energyRow L (J m L h) f x - h^2/2 * (slope L f x)^2| ≤
      2*A^2 * (h^3*(B^2*absMoment 3)) +
      A^2 * (h^2*(B^2*stripWeight c L h x*envelopeMoment c 2)) := by
  let K := J m L h
  let d := slope L f x
  let v := ∫ y, K x y * (y-x)^2 ∂dx L
  have hk : CompactKernel (seg L) K := J_compact p.profile hh
  have hi : Integrable (fun y => K x y * (f y-f x)^2) (dx L) :=
    hk.row_mul_int ((q.cont.sub continuousOn_const).pow _) hx
  have hj : Integrable (fun y => K x y * (y-x)^2) (dx L) :=
    hk.row_mul_int (by fun_prop) hx
  have h₃ : Integrable (fun y => K x y * |y-x|^3) (dx L) :=
    hk.row_mul_int (by fun_prop) hx
  have ht : |energyRow L K f x - d^2*v| ≤ 2*A^2 * (h^3*(B^2*absMoment 3)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (p.physical_abs hh hx 3) (by positivity : 0 ≤ 2*A^2))
    unfold energyRow v
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi (hj.const_mul _),
      ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (h₃.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hn := hk.nonneg x hx y hy
    rw [Real.norm_eq_abs, mul_left_comm (d^2), ← mul_sub, abs_mul, abs_of_nonneg hn,
      mul_left_comm (2*A^2)]
    exact mul_le_mul_of_nonneg_left (q.taylor_square hx hy) hn
  have hd : |d^2| ≤ A^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (q.slope_size _ hx) _
  have he := mul_le_mul hd (p.second_error hh hx) (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul] at he
  rw [show energyRow L (J m L h) f x - h^2/2 * (slope L f x)^2 =
    (energyRow L K f x - d^2*v) + d^2*(v-h^2/2) by unfold d K; ring]
  exact (abs_add_le _ _).trans (add_le_add ht he)

end WallBounds
end SinkhornBoundary
