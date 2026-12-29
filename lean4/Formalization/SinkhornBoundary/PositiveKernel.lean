module

public import Formalization.SinkhornBoundary.Endpoint

/-! ## Positive semidefiniteness of restricted Gaussian convolution

The factorization uses full-line integration in the intermediate variable.
The outer measure can be arbitrary, in particular restricted Lebesgue
measure on an interval, or on the half-line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def PositiveKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ) : Prop :=
  ∀ f, Integrable f μ → 0 ≤ ∫ x, f x * row μ K f x ∂μ

theorem gaussian_product {h : ℝ} (hh : 0 < h) (x y z : ℝ) :
    gaussian (h / √2) x z * gaussian (h / √2) y z =
      gaussian h x y * gaussian (h/2) ((x+y)/2) z := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : -(((x-z)/(h/√2))^2) + -(((y-z)/(h/√2))^2) =
      -(((x-y)/h)^2) + -((((x+y)/2-z)/(h/2))^2) := by
    simp only [div_pow, hs]
    field_simp
    ring
  unfold gaussian G
  simp_rw [div_mul_div_comm]
  rw [← Real.exp_add, ← Real.exp_add, he, ← sq (√2), hs]
  ring

theorem gaussian_factor {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    ∫ z, gaussian (h / √2) x z * gaussian (h / √2) y z = gaussian h x y := by
  simp_rw [gaussian_product hh x y, integral_const_mul, mass_gaussian (half_pos hh), mul_one]

theorem gaussian_max {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    ‖gaussian h x y‖ ≤ gaussian h 0 0 := by
  rw [Real.norm_eq_abs, abs_of_pos (gaussian_pos hh _ _)]
  exact gaussian_mono hh (by simp [abs_nonneg])

set_option maxHeartbeats 600000 in
theorem gaussian_positiveKernel {μ : Measure ℝ} [SFinite μ] {h : ℝ} (hh : 0 < h) :
    PositiveKernel μ (gaussian h) := by
  intro f hf
  let r := h / √2
  let K := gaussian r
  have hr : 0 < r := by unfold r; positivity
  let F := fun z : ℝ × ℝ => f z.1 * K z.1 z.2
  have hF : Integrable F (μ.prod volume) := by
    refine kernel_integrable (gaussian_cont r) (int_gaussian hr) (M := 1) (fun x => ?_) hf
    simp_rw [Real.norm_eq_abs, abs_of_pos (gaussian_pos hr _ _), mass_gaussian hr]
    exact le_rfl
  let B := fun t => ∫ y, f y * K y t ∂μ
  have hB : Integrable B := hF.integral_prod_right
  have hBmax (t : ℝ) : ‖B t‖ ≤ (∫ y, ‖f y‖ ∂μ) * K 0 0 := by
    rw [← integral_mul_const]
    have hc : Continuous (fun y => K y t) := (gaussian_cont r).comp
      (continuous_id.prodMk continuous_const)
    have hi := hf.mul_bdd hc.aestronglyMeasurable (.of_forall fun y => gaussian_max hr y t)
    apply le_trans (norm_integral_le_integral_norm (μ := μ) (fun y => f y * K y t))
    apply integral_mono hi.norm (hf.norm.mul_const _)
    intro y
    dsimp
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (gaussian_max hr _ _) (abs_nonneg _)
  have hrow (x : ℝ) : row μ (gaussian h) f x = ∫ t, K x t * B t := by
    have hc : Continuous (fun z : ℝ × ℝ => K x z.2) :=
      (gaussian_cont r).comp ((continuous_const (y := x)).prodMk continuous_snd)
    have hi : Integrable (fun z : ℝ × ℝ => K x z.2 * (f z.1 * K z.1 z.2)) (μ.prod volume) :=
      hF.bdd_mul hc.aestronglyMeasurable (.of_forall fun z => gaussian_max hr x z.2)
    calc
      row μ (gaussian h) f x = ∫ y, ∫ t, K x t * (f y * K y t) ∂volume ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp_rw [mul_left_comm (K x _) (f y), integral_const_mul]
        rw [show (∫ t, K x t * K y t) = gaussian h x y from gaussian_factor hh _ _, mul_comm]
      _ = ∫ t, ∫ y, K x t * (f y * K y t) ∂μ := integral_integral_swap hi
      _ = _ := by simp_rw [integral_const_mul]; rfl
  have hi : Integrable (fun z : ℝ × ℝ => f z.1 * K z.1 z.2 * B z.2) (μ.prod volume) :=
    hF.mul_bdd hB.aestronglyMeasurable.comp_snd (.of_forall fun z => hBmax z.2)
  calc
    0 ≤ ∫ t, B t * B t := integral_nonneg fun t => mul_self_nonneg _
    _ = ∫ t, ∫ x, f x * K x t * B t ∂μ := by simp_rw [integral_mul_const]; rfl
    _ = ∫ x, ∫ t, f x * K x t * B t ∂volume ∂μ := (integral_integral_swap hi).symm
    _ = _ := by simp_rw [mul_assoc, integral_const_mul, ← hrow]

end SinkhornBoundary
