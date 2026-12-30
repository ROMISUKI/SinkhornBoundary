module

public import Formalization.SinkhornBoundary.Virial

/-! ## Endpoint value

Before using antisymmetry, subtract the unscaled Gaussian flux. This makes
the double integral absolutely convergent on the entire quadrant. The
subtracted term contributes exactly the Gaussian half-mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

abbrev quadrant := ν.prod ν

theorem ae_ray : ∀ᵐ x ∂ν, 0 ≤ x := ae_restrict_mem measurableSet_Ici

theorem ae_quadrant : ∀ᵐ z ∂quadrant, 0 ≤ z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae ae_ray).and
    (Measure.quasiMeasurePreserving_snd.ae ae_ray)

theorem half_mass : ∫ x, G x ∂ν = 1/2 := by
  unfold ν ray G
  rw [integral_Ici_eq_integral_Ioi, integral_div]
  have he : ∫ x in Ioi (0:ℝ), exp (-(x^2)) = √π/2 := by
    simpa using integral_gaussian_Ioi 1
  rw [he]
  field_simp

theorem G_swap (x y : ℝ) : G (y-x) = G (x-y) := by unfold G; rw [sub_sq_comm]

/-- A jointly measurable kernel with uniformly bounded absolute row
integrals can be multiplied by an integrable first-coordinate field. -/
theorem kernel_integrable {μ μ' : Measure ℝ} [SFinite μ] [SFinite μ']
    {K : ℝ → ℝ → ℝ} (hc : Continuous (fun z : ℝ × ℝ => K z.1 z.2))
    (hi : ∀ x, Integrable (K x) μ') {M : ℝ} (hM : ∀ x, ∫ y, ‖K x y‖ ∂μ' ≤ M)
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : ℝ × ℝ => f z.1 * K z.1 z.2) (μ.prod μ') := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1 * K z.1 z.2) (μ.prod μ') :=
    hf.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
  refine (integrable_prod_iff hmeas).mpr ⟨.of_forall fun x => (hi x).const_mul (f x),
    (hf.norm.mul_const M).mono' hmeas.norm.integral_prod_right' ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp_rw [norm_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

theorem G_kernel_integrable {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun z : ℝ × ℝ => f z.1 * G (z.1-z.2)) quadrant := by
  refine kernel_integrable (K := fun x y => G (x-y))
    (G_cont.comp (continuous_fst.sub continuous_snd)) (fun x => (G_shift_int x).integrableOn)
      (M := 1) (fun x => ?_) hf
  simp_rw [Real.norm_eq_abs, abs_of_pos (G_pos _)]
  exact (setIntegral_le_integral (G_shift_int x)
    (.of_forall fun y => (G_pos _).le)).trans_eq (G_shift_mass _)

theorem Gd_kernel_integrable {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun z : ℝ × ℝ => f z.1 * Gd z.1 z.2) quadrant := by
  refine kernel_integrable Gd_cont (fun x => (Gd_int x).integrableOn)
    (M := 4) (fun x => ?_) hf
  have hi := (int_gaussian (by norm_num : (0:ℝ) < 2) x).const_mul 4
  have hm : ∫ y, 4 * gaussian 2 x y = 4 := by
    rw [integral_const_mul, mass_gaussian (by norm_num), mul_one]
  refine le_trans (integral_mono (Gd_int x).integrableOn.norm hi.integrableOn
    fun y => by simpa only [Real.norm_eq_abs] using Gd_bound x y) ?_
  exact (setIntegral_le_integral hi (.of_forall fun y =>
    mul_nonneg (by norm_num) (gaussian_pos (by norm_num) _ _).le)).trans_eq hm

theorem integral_ray_deriv {f f' : ℝ → ℝ} (hf : ContinuousOn f ray)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hi : Integrable f' ν)
    (ht : Tendsto f atTop (𝓝 0)) : ∫ x, f' x ∂ν = -f 0 := by
  unfold ν ray
  rw [integral_Ici_eq_integral_Ioi]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hf 0 le_rfl) hd
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hi) ht, zero_sub]

def fluxDefect (m : ℝ → ℝ) (z : ℝ × ℝ) := (m z.1 * m z.2 - 1) * Gd z.1 z.2

namespace IsProfile

variable {m : ℝ → ℝ}

theorem mul_second (hm : IsProfile m) {F : ℝ × ℝ → ℝ} (hi : Integrable F quadrant) :
    Integrable (fun z => F z*m z.2) quadrant := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  refine hi.mul_bdd (c := B)
    (hm.cont.aestronglyMeasurable measurableSet_Ici).comp_snd ?_
  filter_upwards [ae_quadrant] with z hz
  simpa only [Real.norm_eq_abs] using hb z.2 hz.2

theorem mul_m (hm : IsProfile m) {f : ℝ → ℝ} (hi : Integrable f ν) :
    Integrable (fun x => f x*m x) ν := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  refine hi.mul_bdd (c := B) (hm.cont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_ray] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx

theorem diff_int (hm : IsProfile m) : Integrable (fun x => m x - 1) ν := by
  obtain ⟨_, hc, _, _, h⟩ := hm.decay
  exact integrable_of_exp_bound hc
    ((hm.cont.sub continuousOn_const).aestronglyMeasurable measurableSet_Ici) h

theorem fluxDefect_int (hm : IsProfile m) : Integrable (fluxDefect m) quadrant := by
  have hi := Gd_kernel_integrable hm.diff_int
  apply ((hm.mul_second hi).sub hi.swap).congr
  filter_upwards with z
  simp only [Pi.sub_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, fluxDefect]
  rw [Gd_swap z.2 z.1]
  ring

theorem fluxDefect_zero (m : ℝ → ℝ) : ∫ z, fluxDefect m z ∂quadrant = 0 := by
  have he : (fun z : ℝ × ℝ => fluxDefect m z.swap) = fun z => -fluxDefect m z := by
    funext z
    simp only [fluxDefect, Prod.fst_swap, Prod.snd_swap, Gd_swap z.2 z.1]
    ring
  have h := integral_prod_swap (μ := ν) (ν := ν) (fluxDefect m)
  rw [he, integral_neg] at h
  exact eq_zero_of_neg_eq h

theorem fluxDefect_row (hm : IsProfile m) (x : ℝ) :
    ∫ y, fluxDefect m (x,y) ∂ν = flux m x - G x := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  have hi := (Gd_int_mul hm.cont hb x).const_mul (m x)
  have he : (fun y => fluxDefect m (x,y)) = fun y =>
      m x * (Gd x y * m y) - Gd x y := by funext; unfold fluxDefect; dsimp; ring
  rw [he, integral_sub hi (Gd_int x).integrableOn, integral_const_mul, Gd_mass]
  rfl

theorem flux_int (hm : IsProfile m) : Integrable (flux m) ν := by
  have h := hm.fluxDefect_int.integral_prod_left
  simp_rw [hm.fluxDefect_row] at h
  simpa only [Pi.add_def, sub_add_cancel] using h.add (G_int.integrableOn (s := ray))

theorem integral_flux (hm : IsProfile m) : ∫ x, flux m x ∂ν = 1/2 := by
  have h := fluxDefect_zero m
  rw [integral_prod _ hm.fluxDefect_int] at h
  simp_rw [hm.fluxDefect_row] at h
  rw [integral_sub hm.flux_int G_int.integrableOn, half_mass] at h
  exact sub_eq_zero.mp h

theorem log_cont (hm : IsProfile m) : ContinuousOn (fun x => log (m x)) ray :=
  hm.cont.log fun x hx => (hm.pos x hx).ne'

theorem log_tendsto (hm : IsProfile m) : Tendsto (fun x => log (m x)) atTop (𝓝 0) := by
  obtain ⟨c, hc, _, _, h⟩ := hm.log_decay
  exact tendsto_of_exp_bound hc h

theorem log_deriv (hm : IsProfile m) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => log (m y)) (-flux m x) x :=
  (hm.virial x hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem log_zero (hm : IsProfile m) : log (m 0) = 1/2 := by
  have h := integral_ray_deriv hm.log_cont hm.log_deriv hm.flux_int.neg hm.log_tendsto
  rw [integral_neg, hm.integral_flux] at h
  linarith

theorem endpoint (hm : IsProfile m) : m 0 = √(exp 1) := by
  rw [← Real.exp_log (hm.pos 0 le_rfl), hm.log_zero, Real.sqrt_eq_rpow,
    ← Real.exp_mul]
  ring_nf

end IsProfile
end SinkhornBoundary
