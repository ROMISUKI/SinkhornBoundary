module

public import Formalization.SinkhornBoundary.Moments

/-! ## Proposition 2.3 and the undershoot in Remark 2.4 -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

theorem missing_integral (x : ℝ) : missing x = ∫ y in Iio (0:ℝ), G (x-y) := by
  have h := integral_add_compl (s := ray) measurableSet_Ici (G_shift_int x)
  rw [ray, compl_Ici, G_shift_mass] at h
  exact sub_eq_of_eq_add' h.symm

theorem missing_bound (x : ℝ) : 2*x*missing x ≤ G x := by
  have hi : Integrable (fun y => -Gd x y) := (Gd_int x).neg
  have hd (y : ℝ) (_ : y ∈ Iic 0) : HasDerivAt (fun y => G (y-x)) (-Gd x y) y := by
    rw [← Gd_swap y x]; exact G_deriv _ _
  have ht : Tendsto (fun y => G (y-x)) atBot (𝓝 0) := by
    have he : Tendsto (fun y => x-y) atBot atTop := tendsto_atTop.2 fun a =>
      (eventually_le_atBot (x-a)).mono fun y hy => by linarith
    exact (G_tendsto.comp he).congr (fun y => G_swap y x)
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hd hi.integrableOn ht
  rw [integral_Iic_eq_integral_Iio, G_swap x 0, sub_zero, sub_zero] at h
  rw [missing_integral, ← integral_const_mul, ← h]
  refine setIntegral_mono_on ((G_shift_int x).integrableOn.const_mul _) hi.integrableOn
    measurableSet_Iio ?_
  intro y hy
  unfold Gd
  nlinarith [G_pos (x-y), show y < 0 from hy]

namespace IsProfile

variable {m : ℝ → ℝ}

theorem linear_equation (hm : IsProfile m) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y, G (x-y) * (m y - 1) ∂ν) + (m x - 1) / m x = missing x := by
  obtain ⟨B, hb⟩ := hm.abs_bound
  have he : ∫ y, G (x-y) * m y ∂ν = (m x)⁻¹ := eq_inv_of_mul_eq_one_right (hm.eq x hx)
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (G_int_mul hm.cont hb x) (G_shift_int x).integrableOn, he, missing]
  have h := hm.pos x hx
  field_simp
  ring

theorem undershoot (hm : IsProfile m) : ∃ x > 0, m x < 1 := by
  have h₀ : 1 < m 0 := (one_lt_exp_iff.mpr
    (show 0 < log (m 0) by rw [hm.log_zero]; norm_num)).trans_eq (exp_log (hm.pos 0 le_rfl))
  by_contra! h
  have hh (x : ℝ) (hx : 0 ≤ x) : 1 ≤ m x :=
    hx.eq_or_lt.elim (fun e => e ▸ h₀.le) (h x)
  obtain ⟨c, hc, hc'⟩ := exists_between h₀
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), c < m x :=
    ((hm.cont 0 le_rfl).mono Ioi_subset_Ici_self).eventually (lt_mem_nhds hc')
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hu' : 0 < u := hu
  have hd := mul_pos hu' (sub_pos.mpr hc)
  obtain ⟨x, hx⟩ := exists_gt (max u (1/(u*(c-1))))
  have hx₁ : u < x := (le_max_left _ _).trans_lt hx
  have hx₂ := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hx)
  have hxp := hu'.trans hx₁
  let F := fun y => G (x-y) * (m y-1)
  have hi : Integrable F ν := by
    obtain ⟨B, hb⟩ := hm.abs_bound
    simp only [F, mul_sub, mul_one]
    exact (G_int_mul hm.cont hb x).sub (G_shift_int x).integrableOn
  have hlo : u*(c-1)*G x ≤ ∫ y, F y ∂ν := by
    have hv : ν.real (Ioo 0 u) = u := by
      rw [Measure.real, ν, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (show Ioo 0 u ⊆ ray from fun _ h => h.1.le), Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hu'.le]
    have hi' : IntegrableOn (fun _ => G x * (c-1)) (Ioo 0 u) ν :=
      integrableOn_const (ne_of_lt ((Measure.restrict_le_self _).trans_lt
        ((measure_mono Ioo_subset_Icc_self).trans_lt (measure_Icc_lt_top (μ := volume)))))
    have hm₁ : ∫ _ in Ioo 0 u, G x * (c-1) ∂ν ≤ ∫ y in Ioo 0 u, F y ∂ν := by
      apply setIntegral_mono_on hi' hi.integrableOn measurableSet_Ioo
      intro y hy
      have hg : G x ≤ G (x-y) := by
        unfold G
        gcongr <;> linarith [hy.1, hy.2]
      exact mul_le_mul hg (sub_le_sub_right (le_of_lt (hs hy)) _) (sub_nonneg.mpr hc.le)
        (G_pos _).le
    rw [setIntegral_const, hv, smul_eq_mul] at hm₁
    have hnn : 0 ≤ᵐ[ν] F := ae_ray.mono fun y hy =>
      mul_nonneg (G_pos _).le (sub_nonneg.mpr (hh _ hy))
    linarith only [hm₁.trans (setIntegral_le_integral hi hnn)]
  have hm₂ : ∫ y, F y ∂ν ≤ missing x := by
    rw [← hm.linear_equation x hxp.le]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hh _ hxp.le))
      (hm.pos _ hxp.le).le)
  have h₃ := mul_le_mul_of_nonneg_left (hlo.trans hm₂) (show 0 ≤ 2*x by positivity)
  linarith only [h₃, missing_bound x, mul_lt_mul_of_pos_right hx₂ (G_pos x), G_pos x]

end IsProfile

/-- Proposition 2.3, with all absolute logarithmic moments, and
the one-sided derivative at zero. -/
theorem half_line_profile :
    ∃ m, IsProfile m ∧ (∀ n, IsProfile n → EqOn n m ray) ∧
    (∃ A > 0, ∀ x, 0 ≤ x → A ≤ m x) ∧ m 0 = √(exp 1) ∧
    (∃ c > 0, ∃ D > 0, ∀ x, 0 ≤ x →
      |m x-1| + |derivWithin m ray x| ≤ D * exp (-c*x)) ∧
    (∀ n : ℕ, IntegrableOn (fun x => x^n * log (m x)) ray) ∧
    (1/(4*√π) < ∫ x, log (m x) ∂ν) ∧ (1/32 < ∫ x, x*log (m x) ∂ν) := by
  obtain ⟨m, hm, hA, hu⟩ := profile_exists_unique
  obtain ⟨c, hc, D, hD, hd⟩ := hm.derivative_decay
  exact ⟨m, hm, hu, hA, hm.endpoint, ⟨c, hc, D, hD, fun x hx =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hd x hx)⟩,
    hm.log_moment_integrable, hm.strict_moments⟩

end SinkhornBoundary
