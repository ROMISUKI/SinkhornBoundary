module

public import Formalization.NonAffineSinkhorn.Strip

/-! Exact separation of the perturbed row and a uniform bound in the
scaled depth. The discontinuous part uses a second change of variables. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module SinkhornBoundary
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Slice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : E} {U : Set E} {t : E → ℝ} {m : ℝ → ℝ} {s h K L : ℝ}

def deficit (m : ℝ → ℝ) (U : Set E) (t : E → ℝ) (s : ℝ) :=
  1 - m s * (∫ r, U.indicator (fun y => m (t y)) r * weight r) / Gaussian.mass E

omit [FiniteDimensional ℝ E] in
theorem jump_meas (hU : MeasurableSet U) (n : E) (s : ℝ) : Measurable (jump n s U) := by
  have hf : MeasurableSet (face n s) := measurableSet_le (by fun_prop) measurable_const
  exact (measurable_const.indicator hf).sub (measurable_const.indicator hU)

theorem strip_meas (hU : MeasurableSet U) (n : E) (s h : ℝ) :
    Measurable (uncurry (stripKernel n U s h)) := by
  have hp : Measurable (fun v : E × ℝ => point n v.1 (s+h*v.2)) := by unfold point; fun_prop
  exact (((jump_meas hU n s).comp hp).mul (by unfold weight; fun_prop)).mul (by fun_prop)

theorem strip_eq (hn : ‖n‖ = 1) (hU : MeasurableSet U) (s : ℝ) (hh : 0 < h) :
    (∫ x : E, ∫ q : ℝ, stripKernel n U s h x q) / √π =
      (∫ r, jump n s U r * weight r) / h := by
  have he (x : E) : (∫ q : ℝ, stripKernel n U s h x q) =
      (∫ z : ℝ, jump n s U (point n x z) * weight x * exp (-z^2)) / h := by
    let F := fun z : ℝ => jump n s U (point n x z) * weight x * exp (-z^2)
    change (∫ q : ℝ, F (s+h*q)) = _
    rw [Measure.integral_comp_mul_left (fun z => F (s+z)), integral_add_left_eq_self, abs_inv,
      abs_of_pos hh, smul_eq_mul, ← div_eq_inv_mul]
  simp_rw [he, integral_div]
  rw [← split hn (jump_meas hU n s) (fun r => jump_le s n r U), div_right_comm,
    mul_div_cancel_right₀ _ (by positivity : √π ≠ 0)]

omit [FiniteDimensional ℝ E] in
theorem regular_meas (hm : IsProfile m) (ht : Measurable t) (hp : ∀ r, 0 ≤ t r) (n : E) (s : ℝ) :
    Measurable (regular m n s t) := by
  have h₁ : Measurable (fun r => m (t r)) := by
    have he : (fun r => m (t r)) = raised m ∘ t :=
      funext fun r => (indicator_of_mem (show t r ∈ Ici 0 from hp _) _).symm
    rw [he]
    exact (raised_meas hm).comp ht
  exact (hm.cont.comp_continuous (f := fun r : E => max 0 (s-⟪n,r⟫))
    (by fun_prop) (fun _ => le_max_left _ _)).measurable.sub h₁

theorem split_deficit (hm : IsProfile m) (hs : 0 ≤ s) (hh : 0 < h)
    (hU : MeasurableSet U) (ht : Measurable t) (H : Control n U t s h K L) :
    deficit m U t s / h = m s / Gaussian.mass E *
      ((∫ r, regular m n s t r / h * weight r) +
        m 0 * ((∫ x, ∫ q, stripKernel n U s h x q) / √π)) := by
  obtain ⟨B,hb⟩ := hm.abs_bound
  have hB := (abs_nonneg _).trans (hb 0 le_rfl)
  let F (r : E) := raised m (s-⟪n,r⟫)
  let A := U.indicator (fun r => m (t r))
  have hi : Integrable (fun r => F r * weight r) := by
    apply weighted_int ((raised_meas hm).comp (by fun_prop)) (B := B)
    intro r
    simp only [comp_apply, raised]
    by_cases hr : s-⟪n,r⟫ ∈ Ici 0
    · rw [indicator_of_mem hr]; exact hb _ hr
    rw [indicator_of_notMem hr,abs_zero]; exact hB
  have hj : Integrable (fun r => A r * weight r) := by
    have he : (fun r => m (t r)) = raised m ∘ t :=
      funext fun r => (indicator_of_mem (show t r ∈ Ici 0 from H.pos _) _).symm
    have ha : Measurable A := by
      unfold A
      rw [he]
      exact ((raised_meas hm).comp ht).indicator hU
    apply weighted_int ha (B := B)
    intro r
    unfold A
    by_cases hr : r ∈ U
    · rw [indicator_of_mem hr]; exact hb _ (H.pos _)
    rw [indicator_of_notMem hr,abs_zero]; exact hB
  have hk := weighted_int (regular_meas hm ht H.pos n s) (B := B+B)
    (fun r => (abs_sub _ _).trans (add_le_add (hb _ (le_max_left _ _)) (hb _ (H.pos r))))
  have hl := weighted_int (jump_meas hU n s) (fun r => jump_le s n r U)
  have he : (∫ r, F r * weight r) - (∫ r, A r * weight r) =
      (∫ r, regular m n s t r * weight r) + m 0 * (∫ r, jump n s U r * weight r) := by
    rw [← integral_sub hi hj, ← integral_const_mul, ← integral_add hk (hl.const_mul _)]
    apply integral_congr_ae
    filter_upwards with r
    rw [← sub_mul, show F r - A r = _ from separate H.off m s n r]
    ring
  rw [strip_eq H.unit hU s hh]
  simp_rw [div_mul_eq_mul_div, integral_div]
  have he' : m s * (∫ r, F r * weight r) = Gaussian.mass E := plane H.unit hm hs
  have hM : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  change (1 - m s * (∫ r, A r * weight r) / Gaussian.mass E) / h = _
  field_simp
  linear_combination m s * he - he'

theorem deficit_bound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hm : IsProfile m) (hK : 0 ≤ K) (hL : 1 ≤ L) :
    ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ {n : E} {U t s h}, 0 ≤ s → 0 < h →
      MeasurableSet U → Measurable t → Control n U t s h K L →
      |deficit m U t s / h| ≤ B * exp (-c*s) := by
  obtain ⟨c,hc,C,hC,hr⟩ := regular_dom (E := E) hm hK hL
  obtain ⟨D,hD,hj⟩ := strip_dom (E := E) hK L
  obtain ⟨M,hM⟩ := hm.abs_bound
  have hM₀ := (abs_nonneg _).trans (hM 0 le_rfl)
  let g (x : E) := exp (-(1/2)*‖x‖^2)
  let I := ∫ x, g x
  have hi : Integrable g := Gaussian.gauss_int (half_pos zero_lt_one)
  have hI : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have hp : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  refine ⟨min c 1, by positivity, M/Gaussian.mass E * (C*I + M*(D*I*π/√π)), by positivity, ?_⟩
  intro n U t s h hs hh hU ht H
  have h₁ : |∫ r, regular m n s t r / h * weight r| ≤ C*exp (-c*s)*I := by
    rw [← Real.norm_eq_abs, show I = ∫ x, g x from rfl, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul _) (ae_of_all _ (hr hs hh H))
  have h₂ : |∫ x, ∫ q, stripKernel n U s h x q| ≤ D*exp (-s)*I*π := by
    rw [← Real.norm_eq_abs, show I = ∫ x, g x from rfl, ← integral_const_mul, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hi.const_mul _).mul_const _)
    filter_upwards with x
    rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ (hj hs hh H x))
  let e := exp (-(min c 1)*s)
  have hc' : exp (-c*s) ≤ e := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hs)
  have hd' : exp (-s) ≤ e := exp_le_exp.mpr (by nlinarith [min_le_right c 1])
  rw [split_deficit hm hs hh hU ht H, abs_mul, abs_div, abs_of_pos hp]
  apply (mul_le_mul (div_le_div_of_nonneg_right (hM _ hs) hp.le) (abs_add_le _ _)
    (abs_nonneg _) (by positivity)).trans
  rw [abs_mul (m 0), abs_div, abs_of_pos (by positivity : 0 < √π)]
  have hu := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hC.le) hI)
  have hv := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hD.le) hI) pi_pos.le)
  apply (mul_le_mul_of_nonneg_left (add_le_add hu (mul_le_mul (hM _ le_rfl)
    (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ √π)) (by positivity) hM₀))
      (by positivity : 0 ≤ M/Gaussian.mass E)).trans_eq
  unfold e
  ring

end NonAffineSinkhorn.Slice
