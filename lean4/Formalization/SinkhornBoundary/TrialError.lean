module

public import Formalization.SinkhornBoundary.RowTaylor

/-! ## Scaling and trial residual estimates for positive interval densities -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def trialResidual (L h : ℝ) (ρ : ℝ → ℝ) :=
  residual (dx L) (gaussian h) ρ (trial profile ρ L h)

def gain (L h : ℝ) (ρ a : ℝ → ℝ) :=
  trialGain (dx L) (gaussian h) ρ a (trial profile ρ L h)

variable {ρ a : ℝ → ℝ} {L h A x : ℝ}

theorem layer_box :
    ∃ d > 0, ∃ M > 0, ∀ L h : ℝ, 0 < h → ∀ x ∈ seg L,
      d ≤ layer profile L h x ∧ layer profile L h x ≤ M := by
  obtain ⟨d, hd, M, hm, hb⟩ := isProfile_profile.bounds
  have hM := hd.trans_le hm
  refine ⟨d*d, by positivity, M*M, by positivity, fun L h hh x hx => ?_⟩
  have hl := hb _ (div_nonneg hx.1 hh.le)
  have hr := hb _ (div_nonneg (sub_nonneg.mpr hx.2) hh.le)
  exact ⟨mul_le_mul hl.1 hr.1 hd.le (hd.le.trans hl.1),
    mul_le_mul hl.2 hr.2 (hd.le.trans hr.1) hM.le⟩

theorem trial_residual_eq (hp : Density volume (seg L) ρ) (hh : 0 < h) (hx : x ∈ seg L) :
    layer profile L h x * trialResidual L h ρ x =
      row (dx L) (J profile L h) (root ρ) x - root ρ x := by
  apply mul_left_cancel₀ (root_pos hp hx).ne'
  rw [← mul_assoc, ← trial, trialResidual, residual, mul_sub, trial_mul,
    mul_div_cancel₀ _ (trial_pos isProfile_profile hp hh hx).ne', mul_sub, ← sq,
    root_sq hp hx]

theorem residual_estimate (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (q : SmoothBounds L (root ρ) A) :
    ∃ c > 0, ∃ u ≥ 0, ∃ v ≥ 0, ∀ h : ℝ, 0 < h → ∀ x ∈ seg L,
      |trialResidual L h ρ x| ≤ u*h^2 + v*h*stripWeight c L h x := by
  obtain ⟨c, B, p⟩ := isProfile_profile.bounds_data
  obtain ⟨d, hd, _, _, hl⟩ := layer_box
  have hc := p.pos
  have hA := q.pos
  have h₀ := envelopeMoment_nn c 0
  have h₁ := envelopeMoment_nn c 1
  have h₂ := absMoment_nn 2
  let T := (Nat.factorial 2:ℝ)/(c*L)^2
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨c, hc, (A*(2*B^2*envelopeMoment c 0)*T + A*(B^2*absMoment 2))/d,
    by positivity, (A*B^2*envelopeMoment c 1)/d, by positivity, fun h hh x hx => ?_⟩
  apply le_of_mul_le_mul_left _ hd
  apply le_trans (mul_le_mul_of_nonneg_right (hl L h hh x hx).1 (abs_nonneg _))
  rw [← abs_of_pos (layer_pos isProfile_profile hh hx), ← abs_mul, trial_residual_eq hp hh hx]
  apply (p.smooth_row q hh hx).trans
  have he : exp (-(c*L)/h) ≤ T*h^2 := exp_tail_pow (mul_pos hc hL) hh 2
  have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A*(2*B^2*envelopeMoment c 0))
  rw [mul_add d, ← mul_assoc d, mul_div_cancel₀ _ hd.ne', ← mul_assoc d,
    ← mul_assoc d, mul_div_cancel₀ _ hd.ne']
  linarith only [hmul]

theorem residual_squared (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ 1 → (∫ x, trialResidual L h ρ x ^ 2 ∂dx L) ≤ D*h^3 := by
  obtain ⟨_, q⟩ := smooth_bounds hL (root_smooth hp hf)
  obtain ⟨c, hc, u, _, v, _, hb⟩ := residual_estimate hL hp q
  refine ⟨L*(2*u^2) + 4*v^2*(2/c), by positivity, fun h hh hs => ?_⟩
  have hsq (x : ℝ) (hx : x ∈ seg L) :
      |trialResidual L h ρ x ^ 2| ≤ 2*u^2*h^4 + 4*v^2*h^2*stripWeight c L h x := by
    let W := stripWeight c L h x
    have hw : W^2 ≤ 2*W := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (stripWeight_le hc hh hx) (stripWeight_pos _ _ _ _).le
    rw [abs_pow]
    apply (pow_le_pow_left₀ (abs_nonneg _) (hb h hh x hx) 2).trans
    have he := sq_nonneg (u*h^2 - v*h*W)
    have he' := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*v^2*h^2)
    unfold W at he he'
    linarith only [he, he']
  apply (le_abs_self _).trans
  apply (strip_integral hL.le hc hh (by positivity : 0 ≤ 4*v^2*h^2) hsq).trans
  calc
    _ = L*(2*u^2)*h^3*h + 4*v^2*(2/c)*h^3 := by ring
    _ ≤ L*(2*u^2)*h^3 + 4*v^2*(2/c)*h^3 :=
      add_le_add_left (mul_le_of_le_one_right (by positivity) hs) _
    _ = _ := by ring

theorem scaling_box (hL : 0 < L) (hp : Density volume (seg L) ρ) :
    ∃ d > 0, ∃ M > 0, ∃ q > 0, ∀ h : ℝ, 0 < h → h ≤ L →
      ∀ a, GaussianScaling (seg L) h ρ a →
        (∀ x ∈ seg L, d ≤ a x ∧ a x ≤ M) ∧
        (∀ x ∈ seg L, d ≤ trial profile ρ L h x ∧ trial profile ρ L h x ≤ M) ∧
        (∀ x ∈ seg L, q*a x*trial profile ρ L h x ≤ ρ x) := by
  obtain ⟨d, hd, M, hm, hs⟩ := interval_scaling hL hp.cont hp.pos
  obtain ⟨d', hd', M', hM', hl⟩ := layer_box
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) (root_cont hp)
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) (root_cont hp)
  let r := min d (root ρ x*d')
  let R := max M (root ρ y*M')
  have hx₀ := root_pos hp hx
  have hr : 0 < r := lt_min hd (mul_pos hx₀ hd')
  have hR : 0 < R := (hd.trans_le hm).trans_le (le_max_left _ _)
  have hq := div_pos (hp.pos x hx) (sq_pos_of_pos hR)
  refine ⟨r, hr, R, hR, ρ x/R^2, hq, fun h hh h₁ a ha => ?_⟩
  obtain ⟨b, _, hb, hu⟩ := hs h hh h₁
  have hab (z : ℝ) (hz : z ∈ seg L) : r ≤ a z ∧ a z ≤ R := by
    rw [hu a ha hz]
    exact ⟨(min_le_left _ _).trans (hb z hz).1, (hb z hz).2.trans (le_max_left _ _)⟩
  have ht (z : ℝ) (hz : z ∈ seg L) : r ≤ trial profile ρ L h z ∧ trial profile ρ L h z ≤ R := by
    have hl' := hl L h hh z hz
    exact ⟨(min_le_right _ _).trans (mul_le_mul (hmin hz) hl'.1 hd'.le (root_pos hp hz).le),
      (mul_le_mul (hmax hz) hl'.2 (hd'.le.trans hl'.1) (root_pos hp hy).le).trans
        (le_max_right _ _)⟩
  refine ⟨hab, ht, fun z hz => ?_⟩
  have hρ : ρ x ≤ ρ z := by
    rw [← root_sq hp hx, ← root_sq hp hz]
    exact pow_le_pow_left₀ hx₀.le (hmin hz) _
  rw [mul_assoc]
  apply le_trans _ hρ
  apply le_trans _ (le_of_eq (div_mul_cancel₀ (ρ x) (sq_pos_of_pos hR).ne'))
  rw [sq R] at hq ⊢
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hab z hz).2 (ht z hz).2
    (trial_pos isProfile_profile hp hh hz).le hR.le) hq.le

theorem trial_stability (hL : 0 < L) (hp : Density volume (seg L) ρ) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → h ≤ L → ∀ a, GaussianScaling (seg L) h ρ a →
      (∫ x, (a x - trial profile ρ L h x)^2 ∂dx L) ≤
        D * (∫ x, trialResidual L h ρ x ^ 2 ∂dx L) ∧
      |gain L h ρ a| ≤ D * (∫ x, trialResidual L h ρ x ^ 2 ∂dx L) := by
  obtain ⟨d, hd, M, hM, q, hq, hs⟩ := scaling_box hL hp
  refine ⟨max (1/q^2) (2*(max M 0/d)/q), by positivity, fun h hh h₁ a ha => ?_⟩
  obtain ⟨ha', hb', hbq⟩ := hs h hh h₁ a ha
  have hk : CompactKernel (seg L) (gaussian h) := gaussian_compactKernel hh isCompact_Icc
  obtain ⟨he, hg, hu⟩ := hk.trial_L2 (μ := volume) (gaussian_positiveKernel hh) hp.cont
    ha.cont (trial_cont isProfile_profile hp hh) hd ha' hb' ha.eq hq hbq
  have hn : 0 ≤ ∫ x, trialResidual L h ρ x ^ 2 ∂dx L := integral_nonneg fun _ => sq_nonneg _
  constructor
  · simp_rw [sub_sq_comm (a _) (trial profile ρ L h _)]
    apply he.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    unfold trialResidual dx
    exact le_of_eq (by ring)
  · unfold gain
    rw [abs_of_nonneg hg]
    apply hu.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
    unfold trialResidual dx
    exact le_of_eq (by ring)

end SinkhornBoundary
