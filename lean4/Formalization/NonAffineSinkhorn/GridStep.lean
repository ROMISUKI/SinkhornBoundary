module

public import Formalization.NonAffineSinkhorn.GridSum

/-! Stability of one logarithmic normalization. We compare a continuous
potential at each point with the discrete one at the corresponding centre. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
open scoped Topology
namespace NonAffineSinkhorn.Grid

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : SimpleFunc X X} {v w : X → ℝ} {a δ ε : ℝ}

theorem log_integral_le {F G : X → ℝ}
    (hf : Integrable (fun x => exp (F x)) μ) (hg : Integrable (fun x => exp (G x)) μ)
    (h : ∀ᵐ x ∂μ, F x - G x ≤ a) :
    log (∫ x, exp (F x) ∂μ) - log (∫ x, exp (G x) ∂μ) ≤ a := by
  have he : (∫ x, exp (F x) ∂μ) ≤ exp a * ∫ x, exp (G x) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hf (hg.const_mul _)
    filter_upwards [h] with x hx
    rw [← exp_add,exp_le_exp]
    exact sub_le_iff_le_add.mp hx
  have hl := log_le_log (integral_exp_pos hf) he
  rw [log_mul (exp_pos _).ne' (integral_exp_pos hg).ne',log_exp] at hl
  exact sub_le_iff_le_add.mpr hl

theorem log_integral_error {F G : X → ℝ}
    (hf : Integrable (fun x => exp (F x)) μ) (hg : Integrable (fun x => exp (G x)) μ)
    (h : ∀ᵐ x ∂μ, |F x - G x| ≤ a) :
    |(-log (∫ x, exp (F x) ∂μ)) - (-log (∫ x, exp (G x) ∂μ))| ≤ a := by
  have h₁ := log_integral_le hf hg (h.mono fun _ hx => (abs_sub_le_iff.mp hx).1)
  have h₂ := log_integral_le hg hf (h.mono fun _ hx => (abs_sub_le_iff.mp hx).2)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

variable [MetricSpace X] [BorelSpace X] {K : Set X}

theorem integrable_on_support (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hv : Continuous v) : Integrable v μ := by
  have h := hv.continuousOn.integrableOn_compact (μ := μ) hK
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at h

theorem weighted_error (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    (hv : Continuous v) (h : ∀ x ∈ K, |v x - w (P x)| ≤ a) :
    |(∫ x, v x ∂μ) - weighted P μ w| ≤ a := by
  rw [weighted_eq_integral,← integral_sub (integrable_on_support hK hμ hv) (integrable_comp P μ w)]
  have hb : ∀ᵐ x ∂μ, ‖v x - w (P x)‖ ≤ a := by
    filter_upwards [hμ] with x hx
    rw [norm_eq_abs]
    exact h x hx
  simpa only [norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (f := fun x => v x - w (P x)) hb

variable [LocallyCompactSpace X] {D : X × X → ℝ}

/-- Replacing both arguments of the cost by their representatives adds
at most `δ/ε` to the potential error, where `δ` bounds the cost error. -/
theorem soft_error (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hε : 0 < ε)
    (hD : Continuous D) (hd : ∀ x ∈ K, ∀ y ∈ K, |D (x,y) - D (P x,P y)| ≤ δ)
    (hv : Continuous v) (h : ∀ x ∈ K, |v x - w (P x)| ≤ a) :
    Continuous (Iteration.soft μ D ε v) ∧
    ∀ x ∈ K, |Iteration.soft μ D ε v x - soft P μ D ε w (P x)| ≤ a + δ/ε := by
  have hi (x : X) : Integrable (fun y => exp (v y - D (x,y)/ε)) μ :=
    integrable_on_support hK hμ
      (hv.sub ((hD.comp (continuous_const.prodMk continuous_id)).div_const ε)).rexp
  constructor
  · have hc : Continuous (uncurry fun x y => exp (v y - D (x,y)/ε)) :=
      ((hv.comp continuous_snd).sub (hD.div_const ε)).rexp
    have ht := continuous_parametric_integral_of_continuous (μ := μ) hc hK
    rw [Measure.restrict_eq_self_of_ae_mem hμ] at ht
    exact (ht.log fun x => (integral_exp_pos (hi x)).ne').neg
  intro x hx
  have hj : Integrable (fun y => exp (w (P y) - D (P x,P y)/ε)) μ :=
    integrable_comp P μ (fun y => exp (w y - D (P x,y)/ε))
  rw [Iteration.soft,soft,weighted_eq_integral]
  apply log_integral_error (hi x) hj
  filter_upwards [hμ] with y hy
  have he : |D (x,y)/ε - D (P x,P y)/ε| ≤ δ/ε := by
    rw [← sub_div,abs_div,abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hd x hx y hy) hε.le
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h y hy),abs_le.mp he]

end NonAffineSinkhorn.Grid
