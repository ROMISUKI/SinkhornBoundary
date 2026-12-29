module

public import Formalization.SinkhornBoundary.CompactScaling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! ## Gaussian comparison on an arbitrary finite-dimensional domain -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Metric Module
open scoped Topology ENNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {c L h R : ℝ} {x y : E}

def radial (c h : ℝ) (x y : E) := exp (-c*(dist x y/h)^2) / h^finrank ℝ E

def radialMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) :=
  (π/c)^((finrank ℝ E:ℝ)/2)

theorem radial_pos (c : ℝ) (hh : 0 < h) (x y : E) : 0 < radial c h x y := by
  unfold radial
  positivity

theorem radial_max (hc : 0 < c) (hh : 0 < h) (x y : E) :
    radial c h x y ≤ 1/h^finrank ℝ E := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))

theorem radial_min (hc : 0 < c) (hh : 0 < h) (hd : dist x y ≤ R*h) :
    exp (-c*R^2)/h^finrank ℝ E ≤ radial c h x y := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (div_nonneg dist_nonneg hh.le) ((div_le_iff₀ hh).mpr hd) 2)
    (neg_nonpos.mpr hc.le))

theorem radial_tail (hc : 0 < c) (hh : 0 < h) (hr : 0 ≤ R) (hd : R*h ≤ dist x y) :
    radial c h x y ≤ exp (-(c/2)*R^2) * radial (c/2) h x y := by
  unfold radial
  rw [← mul_div_assoc, ← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr ((le_div_iff₀ hh).mpr hd) 2) hc.le]

theorem radial_mass_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hc : 0 < c) : 0 < radialMass E c := by unfold radialMass; positivity

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_mass (hc : 0 < c) (hh : 0 < h) (x : E) :
    ∫ y, radial c h x y = radialMass E c := by
  let F := fun v : E => exp (-c*‖v‖^2)
  have he (y : E) : radial c h x y = F (h⁻¹ • (x-y)) / h^finrank ℝ E := by
    rw [radial,dist_eq_norm,div_eq_inv_mul ‖x-y‖]
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
  simp_rw [he,integral_div]
  rw [integral_sub_left_eq_self (fun v => F (h⁻¹ • v)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hh.le,smul_eq_mul,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hh.ne')]
  exact GaussianFourier.integral_rexp_neg_mul_sq_norm hc

theorem radial_int (hc : 0 < c) (hh : 0 < h) (x : E) : Integrable (radial c h x) := by
  by_contra hn
  exact (radial_mass_pos E hc).ne' ((radial_mass hc hh x).symm.trans (integral_undef hn))

/-- Integration is over the open domain, including when the first argument
of a row belongs to its boundary. -/
def domainVolume (U : Set E) : Measure (closure U) :=
  (volume.restrict U).comap Subtype.val

theorem domain_integral (U : Set E) (F : E → ℝ) :
    (∫ x : closure U, F x ∂domainVolume U) = ∫ x in U, F x := by
  rw [domainVolume,integral_subtype_comap isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure]

theorem domain_measure (U : Set E) {S : Set E} (hs : MeasurableSet S) :
    domainVolume U (Subtype.val ⁻¹' S) = volume (S ∩ U) := by
  rw [← Measure.map_apply measurable_subtype_coe hs,domainVolume,
    map_comap_subtype_coe isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure,
    Measure.restrict_apply hs]

theorem domain_finite (hk : IsCompact (closure U)) : IsFiniteMeasure (domainVolume U) := by
  constructor
  simpa [domain_measure U MeasurableSet.univ] using
    (show domainVolume U (Subtype.val ⁻¹' (univ : Set E)) < ∞ by
      rw [domain_measure U MeasurableSet.univ,univ_inter]
      exact (measure_mono subset_closure).trans_lt hk.measure_lt_top)

theorem domain_ball {y : E} {r : ℝ} (hh : 0 < h) (hy : ball y (h*r) ⊆ U) :
    (domainVolume U).real (Subtype.val ⁻¹' ball y (h*r)) =
      h^finrank ℝ E * volume.real (ball (0:E) r) := by
  rw [measureReal_def,domain_measure U measurableSet_ball,inter_eq_left.mpr hy,
    Measure.addHaar_ball_mul_of_pos volume y hh,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem radial_row (U : Set E) (hc : 0 < c) (hh : 0 < h) (x : E) :
    ∫ y : closure U, radial c h x y ∂domainVolume U ≤ radialMass E c := by
  rw [domain_integral U (radial c h x)]
  exact (setIntegral_le_integral (radial_int hc hh _) (.of_forall fun _ =>
    (radial_pos c hh _ _).le)).trans_eq (radial_mass hc hh _)

theorem radial_local_int (hk : IsCompact (closure U)) (c h : ℝ) (x : E) :
    Integrable (fun y : closure U => radial c h x y) (domainVolume U) := by
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun y : closure U => radial c h x y) := by unfold radial; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SinkhornBoundary
