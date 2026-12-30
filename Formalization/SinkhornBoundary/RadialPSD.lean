module

public import Formalization.SinkhornBoundary.Radial
public import Formalization.SinkhornBoundary.PositiveKernel
public import Mathlib.Tactic.Module

/-! ## Positivity of the comparison kernel, including on nonconvex supports -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Module

namespace SinkhornBoundary

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {τ : Measure Y} [SFinite μ] [SFinite τ]

theorem gram_positive {K : X → Y → ℝ} {G : X → X → ℝ} {B M C : ℝ}
    (hc : Measurable (Function.uncurry K)) (hi : ∀ x, Integrable (K x) τ)
    (hm : ∀ x, ∫ t, ‖K x t‖ ∂τ ≤ M) (hb : ∀ x t, ‖K x t‖ ≤ B)
    (hC : 0 < C) (he : ∀ x y, ∫ t, K x t * K y t ∂τ = C * G x y) :
    PositiveKernel μ G := by
  intro f hf
  let F := fun z : X × Y => f z.1 * K z.1 z.2
  have hF : Integrable F (μ.prod τ) := by
    have hm' : AEStronglyMeasurable F (μ.prod τ) :=
      hf.aestronglyMeasurable.comp_fst.mul hc.aestronglyMeasurable
    refine (integrable_prod_iff hm').mpr ⟨.of_forall fun x => (hi x).const_mul (f x),
      (hf.norm.mul_const M).mono' hm'.norm.integral_prod_right' ?_⟩
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [F,norm_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _)
  let W := fun t => ∫ y, f y * K y t ∂μ
  have hW : Integrable W τ := hF.integral_prod_right
  have hWb (t : Y) : ‖W t‖ ≤ (∫ y, ‖f y‖ ∂μ) * B := by
    rw [← integral_mul_const]
    have hkt : Measurable (fun y => K y t) := hc.comp (measurable_id.prodMk measurable_const)
    have hj := hf.mul_bdd hkt.aestronglyMeasurable (.of_forall fun y => hb y t)
    apply (norm_integral_le_integral_norm (μ := μ) (fun y => f y * K y t)).trans
    apply integral_mono hj.norm (hf.norm.mul_const _)
    intro y
    dsimp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  have hrow (x : X) : C * row μ G f x = ∫ t, K x t * W t ∂τ := by
    have hkt : Measurable (fun z : X × Y => K x z.2) :=
      hc.comp (measurable_const.prodMk measurable_snd)
    have hj : Integrable (fun z : X × Y => K x z.2 * (f z.1 * K z.1 z.2)) (μ.prod τ) :=
      hF.bdd_mul hkt.aestronglyMeasurable (.of_forall fun z => hb x z.2)
    rw [row,← integral_const_mul]
    calc
      _ = ∫ y, ∫ t, K x t * (f y * K y t) ∂τ ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        simp_rw [mul_left_comm (K x _) (f y), integral_const_mul,he]
        ring
      _ = ∫ t, ∫ y, K x t * (f y * K y t) ∂μ ∂τ := integral_integral_swap hj
      _ = _ := by simp_rw [integral_const_mul]; rfl
  have hj : Integrable (fun z : X × Y => f z.1 * K z.1 z.2 * W z.2) (μ.prod τ) :=
    hF.mul_bdd hW.aestronglyMeasurable.comp_snd (.of_forall fun z => hWb z.2)
  apply nonneg_of_mul_nonneg_right _ hC
  calc
    0 ≤ ∫ t, W t * W t ∂τ := integral_nonneg fun t => mul_self_nonneg _
    _ = ∫ t, ∫ x, f x * K x t * W t ∂μ ∂τ := by simp_rw [integral_mul_const]; rfl
    _ = ∫ x, ∫ t, f x * K x t * W t ∂τ ∂μ := (integral_integral_swap hj).symm
    _ = _ := by
      simp_rw [mul_assoc,integral_const_mul,← hrow]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c h : ℝ}

theorem radial_product (c h : ℝ) (x y z : E) :
    radial (2*c) h x z * radial (2*c) h y z =
      radial c h x y * radial (4*c) h ((2:ℝ)⁻¹ • (x+y)) z := by
  have hv := parallelogram_law_with_norm ℝ (x-z) (y-z)
  rw [show x-z+(y-z) = (2:ℝ) • ((2:ℝ)⁻¹ • (x+y)-z) by module,
    show x-z-(y-z) = x-y by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hv
  unfold radial
  rw [div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add]
  simp only [dist_eq_norm,div_pow]
  congr 2
  linear_combination (-c/h^2)*(-hv)

set_option maxHeartbeats 600000 in
theorem radial_positiveKernel [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : X → E} (hm : Measurable φ) (hc : 0 < c) (hh : 0 < h) :
    PositiveKernel μ (fun x y => radial c h (φ x) (φ y)) := by
  have h₂ : 0 < 2*c := by positivity
  have h₄ : 0 < 4*c := by positivity
  refine gram_positive (τ := (volume : Measure E)) (K := fun x => radial (2*c) h (φ x))
    (B := 1/h^finrank ℝ E) (M := radialMass E (2*c)) ?_ (fun _ => radial_int h₂ hh _)
    ?_ ?_ (radial_mass_pos E h₄) ?_
  · have h₁ : Measurable (fun z : X × E => (φ z.1,z.2)) :=
      (hm.comp measurable_fst).prodMk measurable_snd
    have h₂' : Continuous (fun z : E × E => radial (2*c) h z.1 z.2) := by unfold radial; fun_prop
    exact h₂'.measurable.comp h₁
  · intro x
    simp only [Real.norm_eq_abs,abs_of_pos (radial_pos _ hh _ _),radial_mass h₂ hh,le_refl]
  · intro x t
    rw [Real.norm_eq_abs,abs_of_pos (radial_pos _ hh _ _)]
    exact radial_max h₂ hh _ _
  · intro x y
    simp only [radial_product,integral_const_mul,radial_mass h₄ hh]
    exact mul_comm _ _

end SinkhornBoundary
