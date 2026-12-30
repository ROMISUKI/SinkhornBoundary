module

public import Formalization.NonAffineSinkhorn.Curvature
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Split off a normal Gaussian without choosing a moving tangent basis.
The linear involution exchanges the normal coordinate with an independent
real Gaussian. All integrals still use the fixed space E. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module SinkhornBoundary
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Slice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E}

def point (n x : E) (z : ℝ) := x + (z-⟪n,x⟫) • n

theorem projection (hn : ‖n‖ = 1) (x : E) (z : ℝ) : ⟪n,point n x z⟫ = z := by
  simp [point, inner_add_right, real_inner_smul_right, hn]

theorem energy (hn : ‖n‖ = 1) (x : E) (z : ℝ) :
    ‖point n x z‖^2 + ⟪n,x⟫^2 = ‖x‖^2 + z^2 := by
  rw [point, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hn,
    real_inner_smul_right, real_inner_comm x]
  ring

def exchange (n : E) : E × ℝ →ₗ[ℝ] E × ℝ where
  toFun v := (point n v.1 v.2, ⟪n,v.1⟫)
  map_add' := by
    intro v w
    simp only [point, Prod.fst_add, Prod.snd_add, inner_add_right, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by module, trivial⟩
  map_smul' := by
    intro a v
    simp only [point, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul,
      RingHom.id_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst]
      module
    · rfl

theorem exchange_twice (hn : ‖n‖ = 1) : Involutive (exchange n) := by
  rintro ⟨x,z⟩
  change (point n (point n x z) ⟪n,x⟫, ⟪n,point n x z⟫) = (x,z)
  rw [projection hn, Prod.mk.injEq, point, projection hn, point]
  exact ⟨by module,rfl⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exchange_volume (hn : ‖n‖ = 1) :
    MeasurePreserving (exchange n) (volume.prod volume) (volume.prod volume) := by
  have he : exchange n * exchange n = 1 := LinearMap.ext (exchange_twice hn)
  have hd : |(exchange n).det| = 1 := by
    have h := congrArg LinearMap.det he
    rw [map_mul, map_one] at h
    nlinarith [sq_abs ((exchange n).det), abs_nonneg ((exchange n).det)]
  refine ⟨(exchange n).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (abs_pos.mp (hd.symm ▸ zero_lt_one)),
    abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul]

def weight (x : E) := exp (-‖x‖^2)

theorem weight_int : Integrable (weight (E := E)) := by
  unfold weight
  simpa using Gaussian.gauss_int (E := E) zero_lt_one

theorem weight_mass : (∫ x : E, weight x) = Gaussian.mass E := by
  simpa [weight, Gaussian.mass] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) zero_lt_one

theorem weight_line : (∫ z : ℝ, weight z) = √π := by
  rw [weight_mass, Gaussian.mass, Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow]

theorem weighted_int {F : E → ℝ} (hf : Measurable F) {B : ℝ} (hb : ∀ r, |F r| ≤ B) :
    Integrable (fun x => F x * weight x) := by
  have hw : Measurable (weight (E := E)) := by unfold weight; fun_prop
  apply (weight_int.const_mul B).mono' (hf.mul hw).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight x from exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le

theorem split (hn : ‖n‖ = 1) {F : E → ℝ} (hf : Measurable F)
    {B : ℝ} (hb : ∀ r, |F r| ≤ B) :
    (∫ x, F x * weight x) * √π =
      ∫ x : E, ∫ z : ℝ, F (point n x z) * weight x * exp (-z^2) := by
  let G : E × ℝ → ℝ := fun v => F v.1 * weight v.1 * weight v.2
  have hi : Integrable G (volume.prod volume) := (weighted_int hf hb).mul_prod weight_int
  have he := exchange_volume hn
  let e : E × ℝ ≃ᵐ E × ℝ :=
    ⟨⟨exchange n, exchange n, exchange_twice hn, exchange_twice hn⟩,he.measurable,he.measurable⟩
  have hl := he.integral_comp (show MeasurableEmbedding (exchange n) from
    e.measurableEmbedding) G
  have hk := he.integrable_comp_of_integrable hi
  rw [← weight_line, ← integral_prod_mul, ← show (∫ v, (G ∘ exchange n) v ∂volume.prod volume) =
    (∫ v, G v ∂volume.prod volume) from hl, integral_prod _ hk]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with z
  change F (point n x z) * weight (point n x z) * weight ⟪n,x⟫ = _
  simp only [weight, Real.norm_eq_abs, sq_abs, mul_assoc, ← exp_add]
  rw [← neg_add, energy hn, neg_add]

theorem projected (hn : ‖n‖ = 1) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    (∫ x, f ⟪n,x⟫ * weight x) * √π =
      (∫ z, f z * exp (-z^2)) * Gaussian.mass E := by
  rw [split hn (F := fun x => f ⟪n,x⟫) (hf.comp (by fun_prop)) (fun _ => hb _)]
  simp_rw [projection hn, mul_right_comm (f _) (weight _), integral_mul_const, integral_const_mul,
    weight_mass]

def raised (m : ℝ → ℝ) (t : ℝ) := (Ici (0:ℝ)).indicator m t

variable {m : ℝ → ℝ}

theorem raised_meas (hm : IsProfile m) : Measurable (raised m) :=
  hm.cont.measurable_piecewise continuousOn_const measurableSet_Ici

theorem plane (hn : ‖n‖ = 1) (hm : IsProfile m) {s : ℝ} (hs : 0 ≤ s) :
    m s * (∫ x, raised m (s-⟪n,x⟫) * weight x) = Gaussian.mass E := by
  obtain ⟨B,hb⟩ := hm.abs_bound
  have hu (z : ℝ) : |raised m (s-z)| ≤ B := by
    unfold raised
    by_cases h : 0 ≤ s-z
    · rw [indicator_of_mem (mem_Ici.mpr h)]
      exact hb _ h
    rw [indicator_of_notMem (show s-z ∉ Ici 0 from h), abs_zero]
    exact (abs_nonneg _).trans (hb 0 le_rfl)
  have h := projected hn (f := fun z => raised m (s-z))
    ((raised_meas hm).comp (by fun_prop)) hu
  have he : (∫ z, raised m (s-z) * exp (-z^2)) =
      (∫ y in Ici 0, G (s-y)*m y) * √π := by
    rw [← integral_sub_left_eq_self _ volume s, ← integral_mul_const, ← integral_indicator
      measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_sub_cancel, raised]
    by_cases hz : z ∈ Ici (0:ℝ)
    · rw [indicator_of_mem hz, indicator_of_mem hz, G]
      field_simp
    rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  apply mul_right_cancel₀ (show √π ≠ 0 by positivity)
  rw [mul_assoc, h, he]
  linear_combination √π * Gaussian.mass E * hm.eq s hs

end NonAffineSinkhorn.Slice
