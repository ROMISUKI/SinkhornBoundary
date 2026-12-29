module

public import Formalization.NonAffineSinkhorn.Gaussian
public import Formalization.SinkhornBoundary.HalfLine
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.Rademacher

/-! Scaling and dominated convergence on an actual domain. The indicator
is retained through the change of variables. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Module Filter Function SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem move (x r : E) :
    Tendsto (fun h : ℝ => x + h • r) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun h : ℝ => x + h • r) := by fun_prop
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem scaled_integral (hm : MeasurableSet U) (x : E) (F : E → ℝ)
    {h : ℝ} (hh : 0 < h) :
    (∫ y in U, F y) / h^(finrank ℝ E) = ∫ r, U.indicator F (x + h • r) := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => U.indicator F (x+z)) h
    (hR := hh.le), integral_add_left_eq_self, integral_indicator hm, smul_eq_mul,
    div_eq_inv_mul]

theorem row_limit {F : ℝ → E → ℝ} {G B : E → ℝ} {x : E}
    (hm : MeasurableSet U) (hx : x ∈ interior U) (hi : Integrable B)
    (hf : ∀ h : ℝ, 0 < h → Measurable (F h))
    (hb : ∀ h : ℝ, 0 < h → ∀ r : E, x+h • r ∈ U → ‖F h (x+h • r)‖ ≤ B r)
    (hg : ∀ r : E, Tendsto (fun h : ℝ => F h (x+h • r)) (𝓝[>] 0) (𝓝 (G r))) :
    Tendsto (fun h => (∫ y in U, F h y) / h^(finrank ℝ E)) (𝓝[>] 0) (𝓝 (∫ r, G r)) := by
  let f (h : ℝ) (r : E) := U.indicator (F h) (x + h • r)
  have hme (h : ℝ) (hh : 0 < h) : Measurable (f h) :=
    ((hf h hh).indicator hm).comp (by fun_prop : Measurable (fun r : E => x + h • r))
  have hlim (r : E) : Tendsto (fun h => f h r) (𝓝[>] 0) (𝓝 (G r)) := by
    apply (hg r).congr'
    filter_upwards [(move x r).eventually (mem_interior_iff_mem_nhds.mp hx)] with h hh
    exact (Set.indicator_of_mem hh _).symm
  have hb' (h : ℝ) (hh : 0 < h) (r : E) : ‖f h r‖ ≤ B r := by
    unfold f
    by_cases hr : x+h • r ∈ U
    · rw [Set.indicator_of_mem hr]
      exact hb h hh r hr
    rw [Set.indicator_of_notMem hr, norm_zero]
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s,hs,hs'⟩ := (hpos.and
      ((move x r).eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    exact (norm_nonneg _).trans (hb s hs r hs')
  have ht := tendsto_integral_filter_of_dominated_convergence (F := f) (f := G) B
    (Filter.Eventually.mono self_mem_nhdsWithin fun h hh => (hme h hh).aestronglyMeasurable)
    (Filter.Eventually.mono self_mem_nhdsWithin fun h hh => ae_of_all _ (hb' h hh))
    hi (ae_of_all _ hlim)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (scaled_integral hm x (F h) hh).symm

theorem row_bound {F B : E → ℝ} {x : E} {h : ℝ} (hm : MeasurableSet U)
    (hh : 0 < h) (hi : Integrable B) (hn : ∀ r, 0 ≤ B r)
    (hb : ∀ r : E, x+h • r ∈ U → ‖F (x+h • r)‖ ≤ B r) :
    ‖(∫ y in U, F y) / h^(finrank ℝ E)‖ ≤ ∫ r, B r := by
  rw [scaled_integral hm x F hh]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with r
  by_cases hr : x + h • r ∈ U
  · rw [indicator_of_mem hr]
    exact hb r hr
  rw [indicator_of_notMem hr, norm_zero]
  exact hn r

theorem pair_limit {F : ℝ → E → E → ℝ} {G : E → E → ℝ} {B : E → ℝ}
    (hk : IsCompact U) (hi : Integrable B) (hn : ∀ r, 0 ≤ B r)
    (hf : ∀ h : ℝ, 0 < h → Measurable (uncurry (F h)))
    (hb : ∀ h : ℝ, 0 < h → ∀ x ∈ U, ∀ r : E, x+h • r ∈ U → ‖F h x (x+h • r)‖ ≤ B r)
    (hg : ∀ᵐ x ∂volume.restrict U, x ∈ interior U ∧
      ∀ r : E, Tendsto (fun h : ℝ => F h x (x+h • r)) (𝓝[>] 0) (𝓝 (G x r))) :
    Tendsto (fun h => (∫ x in U, ∫ y in U, F h x y) / h^(finrank ℝ E)) (𝓝[>] 0)
      (𝓝 (∫ x in U, ∫ r, G x r)) := by
  have hm := hk.measurableSet
  let _ : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have e (h : ℝ) : (∫ x in U, ∫ y in U, F h x y) / h^(finrank ℝ E) =
      ∫ x in U, (∫ y in U, F h x y) / h^(finrank ℝ E) := by rw [integral_div]
  simp_rw [e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : E => ∫ r, B r)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have a : Measurable (fun x => ∫ y in U, F h x y) :=
      (hf h hh).stronglyMeasurable.integral_prod_right'.measurable
    exact (a.div_const _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [ae_restrict_mem hm] with x hx
    exact row_bound hm hh hi hn (hb h hh x hx)
  · exact integrable_const _
  · filter_upwards [hg] with x hx
    exact row_limit (F := fun h => F h x) hm hx.1 hi (fun h hh => (hf h hh).comp
      (measurable_const.prodMk measurable_id)) (fun h hh => hb h hh x (interior_subset hx.1)) hx.2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem profile_limit {m : ℝ → ℝ} (hm : IsProfile m) {R : E → ℝ} {x : E}
    (hR : ContinuousAt R x) (hx : 0 < R x) (r : E) :
    Tendsto (fun h : ℝ => m (R (x+h • r)/h)) (𝓝[>] 0) (𝓝 1) := by
  have h := (hR.tendsto.comp (move x r)).pos_mul_atTop hx tendsto_inv_nhdsGT_zero
  have ht := hm.log_tendsto.rexp.comp h
  rw [exp_zero] at ht
  apply ht.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 0)] with t ht'
  rw [div_eq_mul_inv]
  exact exp_log (hm.pos _ ht')

theorem interior_ae (hk : IsCompact U) (hc : Convex ℝ U) :
    ∀ᵐ x ∂volume.restrict U, x ∈ interior U := by
  have e := interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)
  filter_upwards [ae_restrict_mem hk.measurableSet, ae_restrict_of_ae e] with x hx he
  exact he.mpr hx

theorem poly_two {c : ℝ} (hc : 0 < c) :
    Integrable (fun r : E => ‖r‖^2 * exp (-c*‖r‖^2)) := by
  apply ((Gaussian.gauss_int (E := E) (half_pos hc)).const_mul (2/c)).mono' (by fun_prop)
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖r‖^2 * exp (-c*‖r‖^2))]
  have he : ‖r‖^2 ≤ 2/c * exp ((c/2)*‖r‖^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [add_one_le_exp (c/2*‖r‖^2)]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

end NonAffineSinkhorn.Local
