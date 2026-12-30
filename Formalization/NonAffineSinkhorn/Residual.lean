module

public import Formalization.NonAffineSinkhorn.Deep
public import Formalization.NonAffineSinkhorn.Row
public import Formalization.NonAffineSinkhorn.Root

/-! The interior row error is little-oh of h almost everywhere. Its
mean-square limit only needs a uniform bound on the geometric chart row. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function Metric
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn
open Local Model Chart
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E}

namespace Frame
variable (p : Frame s)

theorem inv_continuous (x : s.U) :
    let w := coord (p.A x) (p.B x) s.T x
    ContinuousOn (invFunOn w s.U) (w '' s.U) := by
  intro w
  have hi : InjOn w s.U := injective (p.pair _ x.property) s.cpos s.lower _
  have hc : 0 < √s.c := Real.sqrt_pos.mpr s.cpos
  apply LipschitzOnWith.continuousOn (K := ⟨(√s.c)⁻¹, by positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [hi.leftInvOn_invFunOn hy, hi.leftInvOn_invFunOn hz, dist_eq_norm, dist_eq_norm]
  change _ ≤ (√s.c)⁻¹ * _
  rw [le_inv_mul_iff₀ hc]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt s.cpos.le, norm_sub_rev y z]
  exact (s.lower _ hy _ hz).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (coord_gap (p.pair _ x.property) s.T x y z).symm)

theorem image_nhds (x : s.U) (hx : x.val ∈ interior s.U) :
    coord (p.A x) (p.B x) s.T x '' s.U ∈ 𝓝 (0:E) := by
  let w := coord (p.A x) (p.B x) s.T x
  have hd : HasFDerivAt w (p.A x).toContinuousLinearMap x := by
    have he : slope (p.A x) (p.B x) (s.M x) = (p.A x).toContinuousLinearMap := by
      ext v
      change (1/2:ℝ) • (p.A x v + p.B x (s.M x v)) = p.A x v
      rw [p.factor _ x.property]
      module
    rw [← he]
    exact coord_derivative (s.deriv _ x.property) _ _ _
  have hs : ContDiff ℝ 2 w := by
    have ht := s.smooth
    unfold w coord
    fun_prop
  have hz : w x = 0 := by simp [w,coord]
  have hmap := (hs.contDiffAt.hasStrictFDerivAt hd (by norm_num)).map_nhds_eq_of_equiv
  rw [hz] at hmap
  rw [← hmap]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp hx)

variable [MeasurableSpace E] [BorelSpace E]

theorem chart_interior (x : s.U) (hx : x.val ∈ interior s.U) :
    Tendsto (fun h : ℝ => residual s.μ (p.chartP h) x / h) (𝓝[>] 0) (𝓝 0) := by
  let w := coord (p.A x) (p.B x) s.T x
  let y := invFunOn w s.U
  have hi : InjOn w s.U := injective (p.pair _ x.property) s.cpos s.lower _
  have h₀ : y 0 = x := by
    have hz : w x = 0 := by simp [w,coord]
    rw [← hz]
    exact hi.leftInvOn_invFunOn x.property
  have hc : Continuous w := by
    have ht := s.smooth.continuous
    unfold w coord
    fun_prop
  have he := flat_deep (s.compact.image hc) (p.image_nhds x hx)
    (s.cr.comp_continuousOn (p.inv_continuous x)) (fun _ _ => s.rn _)
    (show 0 < s.R (y 0) by rw [h₀]; exact s.rp _ hx) s.profile
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [residual, p.image_row hh]
  simp only [comp_apply, v, w, show invFunOn (coord (p.A x) (p.B x) s.T x) s.U 0 = x.val from h₀]

variable [IsProbabilityMeasure s.μ]

include p in
theorem interior_row (x : s.U) (hx : x.val ∈ interior s.U)
    (hq : DifferentiableAt ℝ s.q x.val) :
    Tendsto (fun h : ℝ => residual s.μ (s.P h) x / h) (𝓝[>] 0) (𝓝 0) := by
  have he := (p.rowChange_limit x hx hq).add (p.chart_interior x hx)
  rw [zero_add] at he
  apply he.congr
  intro h
  rw [rowChange, sub_div, sub_add_cancel]

end Frame

namespace Model
variable [MeasurableSpace E] [BorelSpace E] (s : Model E) [IsProbabilityMeasure s.μ]

omit [IsProbabilityMeasure s.μ] in
theorem ae_interior :
    ∀ᵐ x ∂s.μ, x.val ∈ interior s.U ∧ DifferentiableAt ℝ s.q x.val := by
  have ha : s.μ ≪ volume := withDensity_absolutelyContinuous _ _
  apply ha.ae_le
  apply (ae_restrict_iff_subtype s.compact.measurableSet
    (μ := volume) (p := fun x => x ∈ interior s.U ∧ DifferentiableAt ℝ s.q x)).mp
  filter_upwards [interior_ae s.compact s.convex, ae_restrict_of_ae
    (s.lipq.ae_differentiableWithinAt_of_mem_of_real (μ := volume))] with x hx hq
  exact ⟨hx, (hq (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx)⟩

theorem residual_ae :
    ∀ᵐ x ∂s.μ, Tendsto (fun h : ℝ => residual s.μ (s.P h) x / h) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [s.ae_interior] with x hx
  exact s.frame.interior_row x hx.1 hx.2

theorem residual_energy {C : ℝ}
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, |residual s.μ (s.P h) x| ≤ C*h) :
    Tendsto (fun h : ℝ => (∫ x, residual s.μ (s.P h) x ^ 2 ∂s.μ) / h^2)
      (𝓝[>] 0) (𝓝 0) := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have h : Tendsto (fun h : ℝ => ∫ x, (residual s.μ (s.P h) x/h)^2 ∂s.μ)
      (𝓝[>] 0) (𝓝 (∫ _ : s.U, (0:ℝ) ∂s.μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((residual_cont s.μ (s.cp ht)).div_const t).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, he] with t ht he'
      filter_upwards with x
      rw [norm_pow, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t from ht)]
      have ht' : 0 < t := ht
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht').mpr (he' _)) 2
    · exact integrable_const _
    · filter_upwards [s.residual_ae] with x hx
      simpa using hx.pow 2
  simpa only [div_pow, integral_div, integral_zero] using h

end Model
end NonAffineSinkhorn
