module

public import Formalization.NonAffineSinkhorn.ImageTrial
public import Formalization.NonAffineSinkhorn.ImageMoments

/-! Connect the two Gaussian moments to the probability kernel and
bound its integrated squared marginal defect. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice Local Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Body E} (P : X.Gradient) [IsProbabilityMeasure X.prob] {h : ℝ}

theorem prob_pair {F : X.U × X.U → ℝ} (hc : Continuous F)
    (G : E → E → ℝ) (he : ∀ x y : X.U, X.f x * (X.f y * F (x,y)) = G x y) :
    (∫ z, F z ∂X.prob.prod X.prob) = ∫ x in X.U, ∫ y in X.U, G x y := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  rw [integral_prod F (compact_int hc)]
  simp_rw [prob_int,← integral_const_mul,he,integral_subtype X.compact.measurableSet (G _),
    integral_subtype X.compact.measurableSet (fun x => ∫ y in X.U, G x y)]

theorem grad_eq (hh : 0 < h) :
    gradEnergy X.prob (P.trialY h) P.weightY / h^2 =
      (∫ x in X.U, ∫ y in X.U, P.kernel 2 h x y) / h^(finrank ℝ E) / (2*Gaussian.mass E) := by
  have hp := P.trial_cont hh
  have hw := P.weight_cont
  have hc : Continuous (fun z : X.U × X.U =>
      P.trialY h z * (P.weightY z.1-P.weightY z.2)^2 / (P.weightY z.1 * P.weightY z.2)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun z => (mul_pos (P.Q_pos _) (P.Q_pos _)).ne'
  have he := prob_pair (X := X) hc (fun x y => P.kernel 2 h x y * (h^2/scale E h)) (by
    intro x y
    have hx := P.Q_pos x
    have hy := P.Q_pos y
    have hs := scale_pos E hh
    rw [P.densityY x,P.densityY y,P.trial_eq hh]
    simp only [kernel,weightY,wgtY,wgt,profileY,chart,comp_apply]
    field_simp
    ring)
  rw [gradEnergy,he]
  simp_rw [integral_mul_const]
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  unfold scale
  field_simp

theorem grad_limit :
    Tendsto (fun h => gradEnergy X.prob (P.trialY h) P.weightY / h^2) (𝓝[>] 0) (𝓝 P.bulkY) :=
  P.pair_limitY.congr' (Eventually.mono self_mem_nhdsWithin fun _ hh => (P.grad_eq hh).symm)

def rowDiff (h : ℝ) (x : X.U) :=
  (residual X.prob (P.flatY h) x - residual X.prob (P.trialY h) x)/h

theorem rowDiff_eq (hh : 0 < h) (x : X.U) :
    P.rowDiff h x = (∫ y in X.U, P.kernel 1 h x y) / h^(finrank ℝ E) /
      (Gaussian.mass E * (P.jacobian x * P.Q x)) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  have hi : Integrable (fun y => P.trialY h (x,y)) X.prob :=
    compact_int ((P.trial_cont hh).comp (continuous_const.prodMk continuous_id))
  have hj : Integrable (fun y => P.flatY h (x,y)) X.prob :=
    compact_int ((P.flat_cont hh).comp (continuous_const.prodMk continuous_id))
  rw [rowDiff,residual,residual,sub_sub_sub_cancel_left,← integral_sub hi hj,div_div,
    ← integral_subtype X.compact.measurableSet,prob_int,← integral_div,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  have hx := P.Q_pos x
  have hy := P.Q_pos y
  have hd := P.jac_pos x.property
  have hs := scale_pos E hh
  rw [P.densityY y,flatY,P.trial_eq hh]
  change _ = _ / (h^(finrank ℝ E) * (Gaussian.mass E * (P.jacobian x * P.Q x)))
  rw [← mul_assoc (h^(finrank ℝ E)) (Gaussian.mass E),
    ← show scale E h = h^(finrank ℝ E) * Gaussian.mass E from rfl]
  simp only [kernel,weightY,wgtY,wgt,profileY,chart,comp_apply,pow_one]
  field_simp

theorem rowDiff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h, 0 < h → ∀ x, |P.rowDiff h x| ≤ C := by
  obtain ⟨B,hi,hn,hb⟩ := P.envelope 1
  obtain ⟨a,ha,hq⟩ := positive_min X.compact (P.jac_cont.mul P.Q_cont).continuousOn
    (fun _ hx => mul_pos (P.jac_pos hx) (P.Q_pos _))
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  refine ⟨(∫ r, B r)/(Gaussian.mass E*a),div_nonneg (integral_nonneg hn) (by positivity),?_⟩
  intro h hh x
  have hp := mul_pos hm (mul_pos (P.jac_pos x.property) (P.Q_pos x))
  rw [P.rowDiff_eq hh,abs_div,abs_of_pos hp,← Real.norm_eq_abs]
  exact div_le_div₀ (integral_nonneg hn)
    (row_bound X.compact.measurableSet hh hi hn (hb h hh _ x.property)) (by positivity)
    (mul_le_mul_of_nonneg_left (hq _ x.property) hm.le)

theorem rowDiff_limit (x : X.U) (hx : x.val ∈ interior X.U) :
    Tendsto (fun h => P.rowDiff h x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hi,_,hb⟩ := P.envelope 1
  have ht := (row_limit (F := fun h => P.kernel 1 h x) X.compact.measurableSet hx hi
    (fun _ hh => (P.kernel_cont 1 hh).measurable.comp (measurable_const.prodMk measurable_id))
    (fun h hh => hb h hh _ x.property) (P.kernel_limit 1 hx)).div_const
      (Gaussian.mass E * (P.jacobian x * P.Q x))
  rw [P.odd_zero,zero_div] at ht
  exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun _ hh => (P.rowDiff_eq hh x).symm)

omit [IsProbabilityMeasure X.prob] in
theorem flat_interior (x : X.U) (hx : x.val ∈ interior X.U) :
    Tendsto (fun h => residual X.prob (P.flatY h) x / h) (𝓝[>] 0) (𝓝 0) := by
  have hi := P.chart_interior x hx
  have hz : P.chart x x = 0 := sub_self _
  rw [hz] at hi
  have h₀ : invFunOn (P.chart x) X.U 0 = x.val := by
    rw [← hz]
    exact (P.chart_inj x).leftInvOn_invFunOn x.property
  have he := flat_deep (X.compact.image (P.chart_cont x)) (mem_interior_iff_mem_nhds.mp hi)
    (P.depth_cont.comp_continuousOn (P.inv_chart_cont x)) (fun _ _ => P.depth_nonneg _)
    (by rw [comp_apply,h₀]; exact P.depth_pos hx) isProfile_profile
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [residual,P.flat_row hh]
  simp only [comp_apply,h₀,profileY]

theorem row_ae :
    ∀ᵐ x ∂X.prob, Tendsto (fun h => residual X.prob (P.trialY h) x / h) (𝓝[>] 0) (𝓝 0) := by
  have hi : ∀ᵐ x ∂X.prob, x.val ∈ interior X.U := by
    have ha : X.prob ≪ volume := withDensity_absolutelyContinuous _ _
    exact ha.ae_le ((ae_restrict_iff_subtype X.compact.measurableSet (μ := volume)
      (p := fun x => x ∈ interior X.U)).mp (interior_ae X.compact X.convex))
  filter_upwards [hi] with x hx
  have ht := (P.flat_interior x hx).sub (P.rowDiff_limit x hx)
  rw [sub_zero] at ht
  exact ht.congr fun h => by rw [rowDiff,sub_div,sub_sub_cancel]

variable [Nontrivial E]

theorem uniform_row : ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → ∀ x,
    |residual X.prob (P.trialY h) x| ≤ A*h := by
  obtain ⟨C,hC,hc⟩ := P.rowDiff_bound
  obtain ⟨c,hc',B,hB,hb⟩ := P.flat_decay
  refine ⟨B+C,by positivity,?_⟩
  intro h hh x
  have hd := hc h hh x
  rw [rowDiff,abs_div,abs_of_pos hh,div_le_iff₀ hh] at hd
  have he := (hb h hh x).trans (mul_le_of_le_one_right hB (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (div_nonneg (P.depth_nonneg _) hh.le))))
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh] at he
  rw [abs_sub_comm] at hd
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd,he]

theorem row_energy :
    Tendsto (fun h => (∫ x, residual X.prob (P.trialY h) x ^ 2 ∂X.prob)/h^2) (𝓝[>] 0)
      (𝓝 0) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨C,_,hc⟩ := P.uniform_row
  have h : Tendsto (fun h => ∫ x, (residual X.prob (P.trialY h) x/h)^2 ∂X.prob)
      (𝓝[>] 0) (𝓝 (∫ _ : X.U, (0:ℝ) ∂X.prob)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((residual_cont X.prob (P.trial_cont ht)).div_const t).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x
      have ht' : 0 < t := ht
      rw [norm_pow,Real.norm_eq_abs,abs_div,abs_of_pos ht']
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ht').mpr (hc t ht' _)) 2
    · exact integrable_const _
    · filter_upwards [P.row_ae] with x hx
      simpa using hx.pow 2
  simpa only [div_pow,integral_div,integral_zero] using h

end NonAffineSinkhorn.Body.Gradient
