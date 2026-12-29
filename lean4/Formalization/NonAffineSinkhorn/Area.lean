module

public import Formalization.NonAffineSinkhorn.Concentration
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Identification with the normal-column area used by `Collar.coefficient`.
It has the Euclidean normalization by `Tube.minkowski`. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module NormedSpace SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Collar NonAffineSinkhorn.Body.Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (X : Body E)

theorem tip_injective : Injective X.tip := by
  have he (u : Dir E) : normalize (X.tip u-X.o) = u.val := by
    change normalize (X.o + radius X.identity.model X.o u • u.val - X.o) = _
    rw [add_sub_cancel_left,normalize_smul_of_pos (radius_pos X.center u),
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]
  intro u v h
  exact Subtype.ext ((he u).symm.trans (by rw [h,he]))

theorem area_cont : Continuous (areaWeight X) :=
  ((radius_cont (s := X.identity.model) X.center).pow _).div
    (X.identity.defining.rate_cont X.center) (fun u => (X.identity.defining.rate_pos X.center u).ne')

theorem distance_slope {r : ℝ} (H : Tube 1 (interior X.U) r) (u : Dir E) :
    Tendsto (fun t => depth (interior X.U) (X.rayPoint u t)/t) (𝓝[>] 0)
      (𝓝 (rate X.identity.model X.F X.o u)) := by
  have hx := X.tip_mem u
  have hp : X.tip u ∈ frontier (interior X.U) := X.frontier_int.symm ▸ hx
  have hd := (H.derivative (H.near hp)).hasFDerivWithinAt (s := closure (interior X.U))
  have h := inward_quotient (v := X.o-X.tip u) hd (depth_zero hp)
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht =>
      line_in (s := X.identity.model) X.center u ht)
  rw [neg_apply,innerSL_apply_apply,direction_frontier hp,(X.outward hx).normal_eq,chartNormal,
    inner_neg_left,neg_neg,real_inner_smul_left] at h
  change Tendsto _ _ (𝓝 (fderiv ℝ X.F (X.tip u) (X.o-X.tip u)/X.identity.model.speed X.F (X.tip u)))
  rw [X.self_speed hx,div_eq_inv_mul]
  simp only [chartGradient,InnerProductSpace.toDual_symm_apply] at h
  exact h

theorem tent_ray : (∫ s, tent s ∂ν) = 1/2 := by
  have h : ∀ s ∈ Ioi (0:ℝ) \ Ioo 0 1, tent s = 0 :=
    fun s hs => tent_zero (le_of_not_gt fun he => hs.2 ⟨hs.1,he⟩)
  rw [ν,ray,integral_Ici_eq_integral_Ioi,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self h]
  simpa using tent_mass zero_lt_one (le_refl (1:ℝ)) (one_mul (1:ℝ))

variable [MeasurableSpace E] [BorelSpace E]

theorem tip_embedding : MeasurableEmbedding X.tip :=
  ((edge_cont (s := X.identity.model) X.center).isClosedEmbedding X.tip_injective).measurableEmbedding

variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tube : ∃ r, Tube 1 (interior X.U) r :=
  regular_tube isOpen_interior (X.compact.isBounded.subset interior_subset)
    ⟨_,X.center⟩ X.boundary_reg

theorem area_test {g : E → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂area (interior X.U)) =
    ∫ u, areaWeight X u * g (X.tip u) ∂(volume : Measure E).toSphere := by
  obtain ⟨r,H⟩ := X.tube
  have h := X.thin_limit (depth_cont (interior X.U)) hg.continuousOn tent_cont
    (fun _ => tent_le) (fun _ => tent_zero) X.distance_lower
    (X.identity.defining.rate_pos X.center) (X.distance_slope H)
  rw [tent_ray,← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier
    (X.convex.addHaar_frontier volume))] at h
  have he := tendsto_nhds_unique (H.normal_tent hg.continuousOn) h
  apply (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [he,one_div,← div_eq_inv_mul]
  congr 1
  unfold surface
  apply integral_congr_ae
  filter_upwards with u
  unfold areaWeight
  ring

theorem area_measure :
    area (interior X.U) =
      (weighted (volume : Measure E).toSphere (areaWeight X)).map X.tip := by
  obtain ⟨r,H⟩ := X.tube
  have := H.area_finite
  have hi : Integrable (areaWeight X) (volume : Measure E).toSphere := compact_int X.area_cont
  have : IsFiniteMeasure (weighted (volume : Measure E).toSphere (areaWeight X)) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [X.tip_embedding.integral_map,weighted_integral X.area_cont.measurable
    (fun u => (areaWeight_pos X u).le)]
  exact X.area_test g.continuous

theorem area_integral (g : E → ℝ) :
    (∫ x, g x ∂area (interior X.U)) =
    ∫ u, areaWeight X u * g (X.tip u) ∂(volume : Measure E).toSphere := by
  rw [X.area_measure,X.tip_embedding.integral_map,weighted_integral X.area_cont.measurable
    (fun u => (areaWeight_pos X u).le)]

theorem Gradient.leading_area {X : Body E} (P : X.Gradient) :
    P.leadingBias = Collar.coefficient (interior X.U) X.f (fderiv ℝ P.T) := by
  rw [P.normal_formula,Collar.coefficient,X.area_integral]
  simp_rw [mul_assoc]
  rfl

end NonAffineSinkhorn.Body
