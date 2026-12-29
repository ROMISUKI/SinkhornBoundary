module

public import Formalization.NonAffineSinkhorn.Extended
public import Formalization.NonAffineSinkhorn.Area
public import Formalization.SinkhornBoundary.PushCost

/-! Match the open-domain law and the precise cost definitions of the
high-dimensional development, including at regularization zero. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} {f : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem bias_eq_euclidean (μ η : Measure E) (ε : ℝ) :
    extendedBias μ η ε = euclideanBias ε μ η := by
  have he : sqCost (id : E → E) id = squaredDist := by
    funext z
    simp [sqCost,squaredDist,dist_eq_norm]
  rw [euclideanBias,← euclideanCost_zero]
  simp only [extendedBias,euclideanCost,he]

theorem open_law (hc : IsCompact K) (hv : Convex ℝ K) (f : E → ℝ) :
    weighted volume (K.indicator f) = law volume (interior K) f := by
  have he : (fun x => ENNReal.ofReal (K.indicator f x)) =
      K.indicator (fun x => ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [weighted,he,withDensity_indicator hc.measurableSet,law,
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hv.addHaar_frontier volume))]

theorem domain_of_closed (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x)
    (hm : IsProbabilityMeasure (weighted volume (K.indicator f))) :
    DomainDensity (interior K) f := by
  have he := hv.closure_interior_eq_closure_of_nonempty_interior hi
  rw [hc.isClosed.closure_eq] at he
  refine ⟨isOpen_interior,hc.isBounded.subset interior_subset,he.symm ▸ hf,he.symm ▸ hp,?_⟩
  rw [open_law hc hv,law] at hm
  have h := hm.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem isOpen_interior.measurableSet).mono
    fun x hx => (hp x (interior_subset hx)).le) ((hf.mono interior_subset).aestronglyMeasurable
      isOpen_interior.measurableSet),h,ENNReal.toReal_one]

namespace Body
variable (X : Body E)

theorem law_eq : X.law = SinkhornBoundary.law volume (interior X.U) X.f :=
  open_law X.compact X.convex X.f

theorem domain_density [IsProbabilityMeasure X.law] : DomainDensity (interior X.U) X.f :=
  domain_of_closed X.compact X.convex ⟨_,X.center⟩ X.density.continuousOn X.positive
    (inferInstanceAs (IsProbabilityMeasure X.law))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem closure_int : closure (interior X.U) = X.U :=
  (X.convex.closure_interior_eq_closure_of_nonempty_interior ⟨_,X.center⟩).trans
    X.compact.isClosed.closure_eq

omit [MeasurableSpace E] [BorelSpace E] in
theorem Gradient.gradient_map {X : Body E} (P : X.Gradient) :
    ∃ L B, GradientMap (interior X.U) P.φ P.T (fderiv ℝ P.T) P.ellipticity L B := by
  have hd := P.smooth.fderiv_right (m := 1) (by norm_num)
  obtain ⟨L,hL⟩ := X.compact.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨B,hB⟩ := X.lip hd.contDiffOn
  refine ⟨|L|+1,B,X.convex.interior,fun x _ => (P.grad x).hasFDerivAt.hasFDerivWithinAt,
    fun x _ => (P.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt,
    P.pos,by positivity,B.coe_nonneg,?_,?_⟩
  · rw [X.closure_int]
    intro x hx v
    rw [real_inner_comm]
    refine ⟨P.lower _ hx _,(real_inner_le_norm _ _).trans ?_⟩
    rw [sq,← mul_assoc,mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ P.T x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hL x hx).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)))
      (norm_nonneg _)
  rw [X.closure_int]
  intro x hx y hy
  rw [← dist_eq_norm]
  exact hB.dist_le_mul _ hx _ hy

end Body
end NonAffineSinkhorn
