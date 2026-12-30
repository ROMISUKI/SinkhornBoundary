module

public import Formalization.NonAffineSinkhorn.TargetCurvature

/-! The cofactor formula for the target surface integral, extended from
continuous test functions to arbitrary integrands using the radial embedding. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Cone Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Body E} (P : X.Gradient) {V : Set E} {d : ℝ}

def imageWeight (u : Dir E) :=
  areaWeight X u * P.imageData.areaRatio (P.logVolume 1) (X.tip u)

theorem imageWeight_cont : Continuous P.imageWeight :=
  X.area_cont.mul ((P.imageData.area_continuous (P.logVolume_smooth 1)).comp_continuous
    (edge_cont (s := X.identity.model) X.center) (fun u => (X.tip_mem u).1))

theorem imageWeight_nonneg (u : Dir E) : 0 ≤ P.imageWeight u := by
  rw [imageWeight,P.image_area_ratio (X.tip_mem u)]
  exact mul_nonneg (areaWeight_pos X u).le (mul_nonneg (norm_nonneg _) (P.jac_pos (X.tip_mem u).1).le)

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem imageTip_embedding : MeasurableEmbedding (P.T ∘ X.tip) := by
  have hi : Injective (P.T ∘ X.tip) := fun u v he => X.tip_injective
    (P.injective (X.tip_mem u).1 (X.tip_mem v).1 he)
  exact ((P.smooth.continuous.comp (edge_cont (s := X.identity.model) X.center)).isClosedEmbedding
    hi).measurableEmbedding

theorem target_measure (ho : P.T '' interior X.U = V) (w : Tube 1 V d) :
    surfaceMeasure V = (weighted (volume : Measure E).toSphere P.imageWeight).map (P.T ∘ X.tip) := by
  obtain ⟨_,u⟩ := X.tube
  have := w.area_finite
  have hi : Integrable P.imageWeight (volume : Measure E).toSphere := compact_int P.imageWeight_cont
  have : IsFiniteMeasure (weighted (volume : Measure E).toSphere P.imageWeight) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  rw [← w.area_eq]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [P.imageTip_embedding.integral_map,weighted_integral P.imageWeight_cont.measurable
    P.imageWeight_nonneg,(P.domainMap ho).surface_change u w g.continuous.continuousOn,
    X.area_integral]
  apply integral_congr_ae
  filter_upwards with t
  have hx := X.tip_mem t
  rw [imageWeight,P.image_area_ratio hx,comp_apply,jacobian,abs_of_pos
    (P.positive_map hx.1).det_pos,inv]
  ring

theorem target_integral (ho : P.T '' interior X.U = V) (w : Tube 1 V d) (a : E → ℝ) :
    (∫ y, a y ∂surfaceMeasure V) =
    ∫ x, P.imageData.areaRatio (P.logVolume 1) x * a (P.T x) ∂surfaceMeasure (interior X.U) := by
  obtain ⟨_,u⟩ := X.tube
  rw [P.target_measure ho w,P.imageTip_embedding.integral_map,
    weighted_integral P.imageWeight_cont.measurable P.imageWeight_nonneg,
    ← u.area_eq,X.area_integral]
  simp only [comp_apply,imageWeight,mul_assoc]

end NonAffineSinkhorn.Body.Gradient
