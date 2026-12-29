module

public import Formalization.NonAffineSinkhorn.Geometric
public import Formalization.SinkhornBoundary.AffineValue

/-! All three centred values in the `domainF` convention of the manuscript. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : Body E} {V : Set E} {g : E → ℝ} {h : ℝ}

theorem centered_domain [IsProbabilityMeasure X.prob]
    {U : Set E} {f : E → ℝ} {p q : X.U → E} {a b : X.U → ℝ}
    (hi : MeasurableEmbedding p) (hj : MeasurableEmbedding q)
    (hp : X.prob.map p = SinkhornBoundary.law volume U f)
    (hq : X.prob.map q = SinkhornBoundary.law volume V g)
    (hc : Carried (X.prob.map p)) (hd : Carried (X.prob.map q))
    (ha : ent X.prob a = entropy volume U f) (hb : ent X.prob b = entropy volume V g)
    (hh : 0 < h) :
    centered X.prob X.prob p q a b (h^2) (gaussianShift E h) = domainF h U V f g := by
  have : IsProbabilityMeasure (X.prob.map p) :=
    (Measure.isProbabilityMeasure_map_iff hi.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (X.prob.map q) :=
    (Measure.isProbabilityMeasure_map_iff hj.measurable.aemeasurable).mpr inferInstance
  have hs : sqCost (id : E → E) id = squaredDist := by
    funext z
    simp [sqCost,squaredDist,dist_eq_norm]
  have he := all_cost hc hd (pow_pos hh 2)
  have ht := all_transport hc hd
  rw [cost_embed _ _ hi hj] at he
  rw [transport_embed _ _ hi hj] at ht
  change cost X.prob X.prob (sqCost p q) (h^2) = _ at he
  change transport X.prob X.prob (sqCost p q) = _ at ht
  rw [centered,he,ht,hs,ha,hb,hp,hq]
  dsimp only [domainF]
  rw [← euclideanCost_zero]
  rfl

theorem source_entropy (X : Body E) :
    ent X.prob (fun x => X.f x) = entropy volume (interior X.U) X.f := by
  rw [ent,Gradient.prob_int,entropy,Measure.restrict_congr_set
    (interior_ae_eq_of_null_frontier (X.convex.addHaar_frontier volume))]
  exact integral_subtype X.compact.measurableSet (fun x => X.f x * log (X.f x))

theorem self_value (X : Body E) [IsProbabilityMeasure X.law] (hh : 0 < h) :
    X.identity.model.value h = domainF h (interior X.U) (interior X.U) X.f X.f := by
  have := X.prob_instance
  have hi := MeasurableEmbedding.subtype_coe X.compact.measurableSet
  have he := X.push_val.trans X.law_eq
  have hc := X.carried
  rw [← X.push_val] at hc
  rw [Model.value,X.identity.measure_eq,funext X.identity.density_eq,funext X.self_density]
  exact centered_domain hi hi he he hc hc X.source_entropy X.source_entropy hh

namespace Gradient
variable (P : X.Gradient) [IsProbabilityMeasure X.law] (hg : DomainDensity V g)
  (ho : P.T '' interior X.U = V) (hp : X.law.map P.T = SinkhornBoundary.law volume V g)
include hg ho hp

theorem target_entropy : ent X.prob P.gY = entropy volume V g := by
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
    (fun x (_ : x ∈ interior X.U) =>
      (P.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
    (P.injective.mono interior_subset) (fun y => g y * log (g y))
  rw [ho,Measure.restrict_congr_set
    (interior_ae_eq_of_null_frontier (X.convex.addHaar_frontier volume))] at hi
  rw [ent,prob_int,entropy,hi,← integral_subtype X.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  have he : P.gY x = g (P.T x) :=
    (P.relative_image x.property).symm.trans (P.target_relative hg ho hp x.property)
  rw [he,P.target_mass hg ho hp x.property,smul_eq_mul,mul_assoc]
  rfl

theorem image_value (hh : 0 < h) :
    P.valueY h = domainF h V V g g := by
  have := X.prob_instance
  have hc := P.image_carried
  rw [← P.target_push] at hc
  have hm := P.target_push.trans hp
  exact centered_domain P.target_embedding P.target_embedding hm hm hc hc
    (P.target_entropy hg ho hp) (P.target_entropy hg ho hp) hh

theorem cross_value (hh : 0 < h) :
    P.model.value h = domainF h (interior X.U) V X.f g := by
  have := X.prob_instance
  have hi := MeasurableEmbedding.subtype_coe X.compact.measurableSet
  have hc := X.carried
  have hd := P.image_carried
  rw [← X.push_val] at hc
  rw [← P.target_push] at hd
  rw [Model.value,P.measure_eq,funext P.density_eq,
    show P.model.g = P.gY from funext fun x => (P.Q_sq x).symm]
  exact centered_domain hi P.target_embedding (X.push_val.trans X.law_eq)
    (P.target_push.trans hp) hc hd X.source_entropy (P.target_entropy hg ho hp) hh

end Gradient
end NonAffineSinkhorn.Body
