module

public import Formalization.NonAffineSinkhorn.DomainCenter

/-! Expansions of the cross, source and target terms individually. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {V : Set E} {g : E → ℝ}

theorem self_first (X : Body E) :
    X.identity.first = 2*C * perimeter (interior X.U) X.f := by
  obtain ⟨_,u⟩ := X.tube
  rw [perimeter,← u.area_eq,X.area_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he : Trace.zeroth profile = C := by simp [Trace.zeroth,C,logMoment,ν,ray]
  change _ * (2*X.ext (X.tip t)*((_ : ℝ)⁻¹ * Trace.zeroth profile)) = _
  rw [he,X.ext_eq _ (X.tip_mem t).1,Gradient.areaWeight]
  ring

theorem self_expansion (X : Body E) [IsProbabilityMeasure X.law] :
    Tendsto (fun h => (domainF h (interior X.U) (interior X.U) X.f X.f -
      h*(2*C*perimeter (interior X.U) X.f))/h^2)
      (𝓝[>] 0) (𝓝 (euclideanTerm (interior X.U) X.f)) := by
  have ht := X.identity.expansion
  rw [X.self_first,X.identity.radial_eq,X.identity.hessian_eq,X.identity_term] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [X.self_value hh]

namespace Gradient
variable {X : Body E} (P : X.Gradient)

def metricPerimeter :=
  ∫ x, X.f x * normalScale (fderiv ℝ P.T x) (outwardNormal (interior X.U) x)
    ∂surfaceMeasure (interior X.U)

theorem cross_first : P.first = 2*C * P.metricPerimeter := by
  obtain ⟨_,u⟩ := X.tube
  rw [metricPerimeter,← u.area_eq,X.area_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have he : Trace.zeroth profile = C := by simp [Trace.zeroth,C,logMoment,ν,ray]
  let x := X.tip t
  let r := radius X.identity.model X.o t ^ finrank ℝ E
  change r * (2*X.ext x*((X.levelRate x/P.model.speed X.F x)⁻¹ * Trace.zeroth profile)) =
    2*C * (r/(X.levelRate x/X.identity.model.speed X.F x) * (X.f x * _))
  rw [he,X.ext_eq _ (X.tip_mem t).1,(P.normal_speeds (X.tip_mem t)).1,inv_div,div_div_eq_mul_div]
  ring

variable [IsProbabilityMeasure X.law] (hg : DomainDensity V g)
  (ho : P.T '' interior X.U = V) (hp : X.law.map P.T = SinkhornBoundary.law volume V g)
include hg ho hp

theorem cross_expansion :
    Tendsto (fun h => (domainF h (interior X.U) V X.f g - h*(2*C*P.metricPerimeter))/h^2)
      (𝓝[>] 0) (𝓝 P.hessianTerm) := by
  have ht := P.expansion
  rw [P.cross_first,P.radial_eq,P.hessian_eq] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [P.cross_value hg ho hp hh]

theorem image_first (hw : RegularBoundary V) :
    P.firstY = 2*C * perimeter V g := by
  obtain ⟨_,u⟩ := X.tube
  obtain ⟨_,w⟩ := regular_tube hg.opened hg.bounded hg.ne hw
  rw [perimeter,P.target_integral ho w,← u.area_eq,X.area_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hx := (X.tip_mem t).1
  have he : Trace.zeroth profile = C := by simp [Trace.zeroth,C,logMoment,ν,ray]
  let x := X.tip t
  let r := radius X.identity.model X.o t ^ finrank ℝ E
  change r * (2*X.ext x*((P.rateY t)⁻¹ * Trace.zeroth profile)) =
    2*C * (r/(X.levelRate x/X.identity.model.speed X.F x) *
      (P.imageData.areaRatio (P.logVolume 1) x * g (P.T x)))
  have hs := X.identity.defining.speed_pos hx
  rw [he,X.ext_eq _ hx,P.target_mass hg ho hp hx,P.rate_image,DepthData.rateAt,inv_div,
    DepthData.areaRatio,P.volume_image hx,div_div_eq_mul_div]
  unfold x
  field_simp

theorem target_expansion (hd : DifferentiableOn ℝ g (closure V)) (hw : RegularBoundary V) :
    Tendsto (fun h => (domainF h V V g g - h*(2*C*perimeter V g))/h^2)
      (𝓝[>] 0) (𝓝 (euclideanTerm V g)) := by
  have := X.prob_instance
  have ht := P.image_expansion
  rw [P.image_first hg ho hp hw,P.target_eq,P.image_eq,P.target_term hg ho hp hd hw] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [P.image_value hg ho hp hh]

end Gradient
end NonAffineSinkhorn.Body
