module

public import Formalization.NonAffineSinkhorn.Extension
public import Formalization.NonAffineSinkhorn.Formula
public import Formalization.NonAffineSinkhorn.LinearCase

/-! The second-order expansion on the original open domains. Compared with
the surface theorem, we assume C¹ regularity of the source density up to
the boundary and a C³ neighbourhood extension of the potential. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary Asymptotics
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

def ExtendsPotential (U : Set E) (Φ : E → ℝ) :=
  ∃ ψ : E → ℝ, EqOn ψ Φ (closure U) ∧ ∀ x ∈ closure U, ContDiffAt ℝ 3 ψ x

omit [Nontrivial E] in
theorem prob_law (hf : DomainDensity U f) :
    IsProbabilityMeasure (law volume U f) := by
  rw [← map_liftedLaw]
  have := hf.prob
  infer_instance

theorem source_expansion (hf : DomainDensity U f) (hu : RegularBoundary U) (hv : Convex ℝ U)
    (hd : ContDiffOn ℝ 1 f (closure U)) :
    Tendsto (fun h => (domainF h U U f f - h*(2*C*perimeter U f))/h^2)
      (𝓝[>] 0) (𝓝 (euclideanTerm U f)) := by
  obtain ⟨X,rfl,rfl,_⟩ := lift_body hf hv hu hd
  have : IsProbabilityMeasure X.law := X.law_eq.symm ▸ prob_law hf
  exact X.self_expansion

section
variable (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hu : RegularBoundary U) (hv : RegularBoundary V)
  (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
  (hp : (law volume U f).map T = law volume V g)
  (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ)
include hf hg hu hv p ho hp hd hΦ

/-- The two limits and the bias from the same data; no target convexity,
preselected tubular neighbourhood, frame or trial kernel is required. -/
theorem domain_limits :
    Tendsto (fun h => (domainF h U V f g -
      h*(2*C*(∫ x, f x * normalScale (M x) (outwardNormal U x) ∂surfaceMeasure U)))/h^2)
      (𝓝[>] 0) (𝓝 (Hessian.cross U f M)) ∧
    Tendsto (fun h => (domainF h V V g g - h*(2*C*perimeter V g))/h^2)
      (𝓝[>] 0) (𝓝 (euclideanTerm V g)) ∧
    Tendsto (fun ε => (euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 (secondCoefficient U V f g M)) := by
  obtain ⟨X,rfl,rfl,hF⟩ := lift_body hf p.convex hu hd
  have : IsProbabilityMeasure X.law := X.law_eq.symm ▸ prob_law hf
  rw [ExtendsPotential,X.closure_int] at hΦ
  obtain ⟨P,ht,hm⟩ := lift_gradient p hΦ
  have hi := (ht.mono interior_subset).image_eq.trans ho
  have ha : P.T =ᵐ[X.law] T := by
    rw [← X.push_val,EventuallyEq,(MeasurableEmbedding.subtype_coe X.compact.measurableSet).ae_map_iff]
    exact ae_of_all _ fun x => ht x.property
  have he : X.law.map P.T = law volume V g := by rw [Measure.map_congr ha,X.law_eq,hp]
  have hD := P.target_differentiable hg hi he
  have hA : P.metricPerimeter = ∫ x, X.f x * normalScale (M x)
      (outwardNormal (interior X.U) x) ∂surfaceMeasure (interior X.U) := by
    apply integral_congr_ae
    filter_upwards [surface_ae _] with x hx
    rw [X.frontier_int] at hx
    rw [hm hx.1]
  rw [← P.open_cross hm hF,← hA]
  refine ⟨P.cross_expansion hg hi he,P.target_expansion hg hi he hD hv,?_⟩
  rw [secondCoefficient,← P.open_cross hm hF,← P.open_leading hm,← X.law_eq]
  exact P.geometric_expansion hg hi he hD hv

theorem second_order_limit :
    Tendsto (fun ε => (euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 (secondCoefficient U V f g M)) :=
  (domain_limits hf hg hu hv p ho hp hd hΦ).2.2

/-- Expansion for the full squared distance and the infimum over all
probability couplings, with a little-oh remainder at order ε². -/
theorem nonaffine_expansion :
    (fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ) - secondCoefficient U V f g M * ε^2)
      =o[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  have ht := (second_order_limit hf hg hu hv p ho hp hd hΦ).sub_const
    (secondCoefficient U V f g M)
  rw [sub_self] at ht
  apply isLittleO_of_tendsto'
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fun h => False.elim ((pow_pos (show 0 < ε from hε) 2).ne' h)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  conv_rhs => rw [sub_div,mul_div_cancel_right₀ _ (pow_pos (show 0 < ε from hε) 2).ne']

end
end NonAffineSinkhorn
