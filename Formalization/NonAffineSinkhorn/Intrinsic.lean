module

public import Formalization.NonAffineSinkhorn.FullContraction
public import Formalization.NonAffineSinkhorn.DomainLaw
public import Formalization.NonAffineSinkhorn.Compatibility

/-! The second coefficient of the actual Sinkhorn divergence. All integrals
are now against volume or Euclidean surface measure on the source. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
namespace Body.Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x : E}

theorem cross_area_ratio (hx : x ∈ X.U \ interior X.U) :
    P.crossData.areaRatio (P.logVolume (1/2)) x =
      normalScale (fderiv ℝ P.T x) (outwardNormal (interior X.U) x) * P.vol x := by
  have hd := X.identity.defining.speed_pos hx.1
  rw [DepthData.areaRatio,P.volume_cross hx.1]
  change P.model.speed X.F x / _ * _ = _
  rw [(P.normal_speeds hx).1,mul_div_cancel_left₀ _ hd.ne']

theorem image_area_ratio (hx : x ∈ X.U \ interior X.U) :
    P.imageData.areaRatio (P.logVolume 1) x =
      ‖P.inv x (outwardNormal (interior X.U) x)‖ * P.jacobian x := by
  have hd := X.identity.defining.speed_pos hx.1
  rw [DepthData.areaRatio,P.volume_image hx.1]
  change P.speed x / _ * _ = _
  rw [(P.normal_speeds hx).2,mul_div_cancel_left₀ _ hd.ne']
  rfl

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Hessian metric DT, relative density f/√det(DT). -/
def hessianTerm := P.hessianBulk + P.crossData.surfaceTerm (P.logVolume (1/2))

/-- Euclidean target self term pulled back by T, with metric (DT)². -/
def imageTerm := P.imageBulk + P.imageData.surfaceTerm (P.logVolume 1)

def coefficient := subtract P.hessianTerm X.identity.hessianTerm P.imageTerm

theorem hessian_eq : P.radialTerm = P.hessianTerm := by
  rw [radialTerm,P.bulk_contraction,P.cross_surface,DepthData.boundary_eq,hessianTerm]

theorem image_eq : P.targetTerm = P.imageTerm := by
  rw [targetTerm,P.image_bulk,P.image_surface,DepthData.boundary_eq,imageTerm]

theorem intrinsic_eq : P.closedCoefficient = P.coefficient := by
  rw [closedCoefficient,P.hessian_eq,X.identity.hessian_eq,P.image_eq,coefficient]

/-- Coefficient with the source open-domain law, standard Hausdorff surface
measure and the infimum over all couplings. No convexity of T(U) is used. -/
theorem intrinsic_expansion [IsProbabilityMeasure X.law] {η : Measure E}
    (hp : X.law.map P.T = η) :
    Tendsto (fun ε => (euclideanBias ε X.law η -
      surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T)*ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 P.coefficient) := by
  have h := P.extended_expansion hp
  simp_rw [bias_eq_euclidean,P.leading_surface,P.intrinsic_eq] at h
  exact h

theorem domain_expansion {V : Set E} {g : E → ℝ}
    (hf : DomainDensity (interior X.U) X.f)
    (hp : (SinkhornBoundary.law volume (interior X.U) X.f).map P.T =
      SinkhornBoundary.law volume V g) :
    Tendsto (fun ε => (euclideanBias ε (SinkhornBoundary.law volume (interior X.U) X.f)
      (SinkhornBoundary.law volume V g) -
      surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T)*ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 P.coefficient) := by
  have : IsProbabilityMeasure X.law := by
    rw [X.law_eq,← map_liftedLaw]
    have := hf.prob
    infer_instance
  rw [← X.law_eq] at hp ⊢
  exact P.intrinsic_expansion hp

theorem convex_terms [IsProbabilityMeasure X.law] {Y : Body E} [IsProbabilityMeasure Y.law]
    (ho : P.T '' X.U = Y.U) (hp : X.law.map P.T = Y.law) :
    P.coefficient = subtract P.hessianTerm X.identity.hessianTerm Y.identity.hessianTerm := by
  rw [← P.intrinsic_eq,← P.closed_eq,(P.convex_agreement ho hp).2,secondTerm,
    P.radial_eq,X.identity.radial_eq,Y.identity.radial_eq,P.hessian_eq,
    X.identity.hessian_eq,Y.identity.hessian_eq]

end Body.Gradient

theorem Interval.intrinsic_agreement {U : Body ℝ} (P : U.Gradient)
    {L R a b : ℝ} {f g : ℝ → ℝ} {X Y : ℝ ≃o ℝ}
    (hμ : U.law = shiftedLaw L f a) (hη : U.law.map P.T = shiftedLaw R g b)
    (q : Quantile L f X) (r : Quantile R g Y) :
    surfaceCoefficient (interior U.U) U.f (fderiv ℝ P.T) =
      -C * endpointA (traceDensity f X) (traceDensity g Y) ∧
    P.coefficient = coefficientB (traceDensity f X) (traceDensity g Y) := by
  rw [← P.leading_surface,← P.intrinsic_eq]
  exact Interval.agreement P hμ hη q r

end NonAffineSinkhorn
