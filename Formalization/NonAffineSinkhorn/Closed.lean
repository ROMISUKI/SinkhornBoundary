module

public import Formalization.NonAffineSinkhorn.SecondForm
public import Formalization.NonAffineSinkhorn.WallIntegral
public import Formalization.NonAffineSinkhorn.Rigidity

/-! The radial formula using only C and C₁ from the half-line problem.
There are no remaining integrals in the Gaussian or depth variables. -/
@[expose] public noncomputable section
open Real Set Filter Function Module MeasureTheory SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Moving Slice Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def crossWall (p : Frame P.model) (u : Dir E) :=
  let z := P.edgePt u
  let n := p.outer X.F z
  let D := P.crossForm p z
  wall (rate P.model X.F X.o u) (accel P.model X.F X.o u)
    (X.f z) (jacSlope P.model X.ext X.o u) (2*tangentTrace n D) (D n n)

def targetWall [Nontrivial E] (u : Dir E) :=
  let z := P.edgePt u
  let n := P.direction z
  let D := P.imageForm z
  wall (P.rateY u) (P.accelY u) (X.f z) (jacSlope P.model X.ext X.o u)
    (2*tangentTrace n D) (D n n)

variable [MeasurableSpace E] [BorelSpace E]

def interiorTerm := ∫ x in X.U, P.model.frame.integrand (stdOrthonormalBasis ℝ E) x

def radialTerm := P.interiorTerm + surface P.model X.o (P.crossWall P.model.frame)

theorem cross_evaluation (p : Frame P.model) (u : Dir E) :
    (∫ t, Cone.correction p X.F X.ext X.o u t ∂ν) = P.crossWall p u := by
  have hx := P.edge_memY u
  have h := Cone.evaluate (P.defining.rate_pos X.center u) (accel P.model X.F X.o u)
    (X.f (P.edgePt u)) (jacSlope P.model X.ext X.o u)
    (P.cross_unit p hx) (P.crossForm p _) (P.crossLinear p _) (P.cross_law p hx _)
  unfold crossWall
  rw [← h]
  apply integral_congr_ae
  filter_upwards with t
  change 2*(_*t)*log (profile _) + 2*X.ext (P.edgePt u)*(_ * -flux profile _) +
    X.ext (P.edgePt u) * Approach.variation profile _ _
      (p.quadraticHeight X.F (P.edgePt u) _) = _
  rw [P.cross_height p hx,X.ext_eq _ hx.1]
  rfl

theorem radial_eq : P.second = P.radialTerm := by
  unfold second Frame.secondCoeff Frame.surfaceCoeff
  simp_rw [P.cross_evaluation]
  rfl

variable [Nontrivial E]

def targetTerm := P.bulkY + surface P.model X.o P.targetWall

def closedCoefficient := subtract P.radialTerm X.identity.radialTerm P.targetTerm

theorem target_evaluation (u : Dir E) :
    (∫ t, P.correctionY u t ∂ν) = P.targetWall u := by
  have hx := P.edge_memY u
  have h := Cone.evaluate (P.rateY_pos u) (P.accelY u)
    (X.f (P.edgePt u)) (jacSlope P.model X.ext X.o u)
    (P.direction_unit (P.edgePt u)) (P.imageForm _) (P.imageLinear _) (P.image_law_deriv hx _)
  unfold targetWall
  rw [← h]
  apply integral_congr_ae
  filter_upwards with t
  simp only [correctionY,P.image_height hx,X.ext_eq _ hx.1]

theorem target_eq : P.secondY = P.targetTerm := by
  unfold secondY boundaryY
  simp_rw [P.target_evaluation]
  rfl

theorem closed_eq : P.secondBias = P.closedCoefficient := by
  rw [secondBias,P.radial_eq,X.identity.radial_eq,P.target_eq]
  rfl

/-- The full non-affine coefficient in radial surface coordinates. -/
theorem closed_expansion [IsProbabilityMeasure X.law] {η : Measure E}
    (hp : X.law.map P.T = η) :
    Tendsto (fun ε => (sinkhorn X.law η id id ε - transport X.law η (sqCost id id) -
      (-C * ∫ u, areaWeight X u * X.f (P.edgePt u) * P.normalLoss (P.edgePt u)
        ∂(volume : Measure E).toSphere) * ε^(3/2:ℝ))/ε^2)
        (𝓝[>] 0) (𝓝 P.closedCoefficient) := by
  rw [← P.normal_formula,← P.closed_eq]
  exact P.general_expansion hp

end NonAffineSinkhorn.Body.Gradient
