module

public import Formalization.NonAffineSinkhorn.TargetSurface

/-! Both self terms on their own domains, including a nonconvex target.
The normal derivatives use the interior traces at the boundary. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Body E} {V : Set E} {g : E → ℝ} {x : E}

def euclideanWall (U : Set E) (f : E → ℝ) (x : E) :=
  -2*C₁ * fderivWithin ℝ f (closure U) x (outwardNormal U x) +
    (1/8-2*C₁) * curvature U x * f x

variable [MeasurableSpace E] [BorelSpace E]

def euclideanBulk (U : Set E) (f : E → ℝ) :=
  ∫ x in U, ‖fderivWithin ℝ f (closure U) x‖^2 / f x / 16

def euclideanTerm (U : Set E) (f : E → ℝ) :=
  euclideanBulk U f + ∫ x, euclideanWall U f x ∂surfaceMeasure U

def perimeter (U : Set E) (f : E → ℝ) := ∫ x, f x ∂surfaceMeasure U

namespace Body.Gradient
variable (P : X.Gradient) [IsProbabilityMeasure X.law]
    (hg : DomainDensity V g) (ho : P.T '' interior X.U = V)
    (hp : X.law.map P.T = SinkhornBoundary.law volume V g)

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure X.law] in
theorem map_closure (ho : P.T '' interior X.U = V) : MapsTo P.T X.U (closure V) := by
  have h := (P.domainMap ho).image_closure
  rw [X.closure_int] at h
  rw [← h]
  exact mapsTo_image _ _

include hg ho hp

theorem target_mass (hx : x ∈ X.U) : X.f x = P.jacobian x * g (P.T x) := by
  obtain ⟨_,_,m⟩ := P.gradient_map
  rw [X.law_eq] at hp
  have ha := m.jacobian X.domain_density hg ho hp
  rw [X.closure_int] at ha
  rw [jacobian,abs_of_pos (P.positive_map hx).det_pos]
  exact ha x hx

theorem target_relative (hx : x ∈ X.U) :
    X.relativeDensity (P.logVolume 1) x = g (P.T x) := by
  rw [relativeDensity,P.target_mass hg ho hp hx,Real.exp_neg,P.volume_image hx,
    mul_comm _ (g _),mul_assoc,mul_inv_cancel₀ (P.jac_pos hx).ne',mul_one]

variable (hd : DifferentiableOn ℝ g (closure V))
include hd

theorem target_derivative (hx : x ∈ X.U) :
    fderivWithin ℝ (X.relativeDensity (P.logVolume 1)) X.U x =
      (fderivWithin ℝ g (closure V) (P.T x)).comp (fderiv ℝ P.T x) := by
  have hm := P.map_closure ho
  have he : EqOn (X.relativeDensity (P.logVolume 1)) (g ∘ P.T) X.U :=
    fun _ => P.target_relative hg ho hp
  rw [fderivWithin_congr' he hx]
  exact ((hd _ (hm hx)).hasFDerivWithinAt.comp x
    (P.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt hm).fderivWithin
      (X.unique_on _ hx)

theorem target_energy (hx : x ∈ X.U) :
    X.f x * ‖(P.logSlope 1 x).comp (P.inv x)‖^2 / 16 =
      P.jacobian x * (‖fderivWithin ℝ g (closure V) (P.T x)‖^2 / g (P.T x) / 16) := by
  have hg' := hg.pos _ (P.map_closure ho hx)
  have hf := (relative_smooth (P.logVolume_smooth 1)).differentiableOn one_ne_zero _ hx
  have he := P.target_relative hg ho hp hx
  have h := (hf.hasFDerivWithinAt.log (he.trans_ne hg'.ne')).fderivWithin (X.unique_on _ hx)
  rw [he,P.target_derivative hg ho hp hd hx] at h
  have hc : (P.logSlope 1 x).comp (P.inv x) =
      (g (P.T x))⁻¹ • fderivWithin ℝ g (closure V) (P.T x) := by
    unfold logSlope
    rw [h]
    ext z
    simp only [ContinuousLinearMap.comp_apply,smul_apply,P.inverse_right hx]
  rw [hc,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,P.target_mass hg ho hp hx]
  field_simp

theorem target_fisher : P.imageBulk = euclideanBulk V g := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
    (fun x (_ : x ∈ interior X.U) =>
      (P.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
    (P.injective.mono interior_subset)
    (fun y => ‖fderivWithin ℝ g (closure V) y‖^2 / g y / 16)
  rw [ho,Measure.restrict_congr_set
    (interior_ae_eq_of_null_frontier (X.convex.addHaar_frontier volume))] at h
  refine Eq.trans ?_ h.symm
  exact setIntegral_congr_fun X.compact.measurableSet (fun _ => P.target_energy hg ho hp hd)

variable [Nontrivial E] (hw : RegularBoundary V)
include hw

theorem target_wall :
    P.imageData.surfaceTerm (P.logVolume 1) =
      ∫ y, euclideanWall V g y ∂surfaceMeasure V := by
  obtain ⟨_,u⟩ := X.tube
  obtain ⟨_,w⟩ := regular_tube hg.opened hg.bounded hg.ne hw
  rw [DepthData.surfaceTerm,P.target_integral ho w]
  apply integral_congr_ae
  filter_upwards [surface_ae (interior X.U)] with x hx
  have hx' := hx
  rw [X.frontier_int] at hx'
  rw [DepthData.boundaryDensity,P.target_relative hg ho hp hx'.1,
    P.target_derivative hg ho hp hd hx'.1,P.image_curvature ho u w hx,
    (P.transported_normal ho u w hx).2,ContinuousLinearMap.comp_apply,P.inverse_right hx'.1]
  rfl

theorem target_term : P.imageTerm = euclideanTerm V g := by
  rw [imageTerm,P.target_fisher hg ho hp hd,P.target_wall hg ho hp hd hw,euclideanTerm]

end Body.Gradient

namespace Body
variable (X : Body E) [Nontrivial E] [IsProbabilityMeasure X.law]

theorem identity_term : X.identity.hessianTerm = euclideanTerm (interior X.U) X.f := by
  have he := X.identity.convex_terms (Y := X) (by change id '' X.U = X.U; simp)
    (by change X.law.map id = X.law; simp)
  have hi : X.identity.imageTerm = euclideanTerm (interior X.U) X.f := by
    apply X.identity.target_term X.domain_density (show id '' interior X.U = _ from image_id _)
    · exact (Measure.map_id (μ := X.law)).trans X.law_eq
    · rw [X.closure_int]; exact X.density.differentiableOn one_ne_zero
    exact X.boundary_reg
  rw [Gradient.coefficient,hi,subtract,subtract] at he
  linarith only [he]

namespace Gradient
variable {X} (P : X.Gradient)

theorem geometric_expansion (hg : DomainDensity V g) (ho : P.T '' interior X.U = V)
    (hp : X.law.map P.T = SinkhornBoundary.law volume V g)
    (hd : DifferentiableOn ℝ g (closure V)) (hw : RegularBoundary V) :
    Tendsto (fun ε => (euclideanBias ε X.law (SinkhornBoundary.law volume V g) -
      surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T)*ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 (P.hessianTerm - euclideanTerm (interior X.U) X.f / 2 -
        euclideanTerm V g / 2)) := by
  have h := P.intrinsic_expansion hp
  rw [coefficient,subtract,X.identity_term,P.target_term hg ho hp hd hw] at h
  exact h

end Gradient
end Body
end NonAffineSinkhorn
