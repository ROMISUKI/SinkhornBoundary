module

public import Formalization.NonAffineSinkhorn.JacobiLaw

/-! The two coefficients of the Sinkhorn divergence for two convex
bodies and a smooth, uniformly elliptic gradient transport. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X Y : Body E}

def bias (X Y : Body E) (ε : ℝ) :=
  sinkhorn X.law Y.law id id ε - transport X.law Y.law (sqCost id id)

omit [MeasurableSpace E] [BorelSpace E] in
theorem self_density (X : Body E) (x : X.U) : X.identity.model.g x = X.f x := by
  have h := X.identity.model.jac_density x
  have he : (X.identity.model.M x).det = 1 := by
    change (fderiv ℝ (id : E → E) x.val).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id
  rw [he,abs_one,one_mul,X.identity.density_eq] at h
  exact h

namespace Gradient
variable (P : X.Gradient)

def surfaceTerm (Y : Body E) := subtract P.first X.identity.first Y.identity.first
def secondTerm (Y : Body E) := subtract P.second X.identity.second Y.identity.second

theorem target_density (ho : P.T '' X.U = Y.U) (hp : X.law.map P.T = Y.law) (x : X.U) :
    P.model.g x = Y.f (P.T x) := by
  apply mul_left_cancel₀ (abs_pos.mpr (P.det_ne _ x.property)).ne'
  rw [P.jacobi ho hp _ x.property,← P.density_eq x]
  exact P.model.jac_density x

variable [IsProbabilityMeasure X.law] [IsProbabilityMeasure Y.law]
  (ho : P.T '' X.U = Y.U) (hp : X.law.map P.T = Y.law)
include ho hp

theorem bias_sq {h : ℝ} (hh : 0 < h) :
    bias X Y (h^2) = h^2 * (P.model.value h - X.identity.model.value h/2 -
      Y.identity.model.value h/2) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  let _ : CompactSpace Y.U := isCompact_iff_compactSpace.mp Y.compact
  have := X.prob_instance
  have := Y.prob_instance
  have hx := MeasurableEmbedding.subtype_coe X.compact.measurableSet
  have hy := MeasurableEmbedding.subtype_coe Y.compact.measurableSet
  have ht := centered_pullback_sub (μ := X.prob) (ν := Y.prob)
    (P.label ho).toMeasurableEquiv (P.label_push ho hp)
    (p := Subtype.val) (q := Subtype.val) continuous_subtype_val continuous_subtype_val
    (fun x => X.f x) (fun y => Y.f y) (pow_pos hh 2) ((finrank ℝ E:ℝ)*log (h*√π))
  rw [bias,← X.push_val,← Y.push_val,sinkhorn_embed _ _ hx hy,transport_embed _ _ hx hy]
  unfold Model.value
  rw [P.measure_eq,X.identity.measure_eq,Y.identity.measure_eq,
    funext P.density_eq,funext X.identity.density_eq,funext Y.identity.density_eq,
    funext X.self_density,funext Y.self_density,funext (P.target_density ho hp)]
  exact ht

/-- Full two-term expansion with zero-extended probabilities and full squared cost.
Both supports are convex here. The two `Term`s are explicit geometric integrals
in the global radial charts, with the half-line profile of the squared-cost kernel. -/
theorem sinkhorn_expansion [Nontrivial E] :
    Tendsto (fun ε => (sinkhorn X.law Y.law id id ε - transport X.law Y.law (sqCost id id) -
      P.surfaceTerm Y * ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 (P.secondTerm Y)) :=
  subtract_limits (D := bias X Y) (fun _ hh => P.bias_sq ho hp hh)
    P.expansion X.identity.expansion Y.identity.expansion

end Gradient
end NonAffineSinkhorn.Body
