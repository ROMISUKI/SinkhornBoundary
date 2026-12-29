module

public import Formalization.NonAffineSinkhorn.DomainExpansion

/-! Affine specialization on the common geometric hypotheses.
We compare the coefficients of the same actual costs at every scale. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module Metric NormedSpace SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (X : Body E) {A R : E →L[ℝ] E}

theorem linear_lower (hA : PositiveMap A) :
    ∃ c > 0, ∀ v, c * ‖v‖^2 ≤ ⟪v,A v⟫ := by
  obtain ⟨c,hc,h⟩ := positive_min (isCompact_sphere (0:E) 1)
    (f := fun v => ⟪A v,v⟫) (by fun_prop)
    (fun v hv => hA.pos v (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne
      one_ne_zero)))
  refine ⟨c,hc,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have he := h (normalize v) (mem_sphere_zero_iff_norm.mpr (norm_normalize hv))
  apply (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq
  rw [sq,← mul_assoc,mul_comm (⟪_,_⟫) ‖v‖,← real_inner_smul_right,
    norm_smul_normalize,mul_comm,← real_inner_smul_left,← map_smul,norm_smul_normalize,
    real_inner_comm]

def linearGradient (hA : PositiveMap A) (b : E) : X.Gradient :=
  let R := hA.root.choose
  let c := (linear_lower hA).choose
  { T := fun x => A x + b
    φ := fun x => 1/2 * ‖R x‖^2 + ⟪b,x⟫
    ellipticity := c
    pos := (linear_lower hA).choose_spec.1
    potential := (contDiff_const.mul ((contDiff_norm_sq ℝ).comp R.contDiff)).add
      (innerSL ℝ b).contDiff
    smooth := A.contDiff.add contDiff_const
    grad := by
      intro x
      rw [hasGradientAt_iff_hasFDerivAt]
      have he := ((Radial.grad (R x)).hasFDerivAt.comp x R.hasFDerivAt).add
        (innerSL ℝ b).hasFDerivAt
      convert! he using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply,inner_add_left,add_apply,
        ContinuousLinearMap.comp_apply,innerSL_apply_apply]
      rw [← hA.root.choose_spec.1.inner]
      exact congrArg (fun z => ⟪z,v⟫ + ⟪b,v⟫)
        (DFunLike.congr_fun hA.root.choose_spec.2 x).symm
    lower := by
      intro x _ v
      rw [(A.hasFDerivAt.add_const b).fderiv]
      exact (linear_lower hA).choose_spec.2 v }

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [IsProbabilityMeasure X.law]

def affineP (A : E →L[ℝ] E) :=
  perimeter (affineImage A 0 (interior X.U)) (affineDensity A 0 X.f)

def affineB (A : E →L[ℝ] E) :=
  euclideanTerm (affineImage A 0 (interior X.U)) (affineDensity A 0 X.f)

theorem affine_self_expansion (hA : PositiveMap A) :
    Tendsto (fun h => (affineF h (interior X.U) X.f A - h*(2*C*X.affineP A))/h^2)
      (𝓝[>] 0) (𝓝 (X.affineB A)) := by
  have hp : X.law.map (fun x => A x + (0:E)) =
      SinkhornBoundary.law volume (affineImage A 0 (interior X.U)) (affineDensity A 0 X.f) := by
    rw [X.law_eq,hA.affine_push X.domain_density]
  have hi : MapsTo (fun y => A.inverse (y-0)) (closure (affineImage A 0 (interior X.U))) X.U := by
    rw [affineImage,← (hA.affine_homeo 0).image_closure,X.closure_int]
    rintro _ ⟨x,hx,rfl⟩
    simpa [hA.invertible.inverse_apply_self] using hx
  have hd := (X.density.comp (by fun_prop : ContDiffOn ℝ 1
    (fun y => A.inverse (y-0)) (closure (affineImage A 0 (interior X.U)))) hi).div_const A.det
  exact (X.linearGradient hA 0).target_expansion (hA.affine_density X.domain_density 0)
    rfl hp (hd.differentiableOn one_ne_zero) (hA.affine_regular X.boundary_reg 0)

namespace Gradient
variable {X} (P : X.Gradient) {b : E}

omit [Nontrivial E] in
theorem affine_push_eq (hA : PositiveMap A) (he : EqOn P.T (fun x => A x+b) X.U) :
    X.law.map P.T = SinkhornBoundary.law volume (affineImage A b (interior X.U))
      (affineDensity A b X.f) := by
  have ht : P.T =ᵐ[X.law] (fun x => A x+b) := by
    rw [← X.push_val,EventuallyEq,(MeasurableEmbedding.subtype_coe X.compact.measurableSet).ae_map_iff]
    exact ae_of_all _ fun x => he x.property
  rw [Measure.map_congr ht,X.law_eq,hA.affine_push X.domain_density]

theorem affine_cross_agreement (hR : PositiveMap R)
    (he : EqOn P.T (fun x => R (R x)+b) X.U) :
    P.metricPerimeter = X.affineP R ∧ P.hessianTerm = X.affineB R := by
  have ho : P.T '' interior X.U = affineImage (R.comp R) b (interior X.U) :=
    (he.mono interior_subset).image_eq
  have hp := P.affine_push_eq hR.square_pos (b := b) he
  have ht := P.cross_expansion (hR.square_pos.affine_density X.domain_density b) ho hp
  simp_rw [hR.affine_value X.domain_density b] at ht
  obtain ⟨h₁,h₂⟩ := unique_coefficients ht (X.affine_self_expansion hR)
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  exact ⟨mul_left_cancel₀ (by positivity : 2*C ≠ 0) h₁,h₂⟩

/-- The two geometric coefficients are exactly the affine differences
of P and B on the three linearly transformed supports. -/
theorem affine_agreement (hA : PositiveMap A) (he : EqOn P.T (fun x => A x+b) X.U) :
    ∃ R : E →L[ℝ] E, PositiveMap R ∧ R.comp R = A ∧
      surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T) =
        2*C * subtract (X.affineP R) (perimeter (interior X.U) X.f) (X.affineP A) ∧
      P.coefficient = subtract (X.affineB R) (euclideanTerm (interior X.U) X.f) (X.affineB A) := by
  obtain ⟨R,hR,hr,hd⟩ := affine_subtraction hA X.domain_density b
  refine ⟨R,hR,hr,?_⟩
  have ht := subtract_limits (D := fun ε => euclideanBias ε
    (SinkhornBoundary.law volume (interior X.U) X.f)
    ((SinkhornBoundary.law volume (interior X.U) X.f).map (fun x => A x+b))) hd
    (X.affine_self_expansion hR) X.self_expansion (X.affine_self_expansion hA)
  have hs := P.intrinsic_expansion (P.affine_push_eq hA he)
  rw [X.law_eq,← hA.affine_push X.domain_density b] at hs
  obtain ⟨h₁,h₂⟩ := epsilon_unique hs ht
  refine ⟨h₁.trans ?_,h₂⟩
  unfold subtract
  ring

end Gradient
end NonAffineSinkhorn.Body
