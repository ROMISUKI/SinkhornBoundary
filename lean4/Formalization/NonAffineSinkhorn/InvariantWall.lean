module

public import Formalization.NonAffineSinkhorn.NormalTrace

/-! Evaluation of a wall after cancellation of the normal depth correction
and integration by parts on the boundary. `ω` is log volume density.
Every density in the final expression is relative to the indicated metric. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} {x : E} {ω : E → ℝ}

def relativeDensity (X : Body E) (ω : E → ℝ) (x : E) := X.f x * exp (-ω x)

omit [FiniteDimensional ℝ E] in
theorem relative_smooth (hω : ContDiffOn ℝ 1 ω X.U) :
    ContDiffOn ℝ 1 (X.relativeDensity ω) X.U :=
  X.density.mul hω.neg.exp

omit [FiniteDimensional ℝ E] in
theorem relative_deriv (hω : ContDiffOn ℝ 1 ω X.U) (hx : x ∈ X.U) (v : E) :
    exp (ω x) * fderivWithin ℝ (X.relativeDensity ω) X.U x v =
      fderivWithin ℝ X.f X.U x v - X.f x * fderivWithin ℝ ω X.U x v := by
  have hf := (X.density.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hd := (hω.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  unfold relativeDensity
  erw [(hf.mul hd.neg.exp).fderivWithin (X.unique_on _ hx)]
  simp only [add_apply,smul_apply,neg_apply,smul_eq_mul,Pi.neg_apply,exp_neg]
  field_simp
  ring

namespace DepthData
variable (Z : X.DepthData)

def boundaryDensity (ω : E → ℝ) (x : E) :=
  -2*C₁ * fderivWithin ℝ (X.relativeDensity ω) X.U x (Z.normal x) +
    (1/8 - 2*C₁) * Z.mean ω x * X.relativeDensity ω x

def areaRatio (ω : E → ℝ) (x : E) :=
  Z.D x / X.identity.model.speed X.F x * exp (ω x)

theorem density_cont (hω : ContDiffOn ℝ 1 ω X.U) :
    ContinuousOn (Z.boundaryDensity ω) X.U := by
  have hn : ContDiffOn ℝ 1 Z.normal X.U := fun _ hx => (Z.normal_at hx).contDiffWithinAt
  have hr := relative_smooth hω
  have hm : ContinuousOn (Z.mean ω) X.U := (X.div_cont hn).add
    ((hω.continuousOn_fderivWithin X.unique_on le_rfl).clm_apply hn.continuousOn)
  exact (continuousOn_const.mul
    ((hr.continuousOn_fderivWithin X.unique_on le_rfl).clm_apply hn.continuousOn)).add
      ((continuousOn_const.mul hm).mul hr.continuousOn)

theorem area_continuous (hω : ContDiffOn ℝ 1 ω X.U) :
    ContinuousOn (Z.areaRatio ω) X.U := by
  have hd : ContinuousOn Z.D X.U := fun _ hx => (Z.smooth _ hx).continuousAt.continuousWithinAt
  exact (hd.div X.identity.defining.speed_smooth.continuousOn
    (fun _ hx => (X.identity.defining.speed_pos hx).ne')).mul hω.continuousOn.rexp

omit [FiniteDimensional ℝ E] in
theorem density_calc (hω : ContDiffOn ℝ 1 ω X.U) (hx : x ∈ X.U) :
    exp (ω x) * Z.boundaryDensity ω x =
      -2*C₁ * (fderivWithin ℝ X.f X.U x (Z.normal x) + X.f x * X.divOn Z.normal x) +
        Z.mean ω x * X.f x / 8 := by
  have he := relative_deriv hω hx (Z.normal x)
  have hf : exp (ω x) * X.relativeDensity ω x = X.f x := by
    rw [relativeDensity,mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
  unfold boundaryDensity
  rw [mul_add,mul_left_comm _ (-2*C₁),he,mul_left_comm _ ((1/8-2*C₁)*_),hf,mean]
  ring

def residual (x : E) := X.divOn Z.tangentField x / X.levelRate x

theorem wall_point [Nontrivial E] (hω : ContDiffOn ℝ 1 ω X.U)
    (hx : x ∈ X.U \ interior X.U) {H q : ℝ}
    (hH : Z.mean ω x = H) (hq : fderiv ℝ Z.D x (Z.normal x) = 2*Z.D x*q) :
    wall (Z.rateAt x) (Z.accelAt x) (X.f x) (jacAt X x) H q =
      2*C₁ * Z.residual x +
        Z.D x / X.levelRate x * (exp (ω x) * Z.boundaryDensity ω x) := by
  rw [Cone.wall,Z.volume_jet hx,Z.normal_div_density hx.1,hq,Z.density_calc hω hx.1,hH,
    rateAt,residual,div_div_eq_mul_div]
  ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def boundary (ω : E → ℝ) :=
  ∫ x, Z.areaRatio ω x * Z.boundaryDensity ω x ∂Collar.area (interior X.U)

theorem boundary_integral (hω : ContDiffOn ℝ 1 ω X.U) {W : Dir E → ℝ}
    (hw : ∀ u, W u = 2*C₁ * Z.residual (X.tip u) +
      Z.D (X.tip u) / X.levelRate (X.tip u) * (exp (ω (X.tip u)) * Z.boundaryDensity ω (X.tip u))) :
    surface X.identity.model X.o W = Z.boundary ω := by
  let σ := (volume : Measure E).toSphere
  let R := fun u => radius X.identity.model X.o u ^ finrank ℝ E
  let A := fun u => R u * Z.residual (X.tip u)
  let B := fun u => Gradient.areaWeight X u *
    (Z.areaRatio ω (X.tip u) * Z.boundaryDensity ω (X.tip u))
  have hc : Continuous X.tip := edge_cont (s := X.identity.model) X.center
  have hm : ∀ u, X.tip u ∈ X.U := fun u => (X.tip_mem u).1
  have hi : Integrable A σ := compact_int <|
    ((radius_cont (s := X.identity.model) X.center).pow _).mul
      (((X.div_cont Z.tangent_smooth).comp_continuous hc hm).div
        (X.rate_smooth.continuous.comp hc) (fun u => (X.level_pos (X.tip_mem u)).ne'))
  have hj : Integrable B σ := compact_int <| X.area_cont.mul
    (((Z.area_continuous hω).comp_continuous hc hm).mul ((Z.density_cont hω).comp_continuous hc hm))
  have ha : (∫ u, A u ∂σ) = 0 := X.level_divergence Z.tangent_smooth (fun _ => Z.tangent)
  have hb : (∫ u, B u ∂σ) = Z.boundary ω :=
    (X.area_integral (fun x => Z.areaRatio ω x * Z.boundaryDensity ω x)).symm
  have he (u : Dir E) : R u * W u = 2*C₁ * A u + B u := by
    have hd := X.identity.defining.speed_pos (X.tip_mem u).1
    rw [hw]
    change _ = 2*C₁ * (R u * Z.residual (X.tip u)) +
      R u/(X.levelRate (X.tip u)/X.identity.model.speed X.F (X.tip u)) *
        (Z.areaRatio ω (X.tip u)*Z.boundaryDensity ω (X.tip u))
    rw [areaRatio,div_div_eq_mul_div]
    field_simp
  change (∫ u, R u*W u ∂σ) = _
  simp_rw [he]
  rw [integral_add (hi.const_mul _) hj,integral_const_mul,ha,hb,mul_zero,zero_add]

end DepthData
end NonAffineSinkhorn.Body
