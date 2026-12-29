module

public import Formalization.NonAffineSinkhorn.NormalFactor

/-! Sign and rigidity for the leading coefficient of the expansion,
with the surface integral written in radial coordinates. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def areaWeight (X : Body E) (u : Dir E) :=
  radius X.identity.model X.o u ^ finrank ℝ E / rate X.identity.model X.F X.o u

theorem areaWeight_pos (X : Body E) (u : Dir E) : 0 < areaWeight X u :=
  div_pos (pow_pos (radius_pos (s := X.identity.model) X.center u) _)
    (X.identity.defining.rate_pos X.center u)

theorem areaWeight_eq (X : Body E) (u : Dir E) :
    areaWeight X u = radius X.identity.model X.o u ^ finrank ℝ E /
      ⟪outwardNormal (interior X.U) (X.identity.edgePt u),X.identity.edgePt u-X.o⟫ := by
  have hx := X.identity.edge_memY u
  let x := X.identity.edgePt u
  have he : rate X.identity.model X.F X.o u =
      ⟪outwardNormal (interior X.U) x,x-X.o⟫ := by
    change fderiv ℝ X.F x (X.o-x) / X.identity.model.speed X.F x = _
    rw [X.self_speed hx,(X.outward hx).normal_eq,chartNormal,inner_neg_left,real_inner_smul_left,
      show x-X.o = -(X.o-x) by abel,inner_neg_right,
      show ⟪chartGradient X.F x,X.o-x⟫ = _ from InnerProductSpace.toDual_symm_apply,
      div_eq_inv_mul]
    ring
  rw [areaWeight,he]

def normalLoss (x : E) := normalDefect (fderiv ℝ P.T x) (outwardNormal (interior X.U) x)

def firstDensity (u : Dir E) :=
  radius P.model X.o u ^ finrank ℝ E * leading P.model X.F X.ext X.o u

def lastDensity (u : Dir E) := radius P.model X.o u ^ finrank ℝ E * P.leadingY u

def signedDensity (u : Dir E) :=
  P.firstDensity u - X.identity.firstDensity u/2 - P.lastDensity u/2

theorem first_cont : Continuous P.firstDensity :=
  ((radius_cont (s := P.model) X.center).pow _).mul
    ((continuous_const.mul (X.ext_cont.comp (edge_cont (s := P.model) X.center))).mul
      (((P.defining.rate_cont X.center).inv₀ fun u =>
        (P.defining.rate_pos X.center u).ne').mul continuous_const))

theorem last_cont : Continuous P.lastDensity :=
  ((radius_cont (s := P.model) X.center).pow _).mul
    ((continuous_const.mul (X.ext_cont.comp (edge_cont (s := P.model) X.center))).mul
      ((P.rateY_cont.inv₀ fun u => (P.rateY_pos u).ne').mul continuous_const))

theorem signed_cont : Continuous P.signedDensity :=
  (P.first_cont.sub (X.identity.first_cont.div_const 2)).sub (P.last_cont.div_const 2)

theorem density_formula (u : Dir E) :
    P.signedDensity u = -C * (areaWeight X u * X.f (P.edgePt u) * P.normalLoss (P.edgePt u)) := by
  let x := P.edgePt u
  have hx := P.edge_memY u
  have hj := P.defining.speed_pos hx.1
  have ht : Trace.zeroth profile = C := by simp [Trace.zeroth,C,logMoment,ν,ray]
  have h : P.rateY u = fderiv ℝ X.F x (X.o-x) / P.speed x := by
    change fderiv ℝ X.F x (X.o-x) / P.model.speed X.F x *
      (P.model.speed X.F x / P.speed x) = _
    rw [div_mul_div_cancel₀ hj.ne']
  let r := radius P.model X.o u ^ finrank ℝ E
  let a := fderiv ℝ X.F x (X.o-x)
  let d := X.identity.model.speed X.F x
  change r*(2*X.ext x*((a/P.model.speed X.F x)⁻¹*Trace.zeroth profile)) -
    r*(2*X.ext x*((a/d)⁻¹*Trace.zeroth profile))/2 -
    r*(2*X.ext x*((P.rateY u)⁻¹*Trace.zeroth profile))/2 =
    -C*(r/(a/d)*X.f x*P.normalLoss x)
  rw [ht,h,X.ext_eq _ hx.1,(P.normal_speeds hx).1,(P.normal_speeds hx).2,
    normalLoss,normalDefect,inv_div,inv_div,inv_div,div_div_eq_mul_div]
  unfold d
  ring

theorem normal_loss (x : E) (hx : x ∈ X.U \ interior X.U) :
    0 ≤ P.normalLoss x ∧ (P.normalLoss x = 0 ↔
      fderiv ℝ P.T x (outwardNormal (interior X.U) x) = outwardNormal (interior X.U) x) := by
  have hn := X.outward hx
  exact ((P.positive_map hx.1).normal_defect (hn.normal_eq.symm ▸ hn.unit)).2

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_signed :
    P.leadingBias = ∫ u, P.signedDensity u ∂(volume : Measure E).toSphere := by
  let σ := (volume : Measure E).toSphere
  have h₁ : Integrable P.firstDensity σ := compact_int P.first_cont
  have h₂ : Integrable X.identity.firstDensity σ := compact_int X.identity.first_cont
  have h₃ : Integrable P.lastDensity σ := compact_int P.last_cont
  unfold signedDensity
  erw [integral_sub (h₁.sub (h₂.div_const 2)) (h₃.div_const 2),
    integral_sub h₁ (h₂.div_const 2),integral_div,integral_div]
  rfl

theorem normal_formula :
    P.leadingBias = -C * ∫ u, areaWeight X u * X.f (P.edgePt u) * P.normalLoss (P.edgePt u)
      ∂(volume : Measure E).toSphere := by
  rw [P.integral_signed,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ P.density_formula)

theorem rigidity :
    P.leadingBias ≤ 0 ∧ (P.leadingBias = 0 ↔ ∀ x ∈ frontier (interior X.U),
      fderiv ℝ P.T x (outwardNormal (interior X.U) x) = outwardNormal (interior X.U) x) := by
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  have h (u : Dir E) : P.signedDensity u ≤ 0 := by
    rw [P.density_formula]
    have hx := P.edge_memY u
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (mul_nonneg (mul_pos (areaWeight_pos X _) (X.positive _ hx.1)).le (P.normal_loss _ hx).1)
  rw [P.integral_signed,X.frontier_int]
  refine ⟨integral_nonpos h,?_⟩
  constructor
  · intro he x hx
    have hn : (fun u => -P.signedDensity u) =ᵐ[(volume : Measure E).toSphere] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun u => neg_nonneg.mpr (h u))
        (compact_int P.signed_cont.neg),integral_neg,he,neg_zero]
    have hv := Measure.eq_of_ae_eq hn P.signed_cont.neg continuous_const
    obtain ⟨u,rfl⟩ := X.edge_onto hx
    have hz : -P.signedDensity u = 0 := congrFun hv u
    rw [neg_eq_zero,P.density_formula] at hz
    exact (P.normal_loss _ hx).2.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hc.ne'))).resolve_left
        (mul_pos (areaWeight_pos X u) (X.positive _ hx.1)).ne')
  intro he
  have hz : P.signedDensity = fun _ => 0 := by
    funext u
    have hx := P.edge_memY u
    rw [P.density_formula,(P.normal_loss _ hx).2.mpr (he _ hx),mul_zero,mul_zero]
  rw [hz,integral_zero]

end NonAffineSinkhorn.Body.Gradient
