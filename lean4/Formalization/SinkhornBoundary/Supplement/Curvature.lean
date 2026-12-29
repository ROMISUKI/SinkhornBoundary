module
public import Formalization.SinkhornBoundary.Supplement.CollarTaylor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The curvature convention is the trace of the derivative of the outer
unit normal on the tangent plane. The full derivative annihilates the
normal and has tangential range. The resulting Jacobian estimate is
uniform on the entire compact frontier. -/
@[expose] public noncomputable section
open Metric Set Filter Topology Module
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

section Determinants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def detShift (A : E →L[ℝ] E) := (ContinuousLinearMap.id ℝ E + A).det

@[simp] theorem detShift_zero : detShift (0 : E →L[ℝ] E) = 1 := by
  rw [detShift,add_zero]
  exact LinearMap.det_id

variable [FiniteDimensional ℝ E]

theorem detShift_reg : ContDiff ℝ 2 (detShift (E := E)) := by
  let b := Module.finBasis ℝ E
  have h : detShift = fun A : E →L[ℝ] E ↦
      (1 + LinearMap.toMatrix b b A.toLinearMap).det := by
    funext A
    change LinearMap.det (LinearMap.id + A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id]
  rw [h]
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  simp only [Matrix.add_apply,LinearMap.toMatrix_apply]
  exact contDiff_const.add (((b.coord (σ i)).toContinuousLinearMap.contDiff).comp
    (contDiff_id.clm_apply contDiff_const))

open Polynomial in
theorem detShift_deriv (A : E →L[ℝ] E) :
    fderiv ℝ detShift 0 A = LinearMap.trace ℝ E A.toLinearMap := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b A.toLinearMap
  let P := (Matrix.det (1 + (X : ℝ[X]) • M.map C)).divX.divX
  have he : (fun t : ℝ ↦ detShift (t • A)) =
      fun t ↦ 1 + M.trace*t + P.eval t * t^2 := by
    funext t
    change LinearMap.det (LinearMap.id+t • A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,map_smul]
    exact Matrix.det_one_add_smul t M
  have hl : HasDerivAt (fun t : ℝ ↦ t • A) A 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const A
  have hg : HasDerivAt (fun t : ℝ ↦ detShift (t • A)) (fderiv ℝ detShift 0 A) 0 :=
    (detShift_reg.differentiable (by norm_num) (0 : E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul M.trace).const_add (1:ℝ)).add
    ((P.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  rw [he] at hg
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simpa [M] using hg.unique hd

theorem detShift_quad :
    ∃ a > 0, ∃ C > (0:ℝ), ∀ A : E →L[ℝ] E, ‖A‖ ≤ a →
      |(|detShift A|) - 1 - LinearMap.trace ℝ E A.toLinearMap| ≤ C*‖A‖^2 := by
  have he : (fun A : E →L[ℝ] E ↦ |detShift A|) =ᶠ[𝓝 0] detShift := by
    filter_upwards [detShift_reg.continuous.continuousAt.eventually (lt_mem_nhds
      (by simp : 0 < detShift (0 : E →L[ℝ] E)))] with A hA
    exact abs_of_pos hA
  have hc := detShift_reg.contDiffAt.congr_of_eventuallyEq he
  obtain ⟨a,ha,C,hC,h⟩ := compact_quad (isCompact_singleton (x := (0 : E →L[ℝ] E)))
    (f := fun A ↦ |detShift A|) (by simpa using hc)
  refine ⟨a,ha,C,hC,fun A hA ↦ ?_⟩
  have hh := h 0 (mem_singleton _) A hA
  rwa [zero_add,detShift_zero,abs_one,he.fderiv_eq,detShift_deriv,Real.norm_eq_abs] at hh
end Determinants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {k : ℕ} {r : ℝ} {p : E}

def curvature (U : Set E) (p : E) := LinearMap.trace ℝ E (shape U p).toLinearMap
def tangent (U : Set E) (p : E) := (innerSL ℝ (outwardNormal U p)).ker

namespace Tube
variable (u : Tube k U r)
include u

theorem shape_range (hp : p ∈ frontier U) (v : E) : shape U p v ∈ tangent U p := by
  change ⟪outwardNormal U p,shape U p v⟫ = 0
  rw [← direction_frontier hp]
  exact dir_perp u.opened u.regular u.ne ((u.normal p (u.near hp)).differentiableAt
    (by exact_mod_cast Nat.ne_of_gt u.order)) v

omit [FiniteDimensional ℝ E] in
theorem shape_normal (hp : p ∈ frontier U) : shape U p (outwardNormal U p) = 0 := by
  have he : direction U ∘ along U p =ᶠ[𝓝 (0:ℝ)] fun _ ↦ outwardNormal U p := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr u.pos) u.pos] with t ht
    rw [Function.comp_apply,direction,Function.comp_apply,(u.inverse _ hp t (abs_lt.mpr ht)).1]
  have hl : HasDerivAt (along U p) (-(outwardNormal U p)) 0 := by
    simpa only [one_smul,zero_sub] using!
      (hasDerivAt_const (0:ℝ) p).sub ((hasDerivAt_id' (0:ℝ)).smul_const (outwardNormal U p))
  have hd := ((u.normal p (u.near hp)).differentiableAt
    (by exact_mod_cast Nat.ne_of_gt u.order)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp [along])
  have h := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  simpa only [map_neg,neg_eq_zero,shape] using h

theorem curvature_tangent (hp : p ∈ frontier U) :
    curvature U p = LinearMap.trace ℝ (tangent U p)
      ((shape U p).toLinearMap.restrict (fun v _ ↦ u.shape_range hp v)) := by
  let L := (shape U p).toLinearMap.codRestrict (tangent U p) (u.shape_range hp)
  exact LinearMap.trace_comp_comm' L (tangent U p).subtype

omit [FiniteDimensional ℝ E] in
theorem shape_continuous : ContinuousOn (shape U) (frontier U) :=
  fun _ hp ↦ (u.shape_cont (u.near hp)).continuousWithinAt

theorem curvature_continuous : ContinuousOn (curvature U) (frontier U) := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  exact L.continuous_of_finiteDimensional.comp_continuousOn u.shape_continuous

theorem jac_quad :
    ∃ a > 0, ∃ C > (0:ℝ), ∀ p ∈ frontier U, ∀ t : ℝ, |t| ≤ a →
      |jac U p t - 1 + t * curvature U p| ≤ C*t^2 := by
  obtain ⟨b,hb,K,hK,h⟩ := detShift_quad (E := E)
  obtain ⟨L,hL⟩ := u.compact.exists_bound_of_continuousOn u.shape_continuous
  let M := |L|+1
  have hm : 0 < M := by unfold M; positivity
  refine ⟨b/M,by positivity,K*M^2,by positivity,fun p hp t ht ↦ ?_⟩
  have hn : ‖(-t) • shape U p‖ ≤ |t| * M := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left ((hL p hp).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)
  have he := (h _ (hn.trans ((le_div_iff₀ hm).mp ht))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hK.le)
  change |(|detShift ((-t) • shape U p)|) - 1 -
    LinearMap.trace ℝ E ((-t) • (shape U p).toLinearMap)| ≤ _ at he
  rw [detShift,neg_smul,← sub_eq_add_neg,map_smul,smul_eq_mul,neg_mul,sub_neg_eq_add,
    mul_pow,sq_abs,mul_comm (t^2),← mul_assoc] at he
  exact he

end Tube
end SinkhornBoundary.Collar
