module

public import Formalization.NonAffineSinkhorn.Intrinsic
public import Formalization.SinkhornBoundary.Supplement.Curvature

/-! Identify the pulled back mean curvature with the trace of the
derivative of the Euclidean normal on the actual image boundary. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} {x : E} {V : Set E} {r d : ℝ}

/-- A differentiable field which vanishes on a hypersurface has a
rank-at-most-one derivative there, with explicitly known covector. -/
theorem boundary_derivative {R : E → E} {L : E →L[ℝ] E} (w : Tube 1 V r)
    (hx : x ∈ frontier V) (hd : HasFDerivAt R L x) (hz : ∀ y ∈ frontier V, R y = 0) :
    L = (innerSL ℝ (outwardNormal V x)).smulRight (L (outwardNormal V x)) := by
  have hp := ((w.proj _ (w.near hx)).differentiableAt (by simp)).hasFDerivAt
  have hn := ((w.normal _ (w.near hx)).differentiableAt (by simp)).hasFDerivAt
  have he : foot V - depth V • direction V = id := funext (recover w.opened w.regular w.ne)
  have hm := (hp.sub ((w.derivative (w.near hx)).smul hn)).fderiv
  rw [he,fderiv_id,depth_zero hx,zero_smul,zero_add,direction_frontier hx] at hm
  have hd' : HasFDerivAt R L (foot V x) := by rw [foot_eq hx]; exact hd
  have hc := (hd'.comp x hp).fderiv
  rw [show R ∘ foot V = fun _ => 0 from funext fun y => hz _ (nearest w.ne y).1,
    fderiv_const_apply] at hc
  ext v
  have h := congrArg (fun M : E →L[ℝ] E => L (M v)) hm
  have h₀ : L (fderiv ℝ (foot V) x v) = 0 := (DFunLike.congr_fun hc v).symm
  simp only [ContinuousLinearMap.id_apply,sub_apply,ContinuousLinearMap.smulRight_apply,
    neg_apply,map_add,map_smul,h₀,neg_smul,sub_neg_eq_add,zero_add] at h
  exact h

namespace Gradient
variable (P : X.Gradient)

theorem domainMap (ho : P.T '' interior X.U = V) :
    DomainMap (interior X.U) V P.T (fderiv ℝ P.T) P.ellipticity := by
  obtain ⟨L,B,m⟩ := P.gradient_map
  exact Collar.gradient_map m isOpen_interior (X.compact.isBounded.subset interior_subset)
    ⟨_,X.center⟩ ho

theorem traces_inverse (hx : x ∈ X.U) :
    trOp ((fderiv ℝ P.normalVector x).comp (P.inv x)) =
      -P.speed x * P.imageData.mean (P.logVolume 1) x -
        fderiv ℝ P.speed x (P.imageData.normal x) := by
  have he : (P.inv x).comp (fderiv ℝ P.normalVector x) = P.covariant P.imageData 1 x := by
    ext v
    rw [ContinuousLinearMap.comp_apply,← P.image_field_deriv hx,P.inv_eq hx]
  have ht : trOp ((fderiv ℝ P.normalVector x).comp (P.inv x)) =
      trOp ((P.inv x).comp (fderiv ℝ P.normalVector x)) :=
    LinearMap.trace_comp_comm' (P.inv x).toLinearMap (fderiv ℝ P.normalVector x).toLinearMap
  rw [ht,he,P.covariant_trace _ hx]
  rfl

variable (ho : P.T '' interior X.U = V) (u : Tube 1 (interior X.U) r) (w : Tube 1 V d)
include ho u w

theorem transported_normal (hx : x ∈ frontier (interior X.U)) :
    let n := outwardNormal V (P.T x)
    P.normalVector x = -P.speed x • n ∧ P.imageData.normal x = P.inv x n := by
  intro n
  have hx' := hx
  rw [X.frontier_int] at hx'
  let a := ‖fderiv ℝ P.T x n‖
  let b := outwardNormal (interior X.U) x
  have ht : n = a • P.inv x b := by
    have h := congrArg (P.inv x) ((P.domainMap ho).pullback u w hx)
    rw [P.inv_eq hx'.1,map_smul] at h
    exact h
  have ha : a * ‖P.inv x b‖ = 1 := (P.domainMap ho).stretch_identity u w hx
  have hf : chartGradient X.F x = -(X.identity.model.speed X.F x) • b := by
    have he := X.identity.defining.speed_pos hx'.1
    rw [X.self_speed hx'] at he ⊢
    unfold b
    rw [(X.outward hx').normal_eq,chartNormal,neg_smul,smul_neg,neg_neg,smul_inv_smul₀ he.ne']
  have he : P.normalVector x = -P.speed x • n := by
    rw [P.normal_image hx'.1,hf,map_smul,(P.normal_speeds hx').2,ht,smul_smul]
    change _ = (-( _ * ‖P.inv x b‖) * a) • P.inv x b
    rw [neg_mul,mul_assoc,mul_comm _ a,ha,mul_one]
  refine ⟨he,?_⟩
  change -(P.speed x)⁻¹ • P.inv x (P.normalVector x) = _
  rw [he,map_smul,smul_smul,neg_mul_neg,inv_mul_cancel₀ (P.speed_pos hx'.1).ne',one_smul]

theorem image_curvature (hx : x ∈ frontier (interior X.U)) :
    P.imageData.mean (P.logVolume 1) x = curvature V (P.T x) := by
  let m := P.domainMap ho
  have hy := m.frontier_mem u w hx
  have hx' := hx
  rw [X.frontier_int] at hx'
  let n := outwardNormal V (P.T x)
  let b := outwardNormal (interior X.U) x
  let M := fderiv ℝ P.T x
  let J := P.inv x
  let S := Collar.shape V (P.T x)
  let D := fderiv ℝ P.speed x
  let L := fderiv ℝ P.normalVector x
  let R := P.normalVector + P.speed • (Collar.direction V ∘ P.T)
  let A := L + (P.speed x • S.comp M + D.smulRight n)
  have hd : HasFDerivAt R A x := by
    have ht := ((w.normal _ (w.near hy)).differentiableAt (by simp)).hasFDerivAt.comp x
      (P.smooth.differentiable (by norm_num) x).hasFDerivAt
    have h := ((P.vector_at hx'.1).differentiableAt one_ne_zero).hasFDerivAt.add
      (((P.speed_at hx'.1).differentiableAt one_ne_zero).hasFDerivAt.smul ht)
    rw [comp_apply,direction_frontier hy] at h
    exact h
  have hz (y : E) (h : y ∈ frontier (interior X.U)) : R y = 0 := by
    change P.normalVector y + P.speed y • Collar.direction V (P.T y) = _
    rw [direction_frontier (m.frontier_mem u w h),(P.transported_normal ho u w h).1,
      neg_smul,neg_add_cancel]
  have hf : A = (innerSL ℝ b).smulRight (A b) := boundary_derivative u hx hd hz
  obtain ⟨h₁,h₂⟩ := P.transported_normal ho u w hx
  have hp := P.speed_pos hx'.1
  have ha : ⟪n,A b⟫ = 0 := by
    have he := P.target_speed_deriv hx' b
    rw [h₁,real_inner_smul_right,real_inner_comm] at he
    have hl : D b = -⟪n,L b⟫ := by
      apply mul_left_cancel₀ hp.ne'
      rw [mul_neg,← neg_mul]
      exact he
    have hs : ⟪n,S (M b)⟫ = 0 := w.shape_range hy (M b)
    have hn : ‖n‖ = 1 := (regular_normal w.opened w.regular hy).unit
    simp only [A,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,inner_add_right,real_inner_smul_right,
      hs,real_inner_self_eq_norm_sq,hn,hl]
    ring
  have ht : trOp (A.comp J) = 0 := by
    have he : A.comp J = ((innerSL ℝ b).comp J).smulRight (A b) := by
      ext z
      exact DFunLike.congr_fun hf (J z)
    rw [he,tr_smul,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    have hn : n = ‖M n‖ • J b := by
      have h := congrArg (P.inv x) (m.pullback u w hx)
      rw [P.inv_eq hx'.1,map_smul] at h
      exact h
    have hm : 0 < ‖M n‖ := by
      apply norm_pos_iff.mpr
      intro he'
      have hk : n = 0 := (P.positive_map hx'.1).injective (he'.trans (map_zero _).symm)
      have hunit : ‖n‖ = 1 := (regular_normal w.opened w.regular hy).unit
      simp [hk] at hunit
    rw [hn,real_inner_smul_left] at ha
    change ⟪b,(fderiv ℝ P.T x).inverse (A b)⟫ = 0
    rw [← (P.positive_map hx'.1).inverse.inner]
    exact (mul_eq_zero.mp ha).resolve_left hm.ne'
  have hc : A.comp J = L.comp J + (P.speed x • S + (D.comp J).smulRight n) := by
    ext z
    simp only [A,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,show M (J z) = z from P.inverse_right hx'.1 z]
  rw [hc,map_add,map_add,map_smul,smul_eq_mul,tr_smul,ContinuousLinearMap.comp_apply,
    P.traces_inverse hx'.1,h₂] at ht
  change -P.speed x * _ - D (J n) + (P.speed x * curvature V (P.T x) + D (J n)) = 0 at ht
  apply mul_left_cancel₀ hp.ne'
  linarith only [ht]

end Gradient
end NonAffineSinkhorn.Body
