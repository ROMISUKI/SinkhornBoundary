module

public import Formalization.NonAffineSinkhorn.LevelDivergence
public import Formalization.NonAffineSinkhorn.Area

/-! Changing the transverse velocity in a differentiated volume element.
The radial velocity is replaced by the metric gradient of the defining
function. A regularized reciprocal is used only away from the boundary. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (X : Body E) {x : E}

structure DepthData (X : Body E) where
  D : E → ℝ
  J : E → E
  smooth : ∀ x ∈ X.U, ContDiffAt ℝ 1 D x
  field : ∀ x ∈ X.U, ContDiffAt ℝ 1 J x
  pos : ∀ x ∈ X.U, 0 < D x
  norm : ∀ x ∈ X.U, D x ^ 2 = X.F x ^ 2 + fderiv ℝ X.F x (J x)

omit [FiniteDimensional ℝ E] in
theorem rate_smooth : ContDiff ℝ 1 X.levelRate :=
  (X.smooth.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const.sub contDiff_id)

omit [FiniteDimensional ℝ E] in
theorem rate_diff (x v : E) :
    fderiv ℝ X.levelRate x v = Hess X.F x v (X.inward x) - fderiv ℝ X.F x v := by
  have he : HasFDerivAt X.inward (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_sub X.o
  have hd := ((X.smooth.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero x).hasFDerivAt.clm_apply he
  unfold levelRate
  rw [hd.fderiv]
  simp [Hess,sub_eq_add_neg,add_comm]

def regulator (x : E) := X.levelRate x / (X.levelRate x ^ 2 + X.F x ^ 2)

theorem reg_smooth (hx : x ∈ X.U) : ContDiffAt ℝ 1 X.regulator x := by
  have h : 0 < X.levelRate x ^ 2 + X.F x ^ 2 := by
    by_cases hi : x ∈ interior X.U
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (X.inside _ hi) _)
    exact add_pos_of_pos_of_nonneg (pow_pos (X.level_pos ⟨hx,hi⟩) _)
      (sq_nonneg _)
  exact X.rate_smooth.contDiffAt.div ((X.rate_smooth.contDiffAt.pow 2).add
    ((X.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.pow 2)) h.ne'

theorem reg_value (hx : x ∈ X.U \ interior X.U) : X.regulator x = (X.levelRate x)⁻¹ := by
  have h := X.level_pos hx
  rw [regulator,X.zero _ hx.1 hx.2]
  field_simp
  ring

theorem reg_diff (hx : x ∈ X.U \ interior X.U) (v : E) :
    fderiv ℝ X.regulator x v = - fderiv ℝ X.levelRate x v / X.levelRate x ^ 2 := by
  have h := X.level_pos hx
  have hd : HasDerivAt (fun t : ℝ => X.levelRate (x+t • v)) (fderiv ℝ X.levelRate x v) 0 :=
    (X.rate_smooth.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have hf : HasDerivAt (fun t : ℝ => X.F (x+t • v)) (fderiv ℝ X.F x v) 0 :=
    (X.smooth.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
  have hr : HasDerivAt (fun t : ℝ => X.regulator (x+t • v)) (fderiv ℝ X.regulator x v) 0 :=
    ((X.reg_smooth hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have he := hr.unique (hd.div ((hd.pow 2).add (hf.pow 2)) (by simp; positivity))
  rw [he]
  simp only [zero_smul,add_zero,X.zero _ hx.1 hx.2,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
  field_simp
  ring

namespace DepthData
variable {X} (Z : X.DepthData)

def lift (x : E) := (Z.D x^2-X.F x^2)*X.regulator x
def cut (X : Body E) (x : E) := X.levelRate x*X.regulator x
def changeField := Z.lift • X.inward - cut X • Z.J
def tangentField := X.f • Z.changeField

theorem lift_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 Z.lift x :=
  (((Z.smooth _ hx).pow 2).sub
    ((X.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.pow 2)).mul (X.reg_smooth hx)

theorem cut_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 (cut X) x :=
  X.rate_smooth.contDiffAt.mul (X.reg_smooth hx)

theorem change_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 Z.changeField x :=
  ((Z.lift_at hx).smul (contDiffAt_const.sub contDiffAt_id)).sub
    ((cut_at hx).smul (Z.field _ hx))

theorem tangent_smooth : ContDiffOn ℝ 1 Z.tangentField X.U :=
  X.density.smul (fun _ hx => (Z.change_at hx).contDiffWithinAt)

omit [FiniteDimensional ℝ E] in
theorem tangent (hx : x ∈ X.U) : fderiv ℝ X.F x (Z.tangentField x) = 0 := by
  change fderiv ℝ X.F x (X.f x • (Z.lift x • X.inward x - cut X x • Z.J x)) = 0
  simp only [map_sub,map_smul,smul_eq_mul,lift,cut,Z.norm x hx,levelRate]
  ring

theorem lift_value (hx : x ∈ X.U \ interior X.U) : Z.lift x = Z.D x^2 / X.levelRate x := by
  simp [lift,X.zero _ hx.1 hx.2,X.reg_value hx,div_eq_mul_inv]

theorem cut_value (hx : x ∈ X.U \ interior X.U) : cut X x = 1 := by
  rw [cut,X.reg_value hx,mul_inv_cancel₀ (X.level_pos hx).ne']

theorem cut_diff (hx : x ∈ X.U \ interior X.U) (v : E) : fderiv ℝ (cut X) x v = 0 := by
  have h := X.level_pos hx
  unfold cut
  rw [fderiv_fun_mul (X.rate_smooth.differentiable one_ne_zero _)
    ((X.reg_smooth hx.1).differentiableAt one_ne_zero)]
  simp only [add_apply,smul_apply,smul_eq_mul,
    X.reg_value hx,X.reg_diff hx]
  field_simp
  ring

theorem lift_diff (hx : x ∈ X.U \ interior X.U) (v : E) :
    fderiv ℝ Z.lift x v = 2*Z.D x * fderiv ℝ Z.D x v / X.levelRate x -
      Z.D x^2 * fderiv ℝ X.levelRate x v / X.levelRate x^2 := by
  have hd := ((Z.smooth _ hx.1).differentiableAt one_ne_zero).hasFDerivAt
  have hf := (X.smooth.differentiable (by norm_num) x).hasFDerivAt
  have hr := ((X.reg_smooth hx.1).differentiableAt one_ne_zero).hasFDerivAt
  unfold lift
  erw [(((hd.pow 2).sub (hf.pow 2)).mul hr).fderiv]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,X.reg_value hx,X.reg_diff hx,
    X.zero _ hx.1 hx.2,Pi.sub_apply,Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem change_div (hx : x ∈ X.U \ interior X.U) :
    X.divOn Z.changeField x = Z.lift x * (-(finrank ℝ E:ℝ)) + fderiv ℝ Z.lift x (X.inward x) -
      X.divOn Z.J x := by
  have hd := (Z.lift_at hx.1).differentiableAt one_ne_zero
  have hc := (cut_at hx.1).differentiableAt one_ne_zero
  have hj := (Z.field _ hx.1).differentiableAt one_ne_zero
  have hi : HasFDerivAt X.inward (-ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_sub X.o
  have hv := hi.differentiableAt.differentiableWithinAt (s := X.U)
  have he : X.divOn X.inward x = -(finrank ℝ E:ℝ) := by
    rw [divOn,hi.hasFDerivWithinAt.fderivWithin (X.unique_on _ hx.1),map_neg,tr_identity]
  rw [changeField,X.div_sub hx.1 (hd.differentiableWithinAt.smul hv)
    (hc.differentiableWithinAt.smul hj.differentiableWithinAt),
    X.div_smul hx.1 hd.differentiableWithinAt hv,
    X.div_smul hx.1 hc.differentiableWithinAt hj.differentiableWithinAt,he,
    hd.fderivWithin (X.unique_on _ hx.1),hc.fderivWithin (X.unique_on _ hx.1),
    cut_value hx,cut_diff hx,one_mul,add_zero]

def rateAt (x : E) := X.levelRate x / Z.D x
def accelAt (x : E) :=
  (1/2 * Hess X.F x (X.inward x) (X.inward x) - Z.rateAt x *
    fderiv ℝ Z.D x (X.inward x))/Z.D x
def jacAt (X : Body E) (x : E) := fderivWithin ℝ X.f X.U x (X.inward x) -
    ((finrank ℝ E-1:ℕ):ℝ)*X.f x

set_option maxHeartbeats 800000 in
theorem volume_jet [Nontrivial E] (hx : x ∈ X.U \ interior X.U) :
    jacAt X x / Z.rateAt x^2 - 2*X.f x*Z.accelAt x / Z.rateAt x^3 =
      (X.divOn Z.tangentField x + X.divOn (X.f • Z.J) x) / X.levelRate x := by
  have hl := X.level_pos hx
  have hd := Z.pos _ hx.1
  have hf := X.density.differentiableOn one_ne_zero x hx.1
  have hc := (Z.change_at hx.1).differentiableAt one_ne_zero
  have hj := (Z.field _ hx.1).differentiableAt one_ne_zero
  rw [tangentField,X.div_smul hx.1 hf hc.differentiableWithinAt,
    X.div_smul hx.1 hf hj.differentiableWithinAt,Z.change_div hx]
  rw [show Z.changeField x = Z.lift x • X.inward x - cut X x • Z.J x from rfl]
  simp only [map_sub,map_smul,smul_eq_mul,
    cut_value hx,Z.lift_value hx,Z.lift_diff hx,X.rate_diff,accelAt,rateAt,jacAt,
    Nat.cast_sub (show 1 ≤ finrank ℝ E from finrank_pos),Nat.cast_one]
  rw [show fderiv ℝ X.F x (X.inward x) = X.levelRate x from rfl]
  field_simp
  ring

end DepthData
end NonAffineSinkhorn.Body
