module

public import Formalization.NonAffineSinkhorn.Connection

/-! The metric unit normal and mean curvature. The extension has squared
length `1 - (F/D)^2`; hence its first variation in the normal direction
does not contribute to the trace at the boundary. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Slice Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} {x : E}

namespace DepthData
variable (Z : X.DepthData)

def normal (x : E) := -(Z.D x)⁻¹ • Z.J x
def mean (ω : E → ℝ) (x : E) :=
  X.divOn Z.normal x + fderivWithin ℝ ω X.U x (Z.normal x)

omit [FiniteDimensional ℝ E] in
theorem normal_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 Z.normal x :=
  (((Z.smooth _ hx).inv (Z.pos _ hx).ne').neg).smul (Z.field _ hx)

omit [FiniteDimensional ℝ E] in
theorem field_normal (hx : x ∈ X.U) : Z.J x = -Z.D x • Z.normal x := by
  rw [normal,smul_smul,neg_mul_neg,mul_inv_cancel₀ (Z.pos _ hx).ne',one_smul]

theorem div_normal (hx : x ∈ X.U) :
    trOp (fderiv ℝ Z.J x) =
      -Z.D x * X.divOn Z.normal x - fderiv ℝ Z.D x (Z.normal x) := by
  have hi := X.unique_on x hx
  have hj := (Z.field x hx).differentiableAt one_ne_zero
  have hn := (Z.normal_at hx).differentiableAt one_ne_zero
  have hd := (Z.smooth x hx).differentiableAt one_ne_zero
  have he : EqOn Z.J ((-Z.D) • Z.normal) X.U := fun _ hy => Z.field_normal hy
  rw [← hj.fderivWithin hi,fderivWithin_congr' he hx]
  change X.divOn ((-Z.D) • Z.normal) x = _
  rw [X.div_smul hx hd.neg.differentiableWithinAt hn.differentiableWithinAt,
    hd.neg.fderivWithin hi,hd.hasFDerivAt.neg.fderiv,Pi.neg_apply,neg_apply,sub_eq_add_neg]

theorem normal_div_density (hx : x ∈ X.U) :
    X.divOn (X.f • Z.J) x =
      -Z.D x * (fderivWithin ℝ X.f X.U x (Z.normal x) + X.f x * X.divOn Z.normal x) -
        X.f x * fderiv ℝ Z.D x (Z.normal x) := by
  have hj := (Z.field x hx).differentiableAt one_ne_zero
  rw [X.div_smul hx (X.density.differentiableOn one_ne_zero _ hx) hj.differentiableWithinAt,
    divOn,hj.fderivWithin (X.unique_on _ hx),Z.div_normal hx,Z.field_normal hx,map_smul,smul_eq_mul]
  ring

end DepthData

namespace Gradient
variable (P : X.Gradient)

def logVolume (k : ℝ) (x : E) := k*P.logdet x

theorem logVolume_smooth (k : ℝ) : ContDiffOn ℝ 1 (P.logVolume k) X.U :=
  contDiffOn_const.mul P.log_smooth

theorem logVolume_deriv (hx : x ∈ X.U) (k : ℝ) (v : E) :
    fderivWithin ℝ (P.logVolume k) X.U x v = k * fderiv ℝ P.logdet x v := by
  have he := ((P.logdet_at hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul k
  change fderivWithin ℝ (k • P.logdet) X.U x v = _
  rw [he.hasFDerivWithinAt.fderivWithin (X.unique_on x hx),smul_apply,smul_eq_mul]

def crossData : X.DepthData where
  D := P.model.speed X.F
  J := P.normalVector
  smooth := fun _ hx => P.defining.speed_at hx
  field := fun _ hx => P.vector_at hx
  pos := fun _ hx => P.defining.speed_pos hx
  norm := fun x hx =>
    (sq_sqrt (sqrt_pos.mp (P.defining.speed_pos hx)).le).trans (P.speed_formula x)

def imageData : X.DepthData where
  D := P.speed
  J := fun z => P.inv z (P.normalVector z)
  smooth := fun _ hx => P.speed_at hx
  field := fun _ hx => (P.inv_at hx).clm_apply (P.vector_at hx)
  pos := fun _ hx => P.speed_pos hx
  norm := by
    intro x hx
    rw [P.speed_sq,← P.vector_pair hx,P.inverse_right hx,real_inner_self_eq_norm_sq]

def covariant (Z : X.DepthData) (k : ℝ) (x : E) :=
  fderiv ℝ Z.J x + P.connection k x (Z.J x)

theorem covariant_trace (Z : X.DepthData) (hx : x ∈ X.U) (k : ℝ) :
    trOp (P.covariant Z k x) =
      -Z.D x * Z.mean (P.logVolume k) x - fderiv ℝ Z.D x (Z.normal x) := by
  rw [covariant,map_add,P.connection_trace hx,Z.div_normal hx,Z.field_normal hx,
    map_smul,smul_eq_mul,DepthData.mean,P.logVolume_deriv hx]
  ring

theorem trace_shape {Z : X.DepthData} (hx : x ∈ X.U) (k : ℝ)
    {S V : E →L[ℝ] E} (hi : ∀ u, V (S u) = u) {n : E} (hn : ‖n‖ = 1)
    {Q : Quad E} (hN : Z.normal x = V n)
    (hl : fderiv ℝ Z.D x (V n)/Z.D x = 2*Q n n)
    (he : ∀ u, ⟪u,S (P.covariant Z k x (V u))⟫ = -2*Z.D x*Q u u) :
    Z.mean (P.logVolume k) x = 2*tangentTrace n Q ∧
    fderiv ℝ Z.D x (Z.normal x) = 2*Z.D x*Q n n := by
  have hd := Z.pos _ hx
  have hq : fderiv ℝ Z.D x (Z.normal x) = 2*Z.D x*Q n n := by
    rw [hN,(div_eq_iff hd.ne').mp hl]
    ring
  have hm := metric_trace hi hn (Z.D x) Q he
  rw [P.covariant_trace Z hx,hq] at hm
  refine ⟨?_,hq⟩
  apply mul_left_cancel₀ hd.ne'
  linarith only [hm]

section Cross
variable (p : Frame P.model)

theorem cross_normal (hx : x ∈ X.U \ interior X.U) :
    P.crossData.normal x = (p.A x).symm (p.outer X.F x) := by
  change -(P.model.speed X.F x)⁻¹ • P.normalVector x = _
  rw [P.cross_vector p hx,smul_smul,neg_mul_neg,inv_mul_cancel₀
    (P.defining.speed_pos hx.1).ne',one_smul]

theorem cross_covariant (hx : x ∈ X.U \ interior X.U) (u : E) :
    ⟪u,p.A x (P.covariant P.crossData (1/2) x ((p.A x).symm u))⟫ =
      -2*P.crossData.D x*P.crossForm p x u u := by
  let v := (p.A x).symm u
  let d := P.model.speed X.F x
  have hd : 0 < d := P.defining.speed_pos hx.1
  have hp (w : E) : ⟪u,p.A x w⟫ = ⟪w,fderiv ℝ P.T x v⟫ := by
    rw [real_inner_comm,← show p.B x (fderiv ℝ P.T x v) = u from
      (p.factor x hx.1 v).trans ((p.A x).apply_symm_apply _)]
    exact p.pair x hx.1 w _
  have he (w : E) : ⟪P.inv x w,fderiv ℝ P.T x v⟫ = ⟪v,w⟫ := by
    rw [← (P.positive_map hx.1).inner,P.inverse_right hx.1,real_inner_comm]
  rw [hp,crossForm,shape_apply]
  change ⟪fderiv ℝ P.normalVector x v + (1/2:ℝ) • P.inv x (Hess P.T x (P.normalVector x) v),
    fderiv ℝ P.T x v⟫ = -2*d*((-Hess X.F x v v +
      1/2*⟪P.normalVector x,Hess P.T x v v⟫)/(2*d))
  rw [inner_add_left,real_inner_smul_left,he,P.cubic_sym]
  field_simp
  linarith only [P.vector_deriv hx.1 v v]

theorem cross_trace (hx : x ∈ X.U \ interior X.U) :
    let n := p.outer X.F x
    P.crossData.mean (P.logVolume (1/2)) x = 2*tangentTrace n (P.crossForm p x) ∧
    fderiv ℝ P.crossData.D x (P.crossData.normal x) =
      2*P.crossData.D x*P.crossForm p x n n :=
  P.trace_shape (Z := P.crossData) hx.1 (1/2) (S := (p.A x).toContinuousLinearMap)
    (V := (p.A x).symm.toContinuousLinearMap) (p.A x).symm_apply_apply
    (P.cross_unit p hx) (P.cross_normal p hx) ((linearDepth_apply _ _ _ _).symm.trans
      (P.cross_law p hx _)) (P.cross_covariant p hx)

end Cross

theorem image_field_deriv (hx : x ∈ X.U) (v : E) :
    fderiv ℝ P.T x (P.covariant P.imageData 1 x v) = fderiv ℝ P.normalVector x v := by
  have hi : (fderiv ℝ P.T x).IsInvertible := P.model.invertible hx
  have hd := ((P.smooth.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero x).hasFDerivAt.clm_apply
      ((P.imageData.field _ hx).differentiableAt one_ne_zero).hasFDerivAt
  have he : P.normalVector =ᶠ[𝓝 x] fun y => fderiv ℝ P.T y (P.imageData.J y) := by
    filter_upwards [(P.smooth.continuous_fderiv (by norm_num)).continuousAt
      |>.eventually hi.eventually_nhds] with y hy
    exact (hy.self_apply_inverse _).symm
  rw [he.fderiv_eq,hd.fderiv,covariant,connection,one_smul,add_apply,
    ContinuousLinearMap.comp_apply,map_add,P.inverse_right hx,P.hess_comm x _ v]
  rfl

variable [Nontrivial E]

theorem image_normal (hx : x ∈ X.U \ interior X.U) :
    P.imageData.normal x = P.inv x (P.direction x) := by
  change -(P.speed x)⁻¹ • P.inv x (P.normalVector x) = _
  rw [P.image_vector hx,map_smul,smul_smul,neg_mul_neg,inv_mul_cancel₀ (P.speed_pos hx.1).ne',
    one_smul]

omit [Nontrivial E] in
theorem image_covariant (hx : x ∈ X.U \ interior X.U) (u : E) :
    ⟪u,fderiv ℝ P.T x (P.covariant P.imageData 1 x (P.inv x u))⟫ =
      -2*P.imageData.D x*P.imageForm x u u := by
  let v := P.inv x u
  have hd := P.speed_pos hx.1
  have h := P.vector_deriv hx.1 v v
  rw [show fderiv ℝ P.T x v = u from P.inverse_right hx.1 u] at h
  rw [P.image_field_deriv hx.1,real_inner_comm,imageForm,shape_apply]
  change _ = -2*P.speed x*_
  field_simp
  linarith only [h]

theorem image_trace (hx : x ∈ X.U \ interior X.U) :
    let n := P.direction x
    P.imageData.mean (P.logVolume 1) x = 2*tangentTrace n (P.imageForm x) ∧
    fderiv ℝ P.imageData.D x (P.imageData.normal x) = 2*P.imageData.D x*P.imageForm x n n :=
  P.trace_shape (Z := P.imageData) hx.1 1 (S := fderiv ℝ P.T x) (V := P.inv x) (P.inv_eq hx.1)
    (P.direction_unit x) (P.image_normal hx) ((linearDepth_apply _ _ _ _).symm.trans
      (P.image_law_deriv hx _)) (P.image_covariant hx)

end Gradient
end NonAffineSinkhorn.Body
