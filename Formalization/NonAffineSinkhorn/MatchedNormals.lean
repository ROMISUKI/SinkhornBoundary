module

public import Formalization.NonAffineSinkhorn.Expansion

/-! When DT fixes the source normal, the three speeds agree at the wall.
The second difference of their squares is the squared length of a field
vanishing there. This also cancels the normal derivatives of the speeds. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Collar Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Body E} (P : X.Gradient) {x : E}

def Matched := ∀ x ∈ frontier (interior X.U),
  fderiv ℝ P.T x (outwardNormal (interior X.U) x) = outwardNormal (interior X.U) x

theorem self_vector (hx : x ∈ X.U) : X.identity.normalVector x = chartGradient X.F x := by
  rw [X.identity.normal_image hx]
  simpa [identity] using X.identity.inv_eq hx (chartGradient X.F x)

theorem matched_data (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    let n := outwardNormal (interior X.U) x
    let d := X.identity.crossData.D x
    P.crossData.D x = d ∧ P.imageData.D x = d ∧
    X.identity.crossData.J x = -d • n ∧ P.crossData.J x = -d • n ∧ P.imageData.J x = -d • n := by
  intro n d
  have hm : fderiv ℝ P.T x n = n := h _ (X.frontier_int.symm ▸ hx)
  have hn : ‖n‖ = 1 := (regular_normal isOpen_interior X.boundary_reg (X.frontier_int.symm ▸ hx)).unit
  have hi : P.inv x n = n := (congrArg (P.inv x) hm.symm).trans (P.inv_eq hx.1 n)
  have hs := P.normal_speeds hx
  change (fderiv ℝ P.T x).inverse n = n at hi
  dsimp only [normalScale] at hs
  unfold n at hi hn
  rw [hi,real_inner_self_eq_norm_sq,hn,one_pow,sqrt_one,mul_one] at hs
  have hg : chartGradient X.F x = -d • n := by
    have hd := X.identity.defining.speed_pos hx.1
    change _ = -(X.identity.model.speed X.F x) • outwardNormal (interior X.U) x
    rw [X.self_speed hx] at hd ⊢
    rw [(X.outward hx).normal_eq,chartNormal,neg_smul,smul_neg,neg_neg,smul_inv_smul₀ hd.ne']
  have hj : P.normalVector x = -d • n := by
    rw [P.normal_image hx.1,hg,map_smul]
    exact congrArg ((-d) • ·) hi
  refine ⟨hs.1,hs.2,(self_vector hx.1).trans hg,hj,?_⟩
  change P.inv x (P.normalVector x) = _
  rw [hj,map_smul]
  exact congrArg ((-d) • ·) hi

theorem matched_normals (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    let n := outwardNormal (interior X.U) x
    X.identity.crossData.normal x = n ∧ P.crossData.normal x = n ∧ P.imageData.normal x = n := by
  intro n
  obtain ⟨hc,ht,h₀,h₁,h₂⟩ := P.matched_data h hx
  have hd := X.identity.crossData.pos x hx.1
  simp only [DepthData.normal,h₀,h₁,h₂,hc,ht,smul_smul,neg_mul_neg,inv_mul_cancel₀ hd.ne',
    one_smul,n,and_self]

def secondField := (X.identity.crossData.J + P.imageData.J) - (P.crossData.J + P.crossData.J)
def delta := P.crossData.J - X.identity.crossData.J

theorem field_square (hx : x ∈ X.U) : fderiv ℝ X.F x (P.secondField x) = ‖P.delta x‖^2 := by
  let u := chartGradient X.F x
  let v := P.normalVector x
  have h₀ (z : E) : fderiv ℝ X.F x z = ⟪u,z⟫ := InnerProductSpace.toDual_symm_apply.symm
  have h₁ : fderiv ℝ X.F x (P.inv x v) = ‖v‖^2 := by
    rw [← P.vector_pair hx,P.inverse_right hx]
    exact real_inner_self_eq_norm_sq _
  change fderiv ℝ X.F x (X.identity.normalVector x + P.inv x v - (v+v)) =
    ‖v-X.identity.normalVector x‖^2
  rw [self_vector hx,map_sub,map_add,map_add,h₁,h₀,h₀,norm_sub_sq_real,real_inner_comm v]
  change ⟪u,u⟫ + ‖v‖^2 - (⟪v,u⟫ + ⟪v,u⟫) = ‖v‖^2 - 2*⟪v,u⟫ + ‖u‖^2
  rw [real_inner_self_eq_norm_sq]
  ring

theorem speed_square (hx : x ∈ X.U) :
    X.identity.crossData.D x ^ 2 + P.imageData.D x ^ 2 -
      (P.crossData.D x ^ 2 + P.crossData.D x ^ 2) = ‖P.delta x‖^2 := by
  rw [← P.field_square hx,X.identity.crossData.norm _ hx,P.imageData.norm _ hx,
    P.crossData.norm _ hx,secondField,Pi.sub_apply,Pi.add_apply,Pi.add_apply,map_sub,map_add,
    map_add]
  ring

theorem delta_deriv (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    HasFDerivAt (fun y => ‖P.delta y‖^2) (0 : E →L[ℝ] ℝ) x := by
  obtain ⟨_,_,h₀,h₁,_⟩ := P.matched_data h hx
  have hz : P.delta x = 0 := by rw [delta,Pi.sub_apply,h₀,h₁,sub_self]
  have hd : DifferentiableAt ℝ P.delta x :=
    ((P.crossData.field x hx.1).differentiableAt one_ne_zero).sub
      ((X.identity.crossData.field x hx.1).differentiableAt one_ne_zero)
  have he := (hasStrictFDerivAt_norm_sq (P.delta x)).hasFDerivAt.comp x hd.hasFDerivAt
  simpa only [hz,map_zero,smul_zero,ContinuousLinearMap.zero_comp,comp_def] using he

theorem matched_speed_deriv (h : P.Matched) (hx : x ∈ X.U \ interior X.U) (v : E) :
    fderiv ℝ X.identity.crossData.D x v + fderiv ℝ P.imageData.D x v =
      2 * fderiv ℝ P.crossData.D x v := by
  have hd (Z : X.DepthData) := (((Z.smooth _ hx.1).differentiableAt one_ne_zero).hasFDerivAt.pow 2)
  have he := ((hd X.identity.crossData).add (hd P.imageData)).sub ((hd P.crossData).add
    (hd P.crossData))
  have hu := (X.unique_on _ hx.1).eq he.hasFDerivWithinAt
    ((P.delta_deriv h hx).hasFDerivWithinAt.congr' (fun _ => P.speed_square) hx.1)
  have hv := DFunLike.congr_fun hu v
  obtain ⟨h₁,h₂,_⟩ := P.matched_data h hx
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,zero_apply,h₁,h₂,Nat.reduceSub,
    pow_one,nsmul_eq_mul,Nat.cast_ofNat] at hv
  apply mul_left_cancel₀ (X.identity.crossData.pos _ hx.1).ne'
  linarith only [hv]

theorem matched_field_trace [Nontrivial E] (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    trOp (fderiv ℝ X.identity.crossData.J x) + trOp (fderiv ℝ P.imageData.J x) =
      2 * trOp (fderiv ℝ P.crossData.J x) := by
  obtain ⟨_,w⟩ := X.tube
  let n := outwardNormal (interior X.U) x
  have hz (y : E) (hy : y ∈ frontier (interior X.U)) : P.secondField y = 0 := by
    rw [X.frontier_int] at hy
    obtain ⟨_,_,h₀,h₁,h₂⟩ := P.matched_data h hy
    rw [secondField,Pi.sub_apply,Pi.add_apply,Pi.add_apply,h₀,h₁,h₂,sub_self]
  have hd (Z : X.DepthData) := ((Z.field _ hx.1).differentiableAt one_ne_zero).hasFDerivAt
  let L := fderiv ℝ X.identity.crossData.J x + fderiv ℝ P.imageData.J x -
    (fderiv ℝ P.crossData.J x + fderiv ℝ P.crossData.J x)
  have hl : HasFDerivAt P.secondField L x :=
    ((hd X.identity.crossData).add (hd P.imageData)).sub ((hd P.crossData).add (hd P.crossData))
  have hf := ((X.smooth.fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero x).hasFDerivAt.clm_apply hl
  have hu := (X.unique_on _ hx.1).eq hf.hasFDerivWithinAt
    ((P.delta_deriv h hx).hasFDerivWithinAt.congr' (fun _ => P.field_square) hx.1)
  have hb : x ∈ frontier (interior X.U) := X.frontier_int.symm ▸ hx
  have hv := DFunLike.congr_fun hu n
  simp only [ContinuousLinearMap.comp_apply,hz x hb,map_zero,add_zero,zero_apply] at hv
  have hn : ⟪n,L n⟫ = 0 := by
    have ha : ⟪X.identity.crossData.J x,L n⟫ = 0 := by
      change ⟪X.identity.normalVector x,L n⟫ = _
      rw [self_vector hx.1,chartGradient,InnerProductSpace.toDual_symm_apply]
      exact hv
    rw [(P.matched_data h hx).2.2.1,real_inner_smul_left] at ha
    exact (mul_eq_zero.mp ha).resolve_left (neg_ne_zero.mpr (X.identity.crossData.pos _ hx.1).ne')
  have ht : trOp L = 0 := by
    rw [boundary_derivative w hb hl hz,tr_smul,innerSL_apply_apply]
    exact hn
  unfold L at ht
  rw [map_sub,map_add,map_add] at ht
  linarith only [ht]

theorem matched_divergence [Nontrivial E] (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    X.divOn X.identity.crossData.normal x + X.divOn P.imageData.normal x =
      2 * X.divOn P.crossData.normal x := by
  have ht := P.matched_field_trace h hx
  obtain ⟨hc,ht',_⟩ := P.matched_data h hx
  obtain ⟨h₀,h₁,h₂⟩ := P.matched_normals h hx
  rw [X.identity.crossData.div_normal hx.1,P.imageData.div_normal hx.1,
    P.crossData.div_normal hx.1,hc,ht',h₀,h₁,h₂] at ht
  apply mul_left_cancel₀ (X.identity.crossData.pos _ hx.1).ne'
  linarith only [ht,P.matched_speed_deriv h hx (outwardNormal (interior X.U) x)]

end NonAffineSinkhorn.Body.Gradient
