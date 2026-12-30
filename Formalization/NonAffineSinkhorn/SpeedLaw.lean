module

public import Formalization.NonAffineSinkhorn.NormalFactor

/-! Differential of both depth denominators at the boundary. The vector
J = (DT)⁻¹∇F serves as an unnormalized normal in both calculations.
No differentiable choice of square root for DT is needed. -/
@[expose] public noncomputable section
open Real Set Filter Function SinkhornBoundary NormedSpace
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x : E}

theorem vector_deriv (hx : x ∈ X.U) (v w : E) :
    ⟪fderiv ℝ P.normalVector x v,fderiv ℝ P.T x w⟫ +
    ⟪P.normalVector x,Hess P.T x v w⟫ = Hess X.F x v w := by
  have hi : (fderiv ℝ P.T x).IsInvertible := P.model.invertible hx
  have hT : HasDerivAt (fun t : ℝ => fderiv ℝ P.T (x+t • v) w) (Hess P.T x v w) 0 :=
    P.model.second_line x v w
  have hJ : HasDerivAt (fun t : ℝ => P.normalVector (x+t • v))
      (fderiv ℝ P.normalVector x v) 0 :=
    ((P.vector_at hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hF : HasDerivAt (fun t : ℝ => fderiv ℝ X.F (x+t • v)) (Hess X.F x v) 0 :=
    ((X.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have ha := hJ.inner ℝ hT
  have hb := hF.clm_apply (hasDerivAt_const (0:ℝ) w)
  simp only [zero_smul,add_zero,map_zero] at ha hb
  rw [add_comm]
  apply ha.unique
  apply hb.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0
  have he := ((P.smooth.continuous_fderiv (by norm_num)).tendsto x).comp ht
  filter_upwards [he.eventually hi.eventually_nhds] with t h
  change (fderiv ℝ P.T (x+t • v)).IsInvertible at h
  rw [normalVector,InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,
    inv,h.inverse_apply_self]

theorem speed_formula (x : E) :
    P.model.speedSq X.F x = X.F x^2 + fderiv ℝ X.F x (P.normalVector x) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := fderiv ℝ X.F x) (x := P.normalVector x)
  rw [← h,real_inner_comm,normalVector,InnerProductSpace.toDual_symm_apply]
  rfl

theorem cross_speed_deriv (hx : x ∈ X.U \ interior X.U) (v : E) :
    2 * P.model.speed X.F x * fderiv ℝ (P.model.speed X.F) x v =
      2 * Hess X.F x v (P.normalVector x) -
      ⟪P.normalVector x,Hess P.T x v (P.normalVector x)⟫ := by
  let J := P.normalVector
  let S := P.model.speed X.F
  have hJ : HasDerivAt (fun t : ℝ => J (x+t • v)) (fderiv ℝ J x v) 0 :=
    ((P.vector_at hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hS : HasDerivAt (fun t : ℝ => S (x+t • v)) (fderiv ℝ S x v) 0 :=
    ((P.defining.speed_at hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hf : HasDerivAt (fun t : ℝ => X.F (x+t • v)) (fderiv ℝ X.F x v) 0 :=
    (X.smooth.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
  have hF : HasDerivAt (fun t : ℝ => fderiv ℝ X.F (x+t • v)) (Hess X.F x v) 0 :=
    ((X.smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v
  have he : (fun t : ℝ => S (x+t • v)^2) =ᶠ[𝓝 0]
      fun t => X.F (x+t • v)^2 + fderiv ℝ X.F (x+t • v) (J (x+t • v)) := by
    have hp : 0 < P.model.speedSq X.F x := sqrt_pos.mp (P.defining.speed_pos hx.1)
    have h : ContinuousAt (P.model.speedSq X.F) x := by
      rw [funext P.speed_formula]
      exact (X.smooth.continuous.pow _).continuousAt.add
        ((X.smooth.continuous_fderiv (by norm_num)).continuousAt.clm_apply
          (P.vector_at hx.1).continuousAt)
    have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using
        (show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0
    filter_upwards [(h.tendsto.comp ht).eventually_const_lt hp] with t ht'
    exact (sq_sqrt ht'.le).trans (P.speed_formula _)
  have hd := (hS.pow 2).unique (((hf.pow 2).add (hF.clm_apply hJ)).congr_of_eventuallyEq he)
  simp only [zero_smul,add_zero,X.zero _ hx.1 hx.2,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    mul_zero,zero_mul,zero_add] at hd
  have hv := P.vector_deriv hx.1 v (J x)
  have hw : ⟪fderiv ℝ J x v,fderiv ℝ P.T x (J x)⟫ = fderiv ℝ X.F x (fderiv ℝ J x v) := by
    rw [← (P.positive_map hx.1).inner,real_inner_comm]
    exact P.vector_pair hx.1 _
  dsimp only [J,S] at hd hv hw
  linarith only [hd,hv,hw]

theorem target_speed_deriv (hx : x ∈ X.U \ interior X.U) (v : E) :
    P.speed x * fderiv ℝ P.speed x v = ⟪fderiv ℝ P.normalVector x v,P.normalVector x⟫ := by
  have hJ : HasDerivAt (fun t : ℝ => P.normalVector (x+t • v))
      (fderiv ℝ P.normalVector x v) 0 :=
    ((P.vector_at hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hS : HasDerivAt (fun t : ℝ => P.speed (x+t • v)) (fderiv ℝ P.speed x v) 0 :=
    ((P.speed_at hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have hf : HasDerivAt (fun t : ℝ => X.F (x+t • v)) (fderiv ℝ X.F x v) 0 :=
    (X.smooth.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v
  have he : (fun t : ℝ => P.speed (x+t • v)^2) =ᶠ[𝓝 0] fun t =>
      X.F (x+t • v)^2 + ⟪P.normalVector (x+t • v),P.normalVector (x+t • v)⟫ :=
    .of_forall fun t => by dsimp only; rw [P.speed_sq,real_inner_self_eq_norm_sq]
  have hd := (hS.pow 2).unique (((hf.pow 2).add (hJ.inner ℝ hJ)).congr_of_eventuallyEq he)
  simp only [zero_smul,add_zero,X.zero _ hx.1 hx.2,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    mul_zero,zero_mul,zero_add] at hd
  rw [real_inner_comm (P.normalVector x)] at hd
  rw [real_inner_comm]
  linarith only [hd]

end NonAffineSinkhorn.Body.Gradient
