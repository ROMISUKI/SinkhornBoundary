module

public import Formalization.NonAffineSinkhorn.SpeedLaw
public import Formalization.NonAffineSinkhorn.Tangential

/-! One half of the second fundamental form, expressed on ambient
vectors in the frozen Gaussian frame. `k` is 1/2 for the midpoint
and 1 for the self cost in the target coordinates. -/
@[expose] public noncomputable section
open Real Set Filter Function SinkhornBoundary NormedSpace
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Moving Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x : E}

def shape (x : E) (V : E →L[ℝ] E) (k d : ℝ) : Quad E :=
  LinearMap.mk₂ ℝ (fun u w =>
    (-Hess X.F x (V u) (V w) + k*⟪P.normalVector x,Hess P.T x (V u) (V w)⟫)/(2*d))
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [real_inner_smul_right]; ring)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [real_inner_smul_right]; ring)

theorem shape_apply (x : E) (V : E →L[ℝ] E) (k d : ℝ) (u w : E) :
    P.shape x V k d u w =
      (-Hess X.F x (V u) (V w) + k*⟪P.normalVector x,Hess P.T x (V u) (V w)⟫)/(2*d) := rfl

def linearDepth (x : E) (V : E →L[ℝ] E) (D : E → ℝ) : E →ₗ[ℝ] ℝ :=
  (D x)⁻¹ • ((fderiv ℝ D x).comp V).toLinearMap

omit [FiniteDimensional ℝ E] in
theorem linearDepth_apply (x : E) (V : E →L[ℝ] E) (D : E → ℝ) (v : E) :
    linearDepth x V D v = fderiv ℝ D x (V v) / D x := (div_eq_inv_mul _ _).symm

section Cross
variable (p : Frame P.model)

def crossForm (x : E) :=
  P.shape x (p.A x).symm.toContinuousLinearMap (1/2) (P.model.speed X.F x)

def crossLinear (x : E) :=
  linearDepth x (p.A x).symm.toContinuousLinearMap (P.model.speed X.F)

theorem cross_unit (hx : x ∈ X.U \ interior X.U) : ‖p.outer X.F x‖ = 1 := by
  have hp := P.defining.speed_pos hx.1
  rw [← P.defining.omega_on p hx.1 hx.2] at hp
  rw [Frame.outer,norm_neg,norm_normalize (norm_pos_iff.mp hp)]

theorem cross_vector (hx : x ∈ X.U \ interior X.U) :
    P.normalVector x = -P.model.speed X.F x • (p.A x).symm (p.outer X.F x) := by
  apply ext_inner_right ℝ
  intro y
  have hi : (fderiv ℝ P.T x).IsInvertible := P.model.invertible hx.1
  obtain ⟨w,rfl⟩ : ∃ w, y = fderiv ℝ P.T x w := ⟨_,(hi.self_apply_inverse y).symm⟩
  rw [P.vector_pair hx.1,real_inner_smul_left,← p.pair _ hx.1,
    ContinuousLinearEquiv.apply_symm_apply,p.omega_deriv,P.defining.omega_on p hx.1 hx.2]
  exact congrArg (fun z => -P.model.speed X.F x * ⟪p.outer X.F x,z⟫)
    (p.factor x hx.1 w).symm

theorem cross_pair (hx : x ∈ X.U \ interior X.U) (w : E) :
    ⟪P.normalVector x,w⟫ = -P.model.speed X.F x * ⟪p.outer X.F x,p.B x w⟫ := by
  rw [P.cross_vector p hx,real_inner_smul_left,← p.pair _ hx.1,
    ContinuousLinearEquiv.apply_symm_apply]

theorem cross_law (hx : x ∈ X.U \ interior X.U) (u : E) :
    P.crossLinear p x u = 2 * P.crossForm p x u (p.outer X.F x) := by
  let v := (p.A x).symm u
  let w := (p.A x).symm (p.outer X.F x)
  let d := P.model.speed X.F x
  have hd : 0 < d := P.defining.speed_pos hx.1
  have he : P.normalVector x = -d • w := P.cross_vector p hx
  have h := P.cross_speed_deriv hx v
  rw [show Hess X.F x v (P.normalVector x) = -d * Hess X.F x v w by
    rw [he,map_smul,smul_eq_mul],show Hess P.T x v (P.normalVector x) =
      -d • Hess P.T x v w by rw [he,map_smul],real_inner_smul_right] at h
  rw [crossLinear,linearDepth_apply,crossForm,shape_apply]
  change fderiv ℝ (P.model.speed X.F) x v / d =
    2*((-Hess X.F x v w + 1/2*⟪P.normalVector x,Hess P.T x v w⟫)/(2*d))
  change 2*d*_ = _ at h
  field_simp
  apply mul_left_cancel₀ hd.ne'
  linarith only [h]

theorem cross_height (hx : x ∈ X.U \ interior X.U) (s : ℝ) :
    p.quadraticHeight X.F x s =
      polynomial (p.outer X.F x) (P.crossForm p x) (P.crossLinear p x) s := by
  funext u
  simp only [Frame.quadraticHeight,Frame.quadraticMid,polynomial,crossForm,shape_apply,
    crossLinear,linearDepth_apply,ContinuousLinearEquiv.coe_coe,P.defining.omega_on p hx.1 hx.2,
    P.cross_pair p hx,map_smul,real_inner_smul_right]
  change (-((1/2:ℝ)*_) - _ * ((1/2:ℝ)*((1/2:ℝ)*⟪_,p.B x (Hess P.T x _ _)⟫)) +
    _)/_ = _
  ring

end Cross

variable [Nontrivial E]

def imageForm (x : E) := P.shape x (P.inv x) 1 (P.speed x)
def imageLinear (x : E) := linearDepth x (P.inv x) P.speed

theorem image_vector (hx : x ∈ X.U \ interior X.U) :
    P.normalVector x = -P.speed x • P.direction x := by
  rw [direction,ite_eq_right (P.vector_ne hx.1 hx.2),P.speed_eq hx.1 hx.2,
    neg_smul,smul_neg,neg_neg,norm_smul_normalize]

theorem image_law_deriv (hx : x ∈ X.U \ interior X.U) (u : E) :
    P.imageLinear x u = 2 * P.imageForm x u (P.direction x) := by
  let v := P.inv x u
  let w := P.inv x (P.direction x)
  have hv : fderiv ℝ P.T x w = P.direction x :=
    (P.model.invertible hx.1).self_apply_inverse _
  have ha := P.vector_deriv hx.1 v w
  rw [hv] at ha
  have hb := P.target_speed_deriv hx v
  rw [P.image_vector hx,real_inner_smul_right] at hb
  have hd := P.speed_pos hx.1
  rw [imageLinear,linearDepth_apply,imageForm,shape_apply]
  change fderiv ℝ P.speed x v / P.speed x =
    2*((-Hess X.F x v w + 1*⟪P.normalVector x,Hess P.T x v w⟫)/(2*P.speed x))
  field_simp
  have h : fderiv ℝ P.speed x v = -⟪fderiv ℝ P.normalVector x v,P.direction x⟫ := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [hb]
  linarith only [ha,h]

theorem image_height (hx : x ∈ X.U \ interior X.U) (s : ℝ) :
    P.heightPoly x s = polynomial (P.direction x) (P.imageForm x) (P.imageLinear x) s := by
  funext u
  simp only [heightPoly,polynomial,imageForm,shape_apply,imageLinear,linearDepth_apply,
    ← P.speed_eq hx.1 hx.2,real_inner_smul_right]
  rw [P.image_vector hx,real_inner_smul_left]
  ring

end NonAffineSinkhorn.Body.Gradient
