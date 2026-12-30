module

public import Formalization.SinkhornBoundary.Tube
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! ## Uniform Jacobian expansion, with the outward curvature convention -/

@[expose] public section
noncomputable section

open Metric Set Filter Module
open scoped Topology NNReal

namespace SinkhornBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}

theorem compact_lipschitz (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ A : ℝ≥0, LipschitzOnWith A f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨A,u,hu,h⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨A,u,mem_nhdsWithin_of_mem_nhds hu,h⟩

theorem compact_taylor (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) :
    ∃ A ≥ 0, ∀ x y : E, segment ℝ x y ⊆ S →
      ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ A*‖y-x‖^2 := by
  obtain ⟨A,ha⟩ := compact_lipschitz (f := fderiv ℝ f) hs
    (fun x hx => (hf x hx).fderiv_right (by norm_num))
  refine ⟨A,A.coe_nonneg,fun x y h => ?_⟩
  rw [sq,← mul_assoc]
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  apply (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z (h hz)).differentiableAt (by norm_num)) _ hx hy
  intro z hz
  have hb : segment ℝ x y ⊆ closedBall x ‖y-x‖ :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (dist_eq_norm _ _).le)
  rw [← dist_eq_norm]
  exact (ha.dist_le_mul _ (h hz) _ (h hx)).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hb hz)) A.coe_nonneg)

section Determinant

variable [FiniteDimensional ℝ E]

theorem determinant_smooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ContDiff ℝ 2 (fun A : E →L[ℝ] E => A.det) := by
  let b := finBasis ℝ E
  have he (A : E →L[ℝ] E) : A.det = (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [he,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  let l : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.toMatrix b b A.toLinearMap (σ i) i
      map_add' := by intros; simp [LinearMap.toMatrix_apply]
      map_smul' := by intros; simp [LinearMap.toMatrix_apply] }
  exact l.toContinuousLinearMap.contDiff

theorem determinant_linear_term (A : E →L[ℝ] E) :
    fderiv ℝ (fun B : E →L[ℝ] E => B.det) (ContinuousLinearMap.id ℝ E) A =
      LinearMap.trace ℝ E A.toLinearMap := by
  let I := ContinuousLinearMap.id ℝ E
  let W := fun t : ℝ => I + t • A
  have hw : HasDerivAt W A 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const A).const_add I)
  have h₀ : W 0 = I := by simp [W]
  have h := ((determinant_smooth E).differentiable (by norm_num) (W 0)).hasFDerivAt.comp_hasDerivAt 0 hw
  rw [h₀] at h
  apply h.unique
  let b := finBasis ℝ E
  let M := LinearMap.toMatrix b b A.toLinearMap
  let P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
  have he : (fun B : E →L[ℝ] E => B.det) ∘ W =
      fun t => 1 + M.trace*t + P.eval t*t^2 := by
    funext t
    change LinearMap.det (LinearMap.id + t • A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b,map_add,map_smul,LinearMap.toMatrix_id]
    exact Matrix.det_one_add_smul t M
  rw [he,LinearMap.trace_eq_matrix_trace ℝ b]
  have h₁ := (((hasDerivAt_id' (0:ℝ)).const_mul M.trace).const_add 1).add
    ((P.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  simpa [Pi.add_def,Pi.mul_def,Pi.pow_def,M] using h₁

theorem determinant_quadratic (R : ℝ) (hr : 0 ≤ R) :
    ∃ A ≥ 0, ∀ B : E →L[ℝ] E, ‖B‖ ≤ R →
      |(ContinuousLinearMap.id ℝ E + B).det - 1 - LinearMap.trace ℝ E B.toLinearMap| ≤
        A*‖B‖^2 := by
  let I := ContinuousLinearMap.id ℝ E
  obtain ⟨A,ha,h⟩ := compact_taylor (f := fun B : E →L[ℝ] E => B.det)
    (isCompact_closedBall I R) fun _ _ => (determinant_smooth E).contDiffAt
  refine ⟨A,ha,fun B hb => ?_⟩
  have hm : I+B ∈ closedBall I R := by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have he := h I (I+B) ((convex_closedBall _ _).segment_subset (mem_closedBall_self hr) hm)
  rw [add_sub_cancel_left,Real.norm_eq_abs,show I.det = 1 from LinearMap.det_id,
    determinant_linear_term] at he
  exact he

end Determinant

section Curvature

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] {U : Set G} {k : ℕ} {r : ℝ}

/-- The full trace equals the tangential trace since the normal extension
is constant along normal rays. -/
def curvature (U : Set G) (p : G) := LinearMap.trace ℝ G (shape U p).toLinearMap

theorem curvature_cont (ho : IsOpen U) (hd : RegularBoundary U) :
    ContinuousOn (curvature U) (frontier U) := by
  let l : (G →L[ℝ] G) →ₗ[ℝ] ℝ :=
    { toFun := fun B => LinearMap.trace ℝ G B.toLinearMap
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  exact l.toContinuousLinearMap.continuous.comp_continuousOn
    (show ContinuousOn (shape U) (frontier U) from
      fun _ hp => (shape_cont ho hd hp).continuousWithinAt)

namespace Tube

variable (q : Tube U k r)
include q

theorem jacobian_second : ∃ A ≥ 0, ∀ z ∈ tubeSet U r,
    |tubeJacobian U z - 1 + z.1*curvature U z.2| ≤ A*z.1^2 := by
  have hc : ContinuousOn (shape U) (frontier U) :=
    fun _ hp => (shape_cont q.opened q.regular hp).continuousWithinAt
  obtain ⟨R,hR⟩ := q.compact.exists_bound_of_continuousOn hc
  obtain ⟨p,hp⟩ := q.ne
  have hr := (norm_nonneg _).trans (hR p hp)
  obtain ⟨A,ha,h⟩ := determinant_quadratic (E := G) (r*R) (mul_nonneg q.pos.le hr)
  refine ⟨A*R^2,by positivity,fun z hz => ?_⟩
  have hb : ‖(-z.1) • shape U z.2‖ ≤ r*R := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul (abs_le.mpr hz.1) (hR _ hz.2) (norm_nonneg _) q.pos.le
  have he := h _ hb
  rw [norm_smul,Real.norm_eq_abs,abs_neg,mul_pow,sq_abs,neg_smul,← sub_eq_add_neg] at he
  have ht : LinearMap.trace ℝ G (-(z.1 • shape U z.2)).toLinearMap =
      -(z.1*curvature U z.2) := by
    change LinearMap.trace ℝ G (-(z.1 • (shape U z.2).toLinearMap)) = _
    rw [map_neg,map_smul,smul_eq_mul]; rfl
  rw [ht,sub_neg_eq_add] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hR _ hz.2) 2) (sq_nonneg _)) ha).trans_eq (by ring))

theorem jacobian_first : ∃ A ≥ 0, ∀ z ∈ tubeSet U r,
    |tubeJacobian U z - 1| ≤ A*|z.1| := by
  obtain ⟨R,hR⟩ := q.compact.exists_bound_of_continuousOn (curvature_cont q.opened q.regular)
  obtain ⟨A,ha,h⟩ := q.jacobian_second
  obtain ⟨p,hp⟩ := q.ne
  have hr := (norm_nonneg _).trans (hR p hp)
  refine ⟨A*r+R,add_nonneg (mul_nonneg ha q.pos.le) hr,fun z hz => ?_⟩
  have h₁ := h z hz
  have h₂ := hR z.2 hz.2
  rw [Real.norm_eq_abs] at h₂
  apply (abs_sub_le_iff.mpr ?_ : |tubeJacobian U z - 1| ≤ _)
  have hu := mul_le_mul_of_nonneg_left (abs_le.mpr hz.1 : |z.1| ≤ r)
    (mul_nonneg ha (abs_nonneg z.1))
  have hv := mul_le_mul_of_nonneg_left h₂ (abs_nonneg z.1)
  rw [← abs_mul] at hv
  rw [mul_assoc,← sq,sq_abs] at hu
  constructor <;> linarith only [hu,abs_le.mp hv,abs_le.mp h₁]

end Tube
end Curvature
end SinkhornBoundary
