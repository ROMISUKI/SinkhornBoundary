module

public import Formalization.NonAffineSinkhorn.LevelField

/-! Tracing the connection in an arbitrary frozen orthonormal frame.
The trace of the connection term is evaluated up to the boundary. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Slice Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem Slice.trace_split {n : E} (hn : ‖n‖ = 1) (Q : Quad E) :
    tangentTrace n Q + Q n n =
      ∑ i, Q (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  have hs (L : E →ₗ[ℝ] ℝ) : (∑ i, ⟪n,b i⟫ * L (b i)) = L n := by
    conv_rhs => rw [← b.sum_repr' n]
    simp only [map_sum,map_smul,smul_eq_mul,real_inner_comm n]
  have he (v : E) : projectedForm n Q v v = Q v v -
      ⟪n,v⟫ * Q n v - ⟪n,v⟫ * Q.flip n v + ⟪n,v⟫ * (⟪n,v⟫ * Q n n) := by
    change Q (v - ⟪n,v⟫ • n) (v - ⟪n,v⟫ • n) = _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.flip_apply]
    ring
  let L : E →ₗ[ℝ] ℝ := (Q n n) • (innerSL ℝ n).toLinearMap
  have hh (v : E) : ⟪n,v⟫ * Q n n = L v := mul_comm _ _
  change (∑ i, projectedForm n Q (b i) (b i)) + Q n n = ∑ i, Q (b i) (b i)
  simp_rw [he,hh]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    hs,hs,hs,← hh n,real_inner_self_eq_norm_sq,hn,LinearMap.flip_apply]
  ring

theorem metric_trace {S V L : E →L[ℝ] E} (hi : ∀ u, V (S u) = u)
    {n : E} (hn : ‖n‖ = 1) (D : ℝ) (Q : Quad E)
    (he : ∀ u, ⟪u,S (L (V u))⟫ = -2*D*Q u u) :
    trOp L = -D*(2*tangentTrace n Q + 2*Q n n) := by
  let A := S.toLinearMap.comp L.toLinearMap
  have h : V.toLinearMap.comp A = L.toLinearMap := LinearMap.ext fun u => hi _
  change LinearMap.trace ℝ E L.toLinearMap = _
  rw [← h,LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  change (∑ i, ⟪stdOrthonormalBasis ℝ E i,S (L (V (stdOrthonormalBasis ℝ E i)))⟫) = _
  simp_rw [he]
  rw [← Finset.mul_sum,← trace_split hn Q]
  ring

namespace Body.Gradient
open Chart
variable {X : Body E} (P : X.Gradient) {x : E}

theorem inverse_right (hx : x ∈ X.U) (v : E) :
    fderiv ℝ P.T x (P.inv x v) = v := (P.model.invertible hx).self_apply_inverse _

theorem logdet_at (hx : x ∈ X.U) : ContDiffAt ℝ 1 P.logdet x :=
  P.det_smooth.contDiffAt.log (P.det_ne x hx)

theorem jacobi_trace (hx : x ∈ X.U) (v : E) :
    fderiv ℝ P.logdet x v = trOp ((P.inv x).comp (Hess P.T x v)) := by
  let p := P.model.frame
  let b := finBasis ℝ E
  have he : p.N x = P.inv x := by
    ext u
    rw [← P.inverse_right hx u,P.inv_eq hx]
    change (p.A x).symm (p.B x (P.model.M x (P.inv x u))) = _
    rw [p.factor _ hx,ContinuousLinearEquiv.symm_apply_apply]
  have hd : p.lin x v = (P.inv x).comp (Hess P.T x v) := by
    ext u
    apply (p.A x).injective
    rw [← p.tensor_eval,p.action,← he]
    exact ((p.A x).apply_symm_apply _).symm
  rw [← hd]
  change _ = LinearMap.trace ℝ E (p.lin x v).toLinearMap
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  obtain ⟨h₁,h₂⟩ := p.matrix_slope x v hx
  have hl := Chord.log_det (s := id) h₁ h₂
  have ht := ((P.logdet_at hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  apply tendsto_nhds_unique ht.tendsto_slope_zero_right
  apply hl.congr'
  have hn := (P.det_smooth.continuous.tendsto x).comp (Local.move x v)
  filter_upwards [hn.eventually (isOpen_ne.mem_nhds (P.det_ne _ hx))] with t h
  let y := x+t • v
  have hk : (fderiv ℝ P.T y).det ≠ 0 := h
  have he' : (fderiv ℝ P.T x).comp (p.L x y) = fderiv ℝ P.T y := by
    ext w
    rw [Frame.L,he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,P.inverse_right hx]
    rfl
  have hdet : (fderiv ℝ P.T x).det * (p.L x y).det = (fderiv ℝ P.T y).det := by
    rw [← show ((fderiv ℝ P.T x).comp (p.L x y)).det = _ from LinearMap.det_comp _ _,he']
  have ha := (mul_ne_zero_iff.mp (hdet.trans_ne hk)).2
  rw [show (entries (finBasis ℝ E) (p.L x (x+t • v))).det = (p.L x y).det from
    LinearMap.det_toMatrix _ _,id_eq,smul_eq_mul,div_eq_inv_mul]
  change _ = _ * (log (fderiv ℝ P.T y).det - log (fderiv ℝ P.T x).det)
  rw [← hdet,log_mul (P.det_ne _ hx) ha,add_sub_cancel_left]

/-- In source coordinates the Hessian metric uses `k = 1/2` and the
pullback of the Euclidean target metric uses `k = 1`. -/
def connection (k : ℝ) (x v : E) := k • (P.inv x).comp (Hess P.T x v)

theorem connection_trace (hx : x ∈ X.U) (k : ℝ) (v : E) :
    trOp (P.connection k x v) = k * fderiv ℝ P.logdet x v := by
  rw [connection,map_smul,smul_eq_mul,P.jacobi_trace hx]

theorem hess_comm (x u v : E) : Hess P.T x u v = Hess P.T x v u :=
  P.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) u v

theorem cubic_sym (x u v : E) : ⟪v,Hess P.T x u v⟫ = ⟪u,Hess P.T x v v⟫ := by
  rw [P.hess_comm x u v,real_inner_comm,real_inner_comm _ u]
  exact P.model.second_symmetric x v u v

end Body.Gradient
end NonAffineSinkhorn
