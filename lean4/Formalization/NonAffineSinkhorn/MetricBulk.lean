module

public import Formalization.NonAffineSinkhorn.SurfaceFormula

/-! The bulk terms in source coordinates. Only the norm of the cubic
tensor uses an orthonormal frame; the two covectors are contracted
directly against the inverse metric. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Local Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x : E}

theorem volume_image (hx : x ∈ X.U) : exp (P.logVolume 1 x) = P.jacobian x := by
  rw [logVolume,one_mul,logdet,← log_abs]
  exact exp_log (P.jac_pos hx)

theorem volume_cross (hx : x ∈ X.U) : exp (P.logVolume (1/2) x) = P.vol x := by
  have he : exp (P.logVolume (1/2) x) ^ 2 = P.jacobian x := by
    rw [sq,← exp_add,← P.volume_image hx]
    congr 1
    unfold logVolume
    ring
  exact (sqrt_sq (exp_pos _).le).symm.trans (congrArg sqrt he)

theorem relative_cross (hx : x ∈ X.U) :
    X.relativeDensity (P.logVolume (1/2)) x = P.model.q x ^ 2 := by
  rw [relativeDensity,exp_neg,P.volume_cross hx,← div_eq_mul_inv]
  change _ = P.root (X.r x) ^ 2
  rw [X.re _ hx,root,sq_sqrt (div_pos (X.positive _ hx) (P.vol_pos _ hx)).le]

theorem relative_image (hx : x ∈ X.U) :
    X.relativeDensity (P.logVolume 1) x = P.Q x ^ 2 := by
  rw [relativeDensity,exp_neg,P.volume_image hx,← div_eq_mul_inv,div_eq_iff (P.jac_pos hx).ne',
    mul_comm]
  exact P.densityY ⟨x,hx⟩

def dualSq (x : E) (l : E →L[ℝ] ℝ) := l (P.inv x ((InnerProductSpace.toDual ℝ E).symm l))
def logSlope (k : ℝ) (x : E) :=
  fderivWithin ℝ (fun y => log (X.relativeDensity (P.logVolume k) y)) X.U x

theorem dual_vector (p : Frame P.model) (hx : x ∈ X.U) (l : E →L[ℝ] ℝ) :
    p.A x (P.inv x ((InnerProductSpace.toDual ℝ E).symm l)) = covector (p.A x) l := by
  let w := (InnerProductSpace.toDual ℝ E).symm l
  apply ext_inner_left ℝ
  intro u
  obtain ⟨v,rfl⟩ := (p.A x).surjective u
  rw [← p.factor x hx (P.inv x w),p.pair x hx,
    show P.model.M x (P.inv x w) = w from P.inverse_right hx w,real_inner_comm w v,
    real_inner_comm (covector _ _) _,p.covector_apply]
  exact InnerProductSpace.toDual_symm_apply

theorem dual_sq (p : Frame P.model) (hx : x ∈ X.U) (l : E →L[ℝ] ℝ) :
    P.dualSq x l = ‖covector (p.A x) l‖^2 := by
  have he := P.dual_vector p hx l
  rw [← real_inner_self_eq_norm_sq,← he]
  conv_rhs => lhs; rw [he]
  exact (p.covector_apply x l _).symm

theorem parseval (u : E) :
    ‖u‖^2 = ∑ i, ⟪stdOrthonormalBasis ℝ E i,u⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner u u]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm u,sq]

theorem logSlope_at {k : ℝ} {q : E → ℝ} (hx : x ∈ interior X.U)
    (he : ∀ y ∈ X.U, X.relativeDensity (P.logVolume k) y = q y^2) :
    P.logSlope k x = fderiv ℝ (fun y => log (q y^2)) x := by
  rw [logSlope,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact congrArg log (he y hy)

theorem trace_sq (p : Frame P.model) (hx : x ∈ interior X.U) :
    p.tr (stdOrthonormalBasis ℝ E) x = P.dualSq x (fderiv ℝ P.logdet x) := by
  have he : P.model.j =ᶠ[𝓝 x] P.logdet :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp hx) fun y hy => P.model.logdet y hy
  rw [P.dual_sq p (interior_subset hx),parseval,← he.fderiv_eq]
  unfold Frame.tr Cubes.traceNormSq
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨r,hr⟩ := (p.A x).surjective (stdOrthonormalBasis ℝ E i)
  rw [← hr,real_inner_comm,p.covector_apply,p.trace_derivative hx (P.model.diff_j hx)]
  rfl

/-- `V` takes a Euclidean orthonormal basis to a metric orthonormal basis. -/
def cubicSq (x : E) (V : E →L[ℝ] E) :=
  let e := fun i => V (stdOrthonormalBasis ℝ E i)
  ∑ i, ∑ j, ∑ k, ⟪e k,Hess P.T x (e i) (e j)⟫^2

theorem cubic_sq (p : Frame P.model) (hx : x ∈ X.U) :
    p.cube (stdOrthonormalBasis ℝ E) x = P.cubicSq x (p.A x).symm.toContinuousLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  unfold Frame.cube Cubes.normSq cubicSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [parseval,Frame.multilinear_apply]
  apply Finset.sum_congr rfl
  intro k _
  have h := p.action x ((p.A x).symm (b i)) ((p.A x).symm (b j))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  have he (v : E) : ⟪b k,p.B x v⟫ = ⟪(p.A x).symm (b k),v⟫ := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using p.pair x hx ((p.A x).symm (b k)) v
  rw [he]
  rfl

theorem image_fisher (hx : x ∈ interior X.U) :
    P.jacobian x * ‖P.dQ x‖^2 / 4 =
      X.f x * ‖(P.logSlope 1 x).comp (P.inv x)‖^2 / 16 := by
  have hh := mem_interior_iff_mem_nhds.mp hx
  have hq := (P.Q_smooth.contDiffAt hh).differentiableAt one_ne_zero
  have hp := P.Q_pos x
  have he : P.logSlope 1 x = (2 / P.Q x) • fderiv ℝ P.Q x := by
    rw [P.logSlope_at hx (q := P.Q) (fun _ => P.relative_image),
      ((hq.hasFDerivAt.pow 2).log (pow_ne_zero 2 hp.ne')).fderiv,smul_smul]
    congr 1
    norm_num [nsmul_eq_mul]
    field_simp
  rw [he,ContinuousLinearMap.smul_comp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    dQ,LinearIsometryEquiv.norm_map,show X.f x = _ from P.densityY ⟨x,interior_subset hx⟩]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E]

def crossBulk :=
  ∫ x in X.U, X.f x * (P.dualSq x (P.logSlope (1/2) x)/16 +
    P.cubicSq x (P.model.frame.A x).symm.toContinuousLinearMap / 48 -
    P.dualSq x (fderiv ℝ P.logdet x)/64)

def imageBulk :=
  ∫ x in X.U, X.f x * ‖(P.logSlope 1 x).comp (P.inv x)‖^2 / 16

theorem cross_bulk : P.interiorTerm = P.crossBulk := by
  apply integral_congr_ae
  filter_upwards [interior_ae X.compact X.convex] with x hx
  have hu := interior_subset hx
  rw [Frame.integrand,P.cubic_sq _ hu,P.trace_sq _ hx,
    P.logSlope_at hx (q := P.model.q) (fun _ => P.relative_cross),
    P.dual_sq P.model.frame hu,P.dual_sq P.model.frame hu,
    show P.model.d x * P.model.q x ^ 2 = X.f x from P.density_eq ⟨x,hu⟩]
  rfl

theorem image_bulk : P.bulkY = P.imageBulk := by
  rw [bulkY,← integral_div]
  exact integral_congr_ae ((interior_ae X.compact X.convex).mono fun _ => P.image_fisher)

end NonAffineSinkhorn.Body.Gradient
