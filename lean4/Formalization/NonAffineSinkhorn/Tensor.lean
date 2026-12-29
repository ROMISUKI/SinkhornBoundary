module

public import Formalization.NonAffineSinkhorn.Even
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Identify the three directional derivatives that occur in the bulk
integral with a single linearized Hessian, in an arbitrary linear frame. -/
@[expose] public noncomputable section
open Real Module Set Function Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Frame
open Chart Local Jacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Model E} (p : Frame s)

def lin (x r : E) := fderiv ℝ (p.L x) x r
def tensor (x v : E) : E →ₗ[ℝ] E :=
  (p.A x).toLinearEquiv.conj (p.lin x ((p.A x).symm v)).toLinearMap

theorem tensor_eval (x r v : E) : p.tensor x (p.A x r) (p.A x v) =
    p.A x (p.lin x r v) := by
  rw [tensor, ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.conj_apply_apply]
  exact congrArg (fun z => p.A x (p.lin x r z)) ((p.A x).symm_apply_apply v)

theorem tensor_trace (x r : E) :
    LinearMap.trace ℝ E (p.tensor x (p.A x r)) =
      (entries (finBasis ℝ E) (p.lin x r)).trace := by
  rw [tensor, ContinuousLinearEquiv.symm_apply_apply, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E)]
  rfl

theorem tensor_trace_square (x r : E) :
    LinearMap.trace ℝ E (p.tensor x (p.A x r) * p.tensor x (p.A x r)) =
      let D := entries (finBasis ℝ E) (p.lin x r)
      (D*D).trace := by
  have e : p.tensor x (p.A x r) * p.tensor x (p.A x r) =
      (p.A x).toLinearEquiv.conj ((p.lin x r).toLinearMap * (p.lin x r).toLinearMap) := by
    ext v
    obtain ⟨z,rfl⟩ := (p.A x).surjective v
    rw [mul_apply_eq_comp, p.tensor_eval, p.tensor_eval, LinearEquiv.conj_apply_apply]
    exact congrArg (fun w => p.A x (p.lin x r (p.lin x r w))) ((p.A x).symm_apply_apply z).symm
  rw [e, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ E),
    LinearMap.toMatrix_mul]
  rfl

theorem ray_first (x r : E) :
    deriv (p.ray x r) = fun t : ℝ => p.A x (p.L x (x+t • r) r) := by
  funext t
  have hd : HasDerivAt (fun a : ℝ => x+a • r) r t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const r).const_add x
  have hT := (s.smooth.differentiable (by norm_num) (x+t • r)).hasFDerivAt.comp_hasDerivAt t hd
  have he : HasDerivAt (p.ray x r) (p.B x (fderiv ℝ s.T (x+t • r) r)) t :=
    (p.B x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hT
  rw [he.deriv]
  exact ((p.A x).apply_symm_apply _).symm

theorem ray_second (x r : E) :
    HasDerivAt (deriv (p.ray x r)) (p.tensor x (p.A x r) (p.A x r)) 0 := by
  rw [p.ray_first, p.tensor_eval]
  have hL : ContDiff ℝ 1 (p.L x) :=
    contDiff_const.clm_comp (s.smooth.fderiv_right (m := 1) (by norm_num))
  have hd : HasDerivAt (fun t : ℝ => p.L x (x+t • r)) (p.lin x r) 0 :=
    (hL.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt r
  have h := hd.clm_apply (hasDerivAt_const (0:ℝ) r)
  rw [map_zero, add_zero] at h
  exact (p.A x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

theorem cubic (x r : E) (hx : x ∈ s.U) :
    iteratedDeriv 3 (fun t : ℝ => s.φ (x+t • r)) 0 =
      ⟪p.A x r, p.tensor x (p.A x r) (p.A x r)⟫ := by
  have e : deriv (fun t : ℝ => s.φ (x+t • r)) =
      fun t => ⟪p.A x r,p.ray x r t⟫ := by
    ext t
    rw [Chord.ray_deriv s.gradient, ray, p.pair _ hx]
  have e' : deriv (fun t => ⟪p.A x r,p.ray x r t⟫) =
      fun t => ⟪p.A x r,deriv (p.ray x r) t⟫ := by
    ext t
    have hd := ((p.ray_smooth x r).differentiable (by norm_num) t).hasDerivAt
    simpa using ((hasDerivAt_const t (p.A x r)).inner ℝ hd).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, e, e']
  simpa using ((hasDerivAt_const (0:ℝ) (p.A x r)).inner ℝ (p.ray_second x r)).deriv

theorem log_ratio {x y : E} (hx : x ∈ s.U) (hy : y ∈ s.U) :
    log (entries (finBasis ℝ E) (p.L x y)).det = s.j y - s.j x := by
  have h (z : E) (hz : z ∈ s.U) : s.j z = log (s.d z ^ 2) := by
    rw [s.logdet _ hz, s.det _ hz, Real.sq_sqrt (abs_nonneg _), log_abs]
  have hd : |(p.L x y).det| = s.d y ^ 2 / s.d x ^ 2 := by
    rw [p.volume_rel hx hy, p.jacobian hx, mul_div_cancel_left₀ _
      (pow_ne_zero _ (jac_pos (p.A x)).ne')]
  rw [show (entries (finBasis ℝ E) (p.L x y)).det = (p.L x y).det from
    LinearMap.det_toMatrix _ _, ← log_abs, hd, h x hx, h y hy,
    log_div (pow_ne_zero _ (s.dp _ hy).ne') (pow_ne_zero _ (s.dp _ hx).ne')]

theorem trace_derivative {x : E} (hx : x ∈ interior s.U)
    (hj : DifferentiableAt ℝ s.j x) (r : E) :
    fderiv ℝ s.j x r = LinearMap.trace ℝ E (p.tensor x (p.A x r)) := by
  rw [p.tensor_trace]
  obtain ⟨h₁,h₂⟩ := p.matrix_slope x r (interior_subset hx)
  have hl := Chord.log_det (s := id) h₁ h₂
  apply tendsto_nhds_unique (hj.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  apply hl.congr'
  filter_upwards [(move x r).eventually (mem_interior_iff_mem_nhds.mp hx)] with h hy
  rw [p.log_ratio (interior_subset hx) hy, id_eq, smul_eq_mul, div_eq_inv_mul]

theorem coeff_eq (x r : E) :
    p.coeff x r = let D := p.tensor x (p.A x r)
      LinearMap.trace ℝ E (D * D) / 8 - ‖D (p.A x r)‖^2 / 16 := by
  simp only [coeff, iteratedDeriv_succ, iteratedDeriv_zero, (p.ray_second x r).deriv,
    p.tensor_trace_square, lin]

theorem W_eq {x : E} (hx : x ∈ interior s.U) (hj : DifferentiableAt ℝ s.j x) (r : E) :
    W s.φ s.j x r = let D := p.tensor x (p.A x r)
      ⟪p.A x r,D (p.A x r)⟫ / 6 - LinearMap.trace ℝ E D / 4 := by
  rw [W, p.trace_derivative hx hj, p.cubic x r (interior_subset hx)]

end NonAffineSinkhorn.Frame
