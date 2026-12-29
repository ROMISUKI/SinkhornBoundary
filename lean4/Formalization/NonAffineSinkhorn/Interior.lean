module

public import Formalization.NonAffineSinkhorn.Contraction
public import Formalization.NonAffineSinkhorn.Symmetry
public import Formalization.NonAffineSinkhorn.Estimate
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Evaluation of the interior contribution for the trial functional,
with a Lipschitz square root of the density. The scalar logarithm and
the two tensor norms are computed in a linear orthonormal frame. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Local Cubes
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {s : Model E}

theorem Model.diff_j (s : Model E) {x : E} (hx : x ∈ interior s.U) :
    DifferentiableAt ℝ s.j x := by
  have hd : ContDiff ℝ 1 (fun z => (fderiv ℝ s.T z).det) :=
    Chart.det_smooth.comp (s.smooth.fderiv_right (m := 1) (by norm_num))
  have hn : (fderiv ℝ s.T x).det ≠ 0 := by
    rw [(s.deriv x (interior_subset hx)).fderiv]
    intro he
    have hp := s.dp x (interior_subset hx)
    rw [s.det x (interior_subset hx), he, abs_zero, sqrt_zero] at hp
    exact lt_irrefl _ hp
  apply ((hd.differentiable one_ne_zero x).log hn).congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
  rw [s.logdet z hz, (s.deriv z hz).fderiv]

namespace Frame
variable (p : Frame s) (b : OrthonormalBasis ι ℝ E)

theorem symmetric {x : E} (hx : x ∈ s.U) : Cubes.symmetric (p.multilinear x) :=
  ⟨p.swap x, p.selfadjoint hx⟩

theorem continuous_action (u v : E) :
    Continuous (fun x => p.multilinear x u v) := by
  have he (x : E) : p.multilinear x u v =
      p.B x (fderiv ℝ (fderiv ℝ s.T) x ((p.A x).symm u) ((p.A x).symm v)) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, multilinear_apply] using
      p.action x ((p.A x).symm u) ((p.A x).symm v)
  simp_rw [he]
  have ht := (s.smooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  exact p.cb.clm_apply ((ht.clm_apply (p.ci.clm_apply continuous_const)).clm_apply
    (p.ci.clm_apply continuous_const))

def cube (x : E) := normSq b (p.multilinear x)
def tr (x : E) := traceNormSq b (p.multilinear x)
def fisher (x : E) := ‖covector (p.A x) (fderiv ℝ (fun y => log (s.q y ^ 2)) x)‖^2
def integrand (x : E) :=
  s.d x * s.q x ^ 2 * (p.fisher x / 16 + p.cube b x / 48 - p.tr b x / 64)

theorem cube_cont : Continuous (p.cube b) := by
  unfold cube normSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (p.continuous_action (b i) (b j)).norm.pow 2

theorem tr_cont : Continuous (p.tr b) := by
  unfold tr traceNormSq
  simp_rw [fun x i => LinearMap.trace_eq_sum_inner (p.multilinear x (b i)) b]
  exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
    continuous_const.inner (𝕜 := ℝ) (p.continuous_action (b i) (b j))).pow 2

theorem fisher_eq {x : E} (hx : x ∈ s.U) (hq : DifferentiableAt ℝ s.q x) :
    s.d x * s.q x ^ 2 * (p.fisher x / 16) =
      s.d x * ‖covector (p.A x) (fderiv ℝ s.q x)‖^2 / 4 := by
  have hp := s.qp _ hx
  have he : fderiv ℝ (fun y => log (s.q y ^ 2)) x = (2 / s.q x) • fderiv ℝ s.q x := by
    rw [((hq.hasFDerivAt.pow 2).log (pow_ne_zero 2 hp.ne')).fderiv, smul_smul]
    congr 1
    norm_num [nsmul_eq_mul]
    field_simp
  rw [fisher, he, covector, ContinuousLinearMap.smul_comp, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, covector]
  field_simp
  ring

theorem projected_W {x : E} (hx : x ∈ interior s.U) (r : E) :
    W s.φ s.j x r =
      Gaussian.projected (weights b (p.multilinear x)) (dirs b) (p.A x r) := by
  rw [p.W_eq hx (s.diff_j hx), ← p.multilinear_apply,
    expansion b (p.symmetric (interior_subset hx)), projected]

variable [MeasurableSpace E] [BorelSpace E]

theorem even_eq :
    (∫ x in s.U, ∫ r, p.evenLimit x r) / Gaussian.mass E =
      ∫ x in s.U, s.d x * s.q x ^ 2 * (p.cube b x / 32 - p.tr b x / 64) := by
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.compact.measurableSet] with x hx
  have e (r : E) : p.evenLimit x r = (s.d x * s.q x)^2 *
      evenPart (p.multilinear x) (p.A x r) := by
    rw [evenLimit, p.coeff_eq, evenPart, p.multilinear_apply]
    ring
  simp_rw [e]
  rw [integral_const_mul, gaussian_change, Cubes.even_integral b (p.symmetric hx),
    cube, tr, ← p.jacobian hx]
  have := s.dp _ hx
  field_simp

theorem odd_eq :
    s.limitMoment 2 = (∫ x in s.U, s.d x * s.q x ^ 2 * p.cube b x) / 48 := by
  rw [s.projected_second p.A (fun _ hx => p.metric _ (interior_subset hx))
      (fun _ hx => p.jacobian (interior_subset hx))
      (fun x => weights b (p.multilinear x)) (fun _ => dirs b)
      (fun _ hx => p.projected_W b hx)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.compact.measurableSet] with x hx
  rw [cube, norm_eq b (p.symmetric hx)]

theorem grad_int : IntegrableOn
    (fun x => s.d x * ‖covector (p.A x) (fderiv ℝ s.q x)‖^2) s.U := by
  let _ := borel (E →L[ℝ] ℝ)
  let _ := borel (E →L[ℝ] E)
  have h (x : E) (hx : x ∈ interior s.U) : ‖fderiv ℝ s.q x‖ ≤ s.Q := by
    apply norm_fderiv_le_of_lip' ℝ s.Q.coe_nonneg
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact s.lipq.dist_le_mul _ hy _ (interior_subset hx)
  have hm : Measurable (fun x => (fderiv ℝ s.q x).comp (p.A x).symm.toContinuousLinearMap) :=
    (continuous_fst.clm_comp continuous_snd).measurable.comp
      ((measurable_fderiv ℝ s.q).prodMk p.ci.measurable)
  apply ((s.cd.abs.mul (((continuous_const (y := (s.Q:ℝ))).mul p.ci.norm).pow 2)).continuousOn.integrableOn_compact
    (μ := MeasureTheory.volume) s.compact).mono'
  · simp only [covector, LinearIsometryEquiv.norm_map]
    exact (s.cd.measurable.mul (hm.norm.pow_const 2)).aestronglyMeasurable
  · filter_upwards [interior_ae s.compact s.convex] with x hx
    simp only [covector, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_norm, Pi.mul_apply, Pi.pow_apply]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (((fderiv ℝ s.q x).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (h _ hx) (norm_nonneg _))) 2) (abs_nonneg _)

theorem bulk_eq : p.bulk = ∫ x in s.U, p.integrand b x := by
  have hw := s.cd.mul (s.cq.pow 2)
  have hi := (hw.mul (p.cube_cont b)).continuousOn.integrableOn_compact
    (μ := MeasureTheory.volume) s.compact
  have he := (hw.mul (((p.cube_cont b).div_const 32).sub
    ((p.tr_cont b).div_const 64))).continuousOn.integrableOn_compact
      (μ := MeasureTheory.volume) s.compact
  rw [bulk, p.even_eq b, p.odd_eq b, ← integral_div, ← integral_div, ← integral_div]
  erw [← integral_add he (p.grad_int.div_const 4), ← integral_sub (he.add (p.grad_int.div_const 4))
      ((hi.div_const 48).div_const 2)]
  apply integral_congr_ae
  filter_upwards [interior_ae s.compact s.convex,
    ae_restrict_of_ae (s.lipq.ae_differentiableWithinAt_of_mem_of_real
      (μ := MeasureTheory.volume))] with x hx hq
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
  rw [← p.fisher_eq (interior_subset hx)
    ((hq (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx))]
  unfold integrand
  ring

theorem interior_limit [IsProbabilityMeasure s.μ] :
    Tendsto (fun h => (s.quad h - p.layer h)/h^2) (𝓝[>] 0)
      (𝓝 (∫ x in s.U, p.integrand b x)) := by
  rw [← p.bulk_eq b]
  exact p.bulk_limit

end Frame
end NonAffineSinkhorn
