module

public import Formalization.NonAffineSinkhorn.Even

/-! Separation of the trial value into the logarithmic term, the raw
boundary mass and an interior correction with a proved limit. -/
@[expose] public noncomputable section
open Real Module Set Function Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Frame
open Chart Local Model
attribute [local instance] Measure.Subtype.measureSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E} (p : Frame s)

def chartP (h : ℝ) (z : s.U × s.U) :=
  s.v h z.1 * s.v h z.2 * p.J z.1 z.2 * exp (-‖p.k z.1 z.2‖^2/h^2) *
    exp (-symCost id s.T (z.1.val,z.2.val)/h^2) / (scale E h * s.f z.2)

set_option maxHeartbeats 600000 in
theorem chartP_cont {h : ℝ} (hh : 0 < h) : Continuous (p.chartP h) := by
  have hv := s.cv hh
  have hf := s.cf
  have ht := s.smooth.continuous
  have hc : Continuous (fun z : s.U × s.U => (z.1.val,z.2.val)) := by fun_prop
  have hj := p.cJ.comp hc
  have hk := p.ck.comp hc
  have he : Continuous (fun z : s.U × s.U => exp (-symCost id s.T (z.1.val,z.2.val)/h^2)) :=
    by unfold symCost; fun_prop
  exact (((((hv.comp continuous_fst).mul (hv.comp continuous_snd)).mul hj).mul
    (((hk.norm.pow 2).neg.div_const (h^2)).rexp)).mul he).div
      (continuous_const.mul (hf.comp continuous_snd)) fun z => (mul_pos (scale_pos E hh) (s.fp z.2)).ne'

theorem chart_sub {h : ℝ} (hh : 0 < h) (x y : s.U) :
    s.f x * (s.f y * (p.chartP h (x,y) - s.P h (x,y)*s.w x/s.w y)) =
      p.evenKernel h x y * (h^2 / scale E h) := by
  have hx := s.qp _ x.property
  have hy := s.qp _ y.property
  have dy := s.dp _ y.property
  have hs := scale_pos E hh
  rw [s.P_eq hh]
  simp only [chartP, evenKernel, evenSlope, wgt, w, v, f]
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

def boundary (h : ℝ) := 1 - ∫ z, p.chartP h z ∂s.μ.prod s.μ
def layer (h : ℝ) := 2 * ent s.μ (s.v h) + p.boundary h

def bulk :=
  (∫ x in s.U, ∫ r, p.evenLimit x r) / Gaussian.mass E +
    (∫ x in s.U, s.d x * ‖covector (p.A x) (fderiv ℝ s.q x)‖^2) / 4 -
    s.limitMoment 2 / 2

theorem image_row {h : ℝ} (hh : 0 < h) (x : s.U) :
    let w := coord (p.A x) (p.B x) s.T x
    let y := invFunOn w s.U
    (∫ z, p.chartP h (x,z) ∂s.μ) =
      s.v h x / scale E h *
        ∫ z in w '' s.U, s.m (s.R (y z)/h) * exp (-‖z‖^2/h^2) := by
  intro w y
  have hi : InjOn w s.U := injective (p.pair x x.property) s.cpos s.lower x
  have df : ∀ z ∈ s.U, HasFDerivWithinAt w (slope (p.A x) (p.B x) (fderiv ℝ s.T z)) s.U z :=
    fun z hz => (coord_derivative (s.deriv z hz).differentiableAt.hasFDerivAt _ _ _).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume s.compact.measurableSet df hi,
    ← integral_subtype s.compact.measurableSet, ← integral_const_mul, μ,
    weighted_integral s.cf.measurable (fun z => (s.fp z).le)]
  apply integral_congr_ae
  filter_upwards with z
  have h₀ : y (w z) = z := hi.leftInvOn_invFunOn z.property
  have hp := s.fp z
  have hs := scale_pos E hh
  have he : -‖w z‖^2/h^2 = -‖p.k x z‖^2/h^2 - symCost id s.T (x.val,z.val)/h^2 := by
    rw [chord_identity (p.pair x x.property)]
    unfold w k
    ring
  rw [h₀, he, sub_eq_add_neg, exp_add, ← neg_div, smul_eq_mul]
  simp only [chartP, v, J]
  field_simp

variable [IsProbabilityMeasure s.μ]

theorem defect_eq {h : ℝ} (hh : 0 < h) :
    (massDefect s.μ (s.P h) s.w - p.boundary h) / h^2 =
      (∫ x in s.U, ∫ y in s.U, p.evenKernel h x y) / h^(finrank ℝ E) / Gaussian.mass E := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have hc : Continuous (fun z : s.U × s.U => s.P h z * s.w z.1/s.w z.2) :=
    ((s.cp hh).mul (s.cw.comp continuous_fst)).div (s.cw.comp continuous_snd)
      (fun z => (s.wp _).ne')
  have he := s.pair_integral ((p.chartP_cont hh).sub hc)
    (fun x y => p.evenKernel h x y * (h^2/scale E h)) (p.chart_sub hh)
  rw [massDefect, boundary, sub_sub_sub_cancel_left, ← integral_sub
    (compact_int (p.chartP_cont hh)) (compact_int hc)]
  erw [he]
  simp_rw [integral_mul_const]
  unfold scale
  rw [div_div]
  field_simp

theorem defect_limit :
    Tendsto (fun h => (massDefect s.μ (s.P h) s.w - p.boundary h) / h^2)
      (𝓝[>] 0) (𝓝 ((∫ x in s.U, ∫ r, p.evenLimit x r)/Gaussian.mass E)) := by
  apply (p.even_integral.div_const (Gaussian.mass E)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (p.defect_eq hh).symm

theorem bulk_limit :
    Tendsto (fun h => (quadraticValue s.μ (s.P h) (s.V h) s.w (s.v h) - p.layer h)/h^2)
      (𝓝[>] 0) (𝓝 p.bulk) := by
  have hd := s.grad_limit p.A (fun _ hx => p.metric _ (interior_subset hx))
    (fun _ hx => p.jacobian (interior_subset hx))
  apply ((p.defect_limit.add hd).sub (s.tilt_limit.div_const 2)).congr
  intro h
  unfold quadraticValue layer
  ring

end NonAffineSinkhorn.Frame
