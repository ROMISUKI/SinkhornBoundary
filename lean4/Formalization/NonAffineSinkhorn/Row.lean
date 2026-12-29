module

public import Formalization.NonAffineSinkhorn.Interior

/-! Row error of the probability-reference kernel compared with the flat
Gaussian in midpoint coordinates. The first variation at an interior
differentiability point is odd, including for a Lipschitz density. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Local Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E}

theorem Model.exp_bound (s : Model E) {x : E} (hx : x ∈ s.U) {h : ℝ} (hh : 0 < h)
    {r : E} (hy : x+h • r ∈ s.U) :
    -symCost id s.T (x,x+h • r)/h^2 ≤ 0-s.c*‖r‖^2 := by
  have ht := s.lower _ hx _ hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at ht
  rw [div_le_iff₀ (by positivity : 0 < h^2)]
  linarith only [ht]

namespace Frame
variable (p : Frame s)

def rowKernel (h : ℝ) (x y : E) :=
  s.m (s.R x/h) * s.m (s.R y/h) *
    (min h 1 * p.evenSlope h x y - s.d y * ((s.q y-s.q x)/h) / s.q x) *
      exp (-symCost id s.T (x,y)/h^2)

def rowLimit (x r : E) :=
  -(s.d x * fderiv ℝ s.q x r / s.q x) * exp (-‖p.A x r‖^2)

set_option maxHeartbeats 600000 in
theorem rowKernel_cont {h : ℝ} (hh : 0 < h) (x : E) : Continuous (p.rowKernel h x) := by
  have hm : Continuous (fun y => s.m (s.R y/h)) := s.profile.cont.comp_continuous
    (s.cr.div_const h) fun y => div_nonneg (s.rn y) hh.le
  have hk : Continuous (uncurry (p.evenSlope h)) :=
    ((p.cJ.mul (((p.ck.norm.pow 2).neg.div_const _).rexp)).sub
      (s.cd.comp continuous_snd)).div_const _
  have ht' : Continuous (fun y : E => (x,y)) := continuous_const.prodMk continuous_id
  have he := hk.comp ht'
  simp only [comp_def, uncurry] at he
  have ht := s.smooth.continuous
  have hq := s.cq
  have hd := s.cd
  unfold rowKernel symCost
  fun_prop

theorem rowKernel_limit {x : E} (hx : x ∈ interior s.U) (hq : DifferentiableAt ℝ s.q x)
    (r : E) :
    Tendsto (fun h : ℝ => p.rowKernel h x (x+h • r)) (𝓝[>] 0) (𝓝 (p.rowLimit x r)) := by
  have hs := profile_limit s.profile s.cr.continuousAt (s.rp _ hx)
  have hx₀ : Tendsto (fun h : ℝ => s.m (s.R x/h)) (𝓝[>] 0) (𝓝 1) := by simpa using hs 0
  have hd := (s.cd.tendsto x).comp (move x r)
  have hv := (hq.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  have ht : Tendsto (fun h : ℝ => min h 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.min (continuous_const (y := (1:ℝ)))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have he := (sym_limit (s.deriv x (interior_subset hx)).differentiableAt r).neg.rexp
  rw [(s.deriv _ (interior_subset hx)).fderiv, p.metric _ (interior_subset hx)] at he
  have hl := ((hx₀.mul (hs r)).mul
    ((ht.mul (p.slope_limit hx r)).sub ((hd.mul hv).div_const (s.q x)))).mul he
  simpa only [rowKernel, rowLimit, zero_mul, zero_sub, one_mul, smul_eq_mul,
    comp_apply, div_eq_inv_mul, mul_neg] using hl

variable [MeasurableSpace E] [BorelSpace E]

theorem rowEnvelope : ∃ B : E → ℝ, Integrable B ∧ (∀ r, 0 ≤ B r) ∧
    ∀ h : ℝ, 0 < h → ∀ x ∈ s.U, ∀ r : E, x+h • r ∈ s.U →
      ‖p.rowKernel h x (x+h • r)‖ ≤ B r := by
  obtain ⟨A,hA,ha⟩ := p.slope_bound
  obtain ⟨D,hd⟩ := s.compact.exists_bound_of_continuousOn s.cd.continuousOn
  obtain ⟨M,hm⟩ := s.profile.abs_bound
  obtain ⟨C,hc⟩ := s.compact.exists_bound_of_continuousOn
    (s.cq.continuousOn.inv₀ fun x hx => (s.qp x hx).ne')
  let H := A + |D| * s.Q * |C|
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨_, (Gaussian.gauss_int (E := E) (half_pos s.cpos)).const_mul
    (M^2 * H^1 * exp (0+((1:ℕ):ℝ)^2/(2*s.c))), fun _ => by positivity, ?_⟩
  intro h hh x hx r hy
  let y := x+h • r
  have h₁ : |(s.q y-s.q x)/h| ≤ s.Q * exp ‖r‖ := by
    have hl := s.lipq.dist_le_mul _ hy _ hx
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hh] at hl
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hl.trans (by
      rw [mul_right_comm, mul_assoc]
      gcongr
      linarith [add_one_le_exp ‖r‖])
  have h₂ : |min h 1 * p.evenSlope h x y - s.d y * ((s.q y-s.q x)/h) / s.q x| ≤
      H * exp ‖r‖ := by
    unfold H
    rw [add_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (lt_min hh zero_lt_one), div_eq_mul_inv, abs_mul, abs_mul]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (min_le_right _ _)).trans
      (ha h hh _ hx r hy)) ?_
    apply (mul_le_mul (mul_le_mul ((hd _ hy).trans (le_abs_self _)) h₁
      (abs_nonneg _) (abs_nonneg _)) ((hc _ hx).trans (le_abs_self _)) (abs_nonneg _)
        (by positivity)).trans_eq
    ring
  have hM := (abs_nonneg _).trans (hm 0 le_rfl)
  have h₃ : |s.m (s.R x/h) * s.m (s.R y/h)| ≤ M^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hm _ (div_nonneg (s.rn x) hh.le)) (hm _ (div_nonneg (s.rn y) hh.le))
      (abs_nonneg _) hM
  have he := gauss_envelope 1 s.cpos h₂ (s.exp_bound hx hh hy) h₃
  simpa only [rowKernel, y, Real.norm_eq_abs, abs_mul, abs_abs, pow_one] using he

theorem rowLimit_zero (x : E) : (∫ r, p.rowLimit x r) = 0 := by
  have he (r : E) : p.rowLimit x (-r) = -p.rowLimit x r := by
    simp only [rowLimit, map_neg, norm_neg]
    ring
  have h := integral_neg_eq_self (μ := MeasureTheory.volume) (p.rowLimit x)
  simp_rw [he, integral_neg] at h
  linarith

variable [IsProbabilityMeasure s.μ]

def rowChange (h : ℝ) (x : s.U) :=
  (residual s.μ (s.P h) x - residual s.μ (p.chartP h) x)/h

theorem rowChange_eq {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (x : s.U) :
    p.rowChange h x = (∫ y in s.U, p.rowKernel h x y) / h^(finrank ℝ E) / Gaussian.mass E := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have hi : Integrable (fun y => p.chartP h (x,y)) s.μ :=
    compact_int ((p.chartP_cont hh).comp (continuous_const.prodMk continuous_id))
  have hj : Integrable (fun y => s.P h (x,y)) s.μ :=
    compact_int ((s.cp hh).comp (continuous_const.prodMk continuous_id))
  rw [rowChange, residual, residual, sub_sub_sub_cancel_left, ← integral_sub hi hj,
    div_div, ← integral_subtype s.compact.measurableSet, μ,
    weighted_integral s.cf.measurable (fun y => (s.fp y).le), ← integral_div, ← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  have hx := s.qp _ x.property
  have hy := s.qp _ y.property
  have hd := s.dp _ y.property
  have hs := scale_pos E hh
  rw [s.P_eq hh]
  change _ = _ / scale E h
  simp only [rowKernel, evenSlope, chartP, f, v, w, min_eq_left hh']
  field_simp
  ring

theorem rowChange_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ x, |p.rowChange h x| ≤ C := by
  obtain ⟨B,hi,hn,hb⟩ := p.rowEnvelope
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  refine ⟨(∫ r, B r) / Gaussian.mass E, div_nonneg (integral_nonneg hn) hm.le, ?_⟩
  intro h hh hh' x
  rw [p.rowChange_eq hh hh', abs_div, abs_of_pos hm, ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (row_bound s.compact.measurableSet hh hi hn
    (hb h hh _ x.property)) hm.le

theorem rowChange_limit (x : s.U) (hx : x.val ∈ interior s.U)
    (hq : DifferentiableAt ℝ s.q x.val) :
    Tendsto (fun h => p.rowChange h x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hi,_,hb⟩ := p.rowEnvelope
  have ht := (row_limit (F := fun h => p.rowKernel h x) s.compact.measurableSet hx hi
    (fun _ hh => (p.rowKernel_cont hh x).measurable) (fun h hh => hb h hh _ x.property)
    (p.rowKernel_limit hx hq)).div_const (Gaussian.mass E)
  rw [p.rowLimit_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h hh hh'
  exact (p.rowChange_eq hh hh' x).symm

end Frame
end NonAffineSinkhorn
