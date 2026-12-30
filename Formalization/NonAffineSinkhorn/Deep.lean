module

public import Formalization.NonAffineSinkhorn.Bulk
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Decay of the chart mass error at each fixed interior point.
Only continuity and strict interior positivity of the depth are used. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn
open Local Model Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E}

namespace Local
variable {m : ℝ → ℝ}

theorem profile_quad (hm : IsProfile m) {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ t : ℝ, a ≤ t → |m (t/h) - 1| ≤ C*h^2 := by
  obtain ⟨c,hc,A,hA,hd⟩ := hm.decay
  refine ⟨A * (2/(c*a)^2), by positivity, ?_⟩
  intro h hh t ht
  have hl := hd (t/h) (div_nonneg (ha.le.trans ht) hh.le)
  have he := pow_div_factorial_le_exp (c*a/h) (by positivity) 2
  norm_num [Nat.factorial] at he
  apply hl.trans
  rw [mul_assoc, neg_mul, exp_neg]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h' : (c*a/h)^2/2 ≤ exp (c*(t/h)) := he.trans (exp_le_exp.mpr (by
    rw [mul_div_assoc]
    gcongr))
  apply le_trans _ (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2/(c*a)^2*h^2))
  field_simp
  exact le_rfl

variable [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 700000 in
theorem flat_deep {U : Set E} (hk : IsCompact U) (hu : U ∈ 𝓝 (0:E))
    {R : E → ℝ} (hr : ContinuousOn R U) (hn : ∀ z ∈ U, 0 ≤ R z)
    (hp : 0 < R 0) (hm : IsProfile m) :
    Tendsto (fun h : ℝ => (1 - m (R 0/h) / scale E h *
        ∫ z in U, m (R z/h) * exp (-‖z‖^2/h^2))/h) (𝓝[>] 0) (𝓝 0) := by
  classical
  have h₀ := mem_of_mem_nhds hu
  have hc := (hr 0 h₀).continuousAt hu
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
    (hc.eventually (lt_mem_nhds (half_lt_self hp))))
  obtain ⟨C,hC,he⟩ := profile_quad hm (half_pos hp)
  obtain ⟨A,hA⟩ := hm.abs_bound
  have hA₀ := (abs_nonneg _).trans (hA 0 le_rfl)
  let K := (A+1)*C + (A^2+1)/δ^2
  have hK : 0 ≤ K := by unfold K; positivity
  let F (h : ℝ) (z : E) := U.indicator
    (fun y => m (R 0/h) * m (R y/h)) (h • z)
  have hb' (h : ℝ) (hh : 0 < h) (z : E) : |1 - F h z| ≤ K*h^2*(1+‖z‖^2) := by
    have hn' : ‖h • z‖ = h*‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    by_cases hlt : ‖h • z‖ < δ
    · obtain ⟨hz,ha⟩ := hb (by simpa only [mem_ball, dist_zero_right] using hlt)
      have h₁ := he h hh (R 0) (half_le_self hp.le)
      have h₂ := he h hh _ (show R 0/2 < R (h • z) from ha).le
      have h₃ := hA (R 0/h) (by positivity)
      unfold F
      rw [indicator_of_mem hz, abs_sub_comm, show m (R 0/h) * m (R (h • z)/h) - 1 =
        m (R 0/h) * (m (R (h • z)/h)-1) + (m (R 0/h)-1) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply (add_le_add (mul_le_mul h₃ h₂ (abs_nonneg _) hA₀) h₁).trans
      rw [show A*(C*h^2)+C*h^2 = (A+1)*C*h^2*1 by ring]
      unfold K
      gcongr <;> linarith [sq_nonneg ‖z‖, show 0 ≤ (A^2+1)/δ^2 by positivity]
    · have hf : |F h z| ≤ A^2 := by
        unfold F
        by_cases hz : h • z ∈ U
        · rw [indicator_of_mem hz, abs_mul, sq]
          exact mul_le_mul (hA _ (by positivity)) (hA _ (div_nonneg (hn _ hz) hh.le))
            (abs_nonneg _) hA₀
        rw [indicator_of_notMem hz, abs_zero]
        exact sq_nonneg A
      have h₁ : δ^2 ≤ h^2 * ‖z‖^2 := by
        rw [← mul_pow, ← hn']
        exact pow_le_pow_left₀ hδ.le (not_lt.mp hlt) _
      apply (abs_sub _ _).trans
      rw [abs_one]
      apply (add_le_add le_rfl hf).trans
      calc
        _ = (A^2+1)/δ^2 * δ^2 := by field_simp; ring
        _ ≤ K * (h^2 * (1+‖z‖^2)) := by
          apply mul_le_mul _ (h₁.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))) (sq_nonneg _) hK
          exact le_add_of_nonneg_left (by positivity)
        _ = _ := (mul_assoc _ _ _).symm
  let G (z : E) := exp (-‖z‖^2)
  have hi : Integrable G := by simpa [G] using Gaussian.gauss_int (E := E) zero_lt_one
  have hg : (∫ z, G z) = Gaussian.mass E := by
    simpa [G, Gaussian.mass] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) zero_lt_one
  let H (z : E) := K * ((1+‖z‖^2) * G z)
  have hH : Integrable H := by
    simpa [H, G, add_mul] using
      (hi.add (poly_two (E := E) zero_lt_one)).const_mul K
  have hM : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  have ht : Tendsto (fun h : ℝ => h*(∫ z, H z)/Gaussian.mass E) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const
      (∫ z, H z)).div_const (Gaussian.mass E))
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hm' : ContinuousOn (fun z => m (R z/h)) U :=
    hm.cont.comp (hr.div_const _) fun z hz => div_nonneg (hn _ hz) hh'.le
  have hf : Measurable (F h) := by
    have hl := (continuousOn_const.mul hm' : ContinuousOn
      (fun y => m (R 0/h) * m (R y/h)) U).measurable_piecewise
        (continuousOn_const (c := (0:ℝ))) hk.measurableSet
    exact hl.comp (by fun_prop : Measurable (fun z : E => h • z))
  have hf' : Integrable (fun z => F h z * G z) := by
    apply (hi.const_mul (A^2)).mono' (hf.mul (by unfold G; fun_prop)).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < G z from exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold F
    by_cases hz : h • z ∈ U
    · rw [indicator_of_mem hz, abs_mul, sq]
      exact mul_le_mul (hA _ (by positivity)) (hA _ (div_nonneg (hn _ hz) hh'.le))
        (abs_nonneg _) hA₀
    rw [indicator_of_notMem hz, abs_zero]
    exact sq_nonneg A
  have heq : m (R 0/h) / scale E h * (∫ z in U, m (R z/h) * exp (-‖z‖^2/h^2)) =
      (∫ z, F h z * G z) / Gaussian.mass E := by
    rw [div_mul_eq_mul_div, scale, ← div_div, ← integral_const_mul,
      scaled_integral hk.measurableSet 0 _ hh']
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    unfold F G
    rw [zero_add]
    by_cases hz : h • z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz, norm_smul, Real.norm_eq_abs, abs_of_pos hh',
        mul_pow, neg_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh'.ne'), mul_assoc]
    rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [heq, show (1:ℝ) = (∫ z, G z) / Gaussian.mass E by rw [hg, div_self hM.ne'],
    ← sub_div, ← integral_sub hi hf', div_right_comm, norm_div, Real.norm_eq_abs (Gaussian.mass E),
    abs_of_pos hM]
  apply div_le_div_of_nonneg_right _ hM.le
  rw [norm_div, Real.norm_eq_abs h, abs_of_pos hh', div_le_iff₀ hh', mul_right_comm,
    ← sq, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hH.const_mul _)
  filter_upwards with z
  rw [← one_sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < G z from exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hb' h hh' z) (exp_pos _).le).trans_eq (by unfold H; ring)

end Local
end NonAffineSinkhorn
