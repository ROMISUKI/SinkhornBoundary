module

public import Formalization.NonAffineSinkhorn.Frozen
public import Formalization.NonAffineSinkhorn.Mismatch
public import Formalization.NonAffineSinkhorn.Residual

/-! The second limit in the skew correction. As the cover shrinks, the
finite combination of frozen Gaussian fluxes attains arbitrarily small
quadratic error in the inverse density of the limiting kernel. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Local Model NonAffineSinkhorn.Stream Cubes
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {s : Model E} {e : ℝ} {g : E → ℝ}

theorem Stream.wick_bound {a v t A B : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ A) (hb : 0 ≤ B) (hv : |v| ≤ B*t) :
    |wick a v| ≤ (6*B^3 + 3*A*B/2) * exp t := by
  have hA := (abs_nonneg _).trans ha
  have he := pow_div_factorial_le_exp t ht 3
  norm_num [Nat.factorial] at he
  have he' : t ≤ exp t := by linarith [add_one_le_exp t]
  apply (abs_sub _ _).trans
  rw [abs_pow, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (add_le_add (pow_le_pow_left₀ (abs_nonneg _) hv 3)
    (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ha
      (by norm_num : (0:ℝ) ≤ 3)) hv (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))).trans
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^3),
    mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ A*B)]

namespace Frame
variable (p : Frame s) (b : OrthonormalBasis ι ℝ E)

theorem polynomial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ s.U, ∀ r : E,
    |p.polynomial b t z r| ≤ C * exp ‖r‖ := by
  obtain ⟨D,hd⟩ := s.compact.exists_bound_of_continuousOn p.ca.continuousOn
  choose M hM using fun i => s.compact.exists_bound_of_continuousOn
    (p.coefficient_cont b i).continuousOn
  let A (i : Idx ι) := 2 * |⟪dirs b i,dirs b i⟫|
  let B (i : Idx ι) := 2 * ‖dirs b i‖ * |D|
  let C (i : Idx ι) := |M i| * (6*B i^3 + 3*A i*B i/2)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun _ _ => by unfold C A B; positivity), ?_⟩
  intro t ht z hz r
  have ht' : |1+t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  rw [polynomial, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have ha : |(1+t)*⟪dirs b i,dirs b i⟫| ≤ A i := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
  have hb : |(1+t)*⟪dirs b i,p.A z r⟫| ≤ B i * ‖r‖ := by
    rw [abs_mul]
    have h := ((p.A z).toContinuousLinearMap.le_opNorm r).trans
      (mul_le_mul_of_nonneg_right ((hd _ hz).trans (le_abs_self _)) (norm_nonneg _))
    apply (mul_le_mul ht' ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h
      (norm_nonneg _))) (abs_nonneg _) (by norm_num)).trans_eq
    unfold B
    ring
  unfold C
  rw [abs_mul, mul_assoc |M i|]
  exact mul_le_mul ((hM i _ hz).trans (le_abs_self _))
    (wick_bound (norm_nonneg _) ha (by unfold B; positivity) hb) (abs_nonneg _) (abs_nonneg _)

def approx (a : Mesh s.U (s.radius e) g) (x r : E) :=
  a.avg x (fun z => p.frozen b e z r)

def squareError (a : Mesh s.U (s.radius e) g) (x r : E) :=
  (p.frozen b 0 x r - p.approx b a x r)^2 / s.flat x r

theorem approx_cont (a : Mesh s.U (s.radius e) g) : Continuous (uncurry (p.approx b a)) := by
  unfold uncurry approx Mesh.avg
  apply continuous_finsetSum
  intro z _
  have hc : Continuous (fun v : E × E => (e,z,v.2)) := by fun_prop
  have hf := (p.frozen_cont b).comp hc
  simp only [comp_def] at hf
  have hη : Continuous (fun v : E × E => a.η z v.1) := (a.smooth z).continuous.comp continuous_fst
  exact (hη.pow 2).mul hf

theorem approx_limit (hg : support g = interior s.U) (A : ∀ e, Mesh s.U (s.radius e) g)
    {x : E} (hx : x ∈ interior s.U) (r : E) :
    Tendsto (fun t => p.approx b (A t) x r) (𝓝[>] 0) (𝓝 (p.frozen b 0 x r)) := by
  have hc : Continuous (fun v : ℝ × E => (v.1,v.2,r)) := by fun_prop
  have hf := (p.frozen_cont b).comp hc
  exact Mesh.avg_limit (F := fun e z => p.frozen b e z r) s.radius_limit A
    (interior_subset hx) (show x ∈ support g by rwa [hg]) hf.continuousAt

theorem error_dom {C m : ℝ} (hC : 0 ≤ C)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ s.U, ∀ r : E, |p.polynomial b t z r| ≤ C * exp ‖r‖)
    (hm : 0 < m) (hd : ∀ z ∈ s.U, m ≤ s.dq z)
    (a : Mesh s.U (s.radius e) g) (he : 0 < e) (he' : e ≤ 1)
    {x : E} (hx : x ∈ s.U) (r : E) :
    ‖p.squareError b a x r‖ ≤
      (2*C)^2 / m^2 * exp (2^2 / (2*s.c)) * exp (-(s.c/2)*‖r‖^2) := by
  let Q := ‖p.A x r‖^2
  have hq : s.c * ‖r‖^2 ≤ Q := (s.elliptic x hx r).trans_eq (p.metric _ hx _)
  have hf : |p.frozen b 0 x r| ≤ C * exp ‖r‖ * exp (-Q) := by
    rw [frozen, abs_mul, abs_of_pos (exp_pos _), add_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (hc 0 (left_mem_Icc.mpr zero_le_one) _ hx _) (exp_pos _).le
  have ha : |p.approx b a x r| ≤ C * exp ‖r‖ * exp (-Q) := by
    apply a.avg_bound (by positivity)
    intro z hz h
    rw [frozen, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hc e ⟨he.le,he'⟩ z hz r)
      (exp_le_exp.mpr (neg_le_neg (p.quadratic_gap he hx hz h r))) (exp_pos _).le (by positivity)
  have hs := (abs_sub _ _).trans (add_le_add hf ha)
  rw [squareError, Real.norm_eq_abs, abs_div, abs_of_pos (s.flat_pos hx r), abs_pow,
    flat, (s.deriv _ hx).fderiv, p.metric _ hx]
  apply (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (by positivity : 0 < m^2 * exp (-Q))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hd x hx) 2) (exp_pos _).le)).trans
  calc
    _ = (2*C)^2/m^2 * exp (2*‖r‖-Q) := by
      rw [exp_sub, two_mul ‖r‖, exp_add, exp_neg]
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      linarith only [hq, linear_gauss ‖r‖ 2 s.cpos]

variable [MeasurableSpace E] [BorelSpace E]

theorem error_meas (a : Mesh s.U (s.radius e) g) : Measurable (uncurry (p.squareError b a)) := by
  have hc : Continuous (fun v : E × E => ((0:ℝ),v)) := by fun_prop
  have hd := s.cdq
  have ht := s.smooth.continuous_fderiv (by norm_num)
  have hf : Continuous (uncurry s.flat) := by unfold uncurry flat; fun_prop
  exact ((((p.frozen_cont b).comp hc).sub (p.approx_cont b a)).pow 2).measurable.div hf.measurable

theorem error_eq (a : Mesh s.U (s.radius e) g) :
    (∫ x in s.U, ∫ r, s.errLimit (p.approx b a) x r) =
      ∫ x in s.U, ∫ r, p.squareError b a x r := by
  apply integral_congr_ae
  filter_upwards [interior_ae s.compact s.convex] with x hx
  apply integral_congr_ae
  filter_upwards with r
  have he : p.frozen b 0 x r = s.flat x r * W s.φ s.j x r := by
    rw [p.frozen_zero b hx, flat, dq, (s.deriv _ (interior_subset hx)).fderiv,
      p.metric _ (interior_subset hx)]
  have := s.flat_pos (interior_subset hx) r
  rw [squareError, he, errLimit]
  field_simp

theorem error_limit (hg : support g = interior s.U) (A : ∀ e, Mesh s.U (s.radius e) g) :
    Tendsto (fun t => (∫ x in s.U, ∫ r, s.errLimit (p.approx b (A t)) x r)/Gaussian.mass E)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := p.polynomial_bound b
  obtain ⟨m,hm,_,_,hd⟩ := s.dq_bounds
  let B (r : E) := (2*C)^2 / m^2 * exp (2^2/(2*s.c)) * exp (-(s.c/2)*‖r‖^2)
  have hi : Integrable B := (Gaussian.gauss_int (half_pos s.cpos)).const_mul _
  let _ : IsFiniteMeasure (MeasureTheory.volume.restrict s.U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact s.compact.measure_lt_top⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have hl : Tendsto (fun t => ∫ x in s.U, ∫ r, p.squareError b (A t) x r)
      (𝓝[>] 0) (𝓝 (∫ _ in s.U, ∫ _ : E, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ r, B r)
    · exact Eventually.of_forall fun t =>
        (p.error_meas b (A t)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards [ht] with t hh
      filter_upwards [ae_restrict_mem s.compact.measurableSet] with x hx
      exact norm_integral_le_of_norm_le hi
        (ae_of_all _ (p.error_dom b hC hc hm (fun _ hz => (hd _ hz).1) (A t) hh.1 hh.2 hx))
    · exact integrable_const _
    · filter_upwards [interior_ae s.compact s.convex] with x hx
      apply tendsto_integral_filter_of_dominated_convergence B
      · exact Eventually.of_forall fun t => ((p.error_meas b (A t)).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · filter_upwards [ht] with t hh
        exact ae_of_all _ (p.error_dom b hC hc hm (fun _ hz => (hd _ hz).1) (A t)
          hh.1 hh.2 (interior_subset hx))
      · exact hi
      · filter_upwards with r
        simpa only [squareError, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] using
          (((p.approx_limit b hg A hx r).const_sub (p.frozen b 0 x r)).pow 2).div_const (s.flat x r)
  simp_rw [p.error_eq b]
  simpa using hl.div_const (Gaussian.mass E)

end Frame

namespace Model
variable [MeasurableSpace E] [BorelSpace E] (s : Model E) [IsProbabilityMeasure s.μ]

theorem approximate_skew {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ J : s.U × s.U → ℝ, Continuous J ∧
      (∀ x, (∫ y, J (x,y) ∂s.μ) = 0) ∧ (∀ x, (∫ y, J (y,x) ∂s.μ) = 0) ∧
      (∀ z, |J z| ≤ B*h*s.P h z) ∧ mismatch s.μ (s.P h) J (s.V h)/h^2 < δ := by
  let p := s.frame
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨g,hg,hd⟩ := Mesh.choose_weight s.U
  let A (e : ℝ) := (Mesh.exists_of_compact s.compact (s.radius_pos e) hg hd).some
  obtain ⟨e,he,hl⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    ((p.error_limit b hg A).eventually (gt_mem_nhds hδ))).exists
  obtain ⟨F,hF⟩ := p.mesh_flow b (A e) he
  obtain ⟨B,_,hb⟩ := hF.correction_bound
  refine ⟨B,?_⟩
  filter_upwards [self_mem_nhdsWithin, hF.mismatch_limit.eventually (gt_mem_nhds hl)] with h hh hδ'
  exact ⟨_, hF.correction_cont hh, fun x => (hF.correction_margins hh x).1,
    fun x => (hF.correction_margins hh x).2, hb h hh, hδ'⟩

end Model
end NonAffineSinkhorn
