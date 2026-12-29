module

public import Formalization.NonAffineSinkhorn.Frame
public import Formalization.NonAffineSinkhorn.Energy

/-! The order-two correction from symmetrization and volume change.
The comparison Gaussian and the original kernel are both integrated in
the source variable y; their common moving indicator is never differentiated. -/
@[expose] public noncomputable section
open Real Module Set Function Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Frame
open Chart Local Jacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Model E} (p : Frame s)

def ray (x r : E) (h : ℝ) := p.B x (s.T (x+h • r))
def coeff (x r : E) :=
  let D := entries (finBasis ℝ E) (fderiv ℝ (p.L x) x r)
  (D*D).trace/8 - ‖iteratedDeriv 2 (p.ray x r) 0‖^2/16

def evenSlope (h : ℝ) (x y : E) :=
  (p.J x y * exp (-‖p.k x y‖^2/h^2) - s.d y)/h^2
def evenKernel (h : ℝ) (x y : E) :=
  wgt s.m s.R (fun z => s.d z*s.q z^2) h x * s.m (s.R y / h) *
    p.evenSlope h x y * exp (-symCost id s.T (x,y)/h^2)
def evenLimit (x r : E) :=
  s.d x * s.q x^2 * (s.d x * p.coeff x r) * exp (-‖p.A x r‖^2)

theorem ray_smooth (x r : E) : ContDiff ℝ 2 (p.ray x r) := by
  have ht := s.smooth
  unfold ray
  fun_prop

theorem ray_eq {x : E} (hx : x ∈ s.U) (r : E) (h : ℝ) :
    p.k x (x+h • r) =
      (1/2:ℝ) • (p.ray x r h - p.ray x r 0 - h • deriv (p.ray x r) 0) := by
  have ha : HasDerivAt (fun t : ℝ => x+t • r) r 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const r).const_add x
  have hb : HasDerivAt (fun t : ℝ => s.T (x+t • r)) (s.M x r) 0 := by
    have e : HasFDerivAt s.T (s.M x) (x+(0:ℝ) • r) := by simpa using s.deriv x hx
    exact e.comp_hasDerivAt _ ha
  have e : HasDerivAt (p.ray x r) (p.B x (s.M x r)) 0 :=
    (p.B x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hb
  rw [e.deriv, p.factor x hx]
  simp only [k, delta, ray, add_sub_cancel_left, zero_smul, add_zero, map_smul, map_sub]

theorem delta_small {x : E} (hx : x ∈ s.U) (r : E) :
    Tendsto (fun h : ℝ => ‖p.k x (x+h • r)‖^2/h^2) (𝓝[>] 0) (𝓝 0) := by
  have hb := ((s.deriv x hx).hasLineDerivAt r).tendsto_slope_zero_right
  have h₁ := (p.B x).continuous.continuousAt.tendsto.comp hb
  rw [p.factor x hx] at h₁
  have h₂ := ((h₁.sub_const (p.A x r)).const_smul (1/2:ℝ)).norm.pow 2
  rw [sub_self, smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h₂
  apply h₂.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have he : h ≠ 0 := (show 0 < h from hh).ne'
  have e : (1/2:ℝ) • (p.B x (h⁻¹ • (s.T (x+h • r)-s.T x)) - p.A x r) =
      h⁻¹ • p.k x (x+h • r) := by
    rw [k, delta, add_sub_cancel_left, map_smul, map_smul, smul_comm h⁻¹,
      smul_sub h⁻¹, inv_smul_smul₀ he]
  rw [Function.comp_apply, e]
  simp only [norm_smul, norm_inv, mul_pow, Real.norm_eq_abs,
    inv_pow, sq_abs, div_eq_inv_mul]

theorem matrix_slope (x r : E) (hx : x ∈ s.U) :
    let L := fun h : ℝ => entries (finBasis ℝ E) (p.L x (x+h • r))
    Tendsto L (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ => h⁻¹ • (L h - 1)) (𝓝[>] 0)
        (𝓝 (entries (finBasis ℝ E) (fderiv ℝ (p.L x) x r))) := by
  intro F
  let b := finBasis ℝ E
  have he : entries b (p.L x x) = 1 := by
    rw [p.diag hx]
    exact LinearMap.toMatrix_id b
  have hL : ContDiff ℝ 1 (p.L x) :=
    contDiff_const.clm_comp (s.smooth.fderiv_right (m := 1) (by norm_num))
  have hd := (((hL.differentiable one_ne_zero x).hasFDerivAt).hasLineDerivAt
    r).tendsto_slope_zero_right
  have hm := (entries b).continuous_of_finiteDimensional
  constructor
  · rw [← he]
    exact (hm.tendsto _).comp ((hL.continuous.tendsto x).comp (move x r))
  · apply ((hm.tendsto _).comp hd).congr
    intro h
    rw [comp_apply, map_smul, map_sub, he]

set_option maxHeartbeats 700000 in
theorem slope_limit {x : E} (hx : x ∈ interior s.U) (r : E) :
    Tendsto (fun h : ℝ => p.evenSlope h x (x+h • r)) (𝓝[>] 0)
      (𝓝 (s.d x * p.coeff x r)) := by
  have hx' := interior_subset hx
  let b := finBasis ℝ E
  let F := fun h : ℝ => entries b (p.L x (x+h • r))
  have hF : Tendsto F (𝓝[>] 0) (𝓝 1) := (p.matrix_slope x r hx').1
  have hmid : Tendsto (fun h => mid (F h)) (𝓝[>] 0) (𝓝 1) := by
    simpa [mid] using (tendsto_const_nhds (x := (1 : Mat (Fin (finrank ℝ E))))).add
      ((hF.sub (tendsto_const_nhds (x := 1))).const_smul (1/2:ℝ))
  have hv := Chord.midpoint_limit hF (p.matrix_slope x r hx').2 (p.ray_smooth x r)
  dsimp only at hv
  have hj : Tendsto (fun h : ℝ => p.J x (x+h • r)) (𝓝[>] 0) (𝓝 (s.d x)) := by
    rw [← p.J_diag hx']
    have hc : Continuous (p.J x) := p.cJ.comp (continuous_const.prodMk continuous_id)
    exact (hc.tendsto x).comp (move x r)
  have ht := (hj.mul (p.delta_small hx' r).neg.rexp).mul hv
  rw [neg_zero, exp_zero, mul_one] at ht
  apply ht.congr'
  filter_upwards [(move x r).eventually (mem_interior_iff_mem_nhds.mp hx),
    (det_limit hF).eventually_const_lt zero_lt_one,
    (det_limit hmid).eventually_const_lt zero_lt_one] with h hy hf hm
  let y := x+h • r
  have he : ratio (F h) = s.d y / p.J x y := by
    have ha := correction_formula b (fderiv ℝ s.T y) (p.volume x hx')
    change correction _ _ _ = √|(F h).det| / |(mid (F h)).det| at ha
    rw [abs_of_pos hf, abs_of_pos hm, correction] at ha
    rw [J, s.det _ hy, ← (s.deriv y hy).fderiv]
    exact ha.symm
  have hn : p.J x y ≠ 0 := by
    rw [J, (s.deriv y hy).fderiv]
    exact abs_ne_zero.mpr (slope_nondegenerate (p.pair x hx') fun v =>
      (mul_nonneg s.cpos.le (sq_nonneg _)).trans (s.elliptic _ hy v))
  have alg (a d z h : ℝ) (ha : a ≠ 0) :
      a * exp (-z) * ((1-d/a*exp z)/h^2) = (a * exp (-z)-d)/h^2 := by
    rw [Real.exp_neg, ← mul_div_assoc]
    congr 1
    field_simp
  rw [← p.ray_eq hx' r, he, evenSlope, neg_div]
  exact alg _ _ _ _ hn

theorem scalar_bound {J d D k A C h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hJ : |J-d| ≤ A*(h*r)^2) (hk : |k| ≤ C*(h*r)^2) (hD : |d| ≤ D) :
    |(J * exp (-k^2/h^2) - d)/h^2| ≤ (2*A + 24*D*C^2) * exp r := by
  have ht : exp (-k^2/h^2) ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  have he : |exp (-k^2/h^2)-1| ≤ k^2/h^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ht)]
    have := add_one_le_exp (-k^2/h^2)
    rw [neg_div] at this ⊢
    linarith
  have hb : |J * exp (-k^2/h^2) - d| ≤ A*(h*r)^2 + D*((C*(h*r)^2)^2/h^2) := by
    rw [show J * exp (-k^2/h^2) - d = (J-d)*exp (-k^2/h^2)+d*(exp (-k^2/h^2)-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (exp_pos _), abs_mul]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ht).trans hJ)
      (mul_le_mul hD (he.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))) (abs_nonneg _)
        ((abs_nonneg _).trans hD))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hk 2
  have hd := (abs_nonneg _).trans hD
  rw [abs_div, abs_of_pos (pow_pos hh 2)]
  apply (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans
  rw [show (A*(h*r)^2 + D*((C*(h*r)^2)^2/h^2))/h^2 = A*r^2 + D*C^2*r^4
    by field_simp]
  have h2 := pow_div_factorial_le_exp r hr 2
  have h4 := pow_div_factorial_le_exp r hr 4
  norm_num [Nat.factorial] at h2 h4
  linarith only [mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ D*C^2 by positivity)]

theorem slope_bound : ∃ H : ℝ, 0 ≤ H ∧ ∀ h : ℝ, 0 < h → ∀ x ∈ s.U,
    ∀ r : E, x+h • r ∈ s.U → |p.evenSlope h x (x+h • r)| ≤ H * exp ‖r‖ := by
  obtain ⟨A,hA,ha⟩ := p.J_bound
  obtain ⟨C,_,hc⟩ := p.delta_bound
  obtain ⟨D,hd⟩ := s.compact.exists_bound_of_continuousOn s.cd.continuousOn
  refine ⟨2*A + 24*|D| * C^2, by positivity, fun h hh x hx r hy => ?_⟩
  have he : ‖x+h • r-x‖ = h*‖r‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  apply scalar_bound hh (norm_nonneg _) hA
  · rw [← he]
    exact ha _ hx _ hy
  · rw [← he, abs_of_nonneg (norm_nonneg _)]
    exact hc _ hx _ hy
  · exact (hd _ hy).trans (le_abs_self _)

theorem kernel_limit {x : E} (hx : x ∈ interior s.U) (r : E) :
    Tendsto (fun h : ℝ => p.evenKernel h x (x+h • r)) (𝓝[>] 0)
      (𝓝 (p.evenLimit x r)) := by
  have hr := profile_limit s.profile s.cr.continuousAt (s.rp x hx)
  have hx₀ : Tendsto (fun h : ℝ => s.m (s.R x/h)) (𝓝[>] 0) (𝓝 1) := by simpa using hr 0
  have hx' := interior_subset hx
  have he := (sym_limit (s.deriv x hx').differentiableAt r).neg.rexp
  rw [(s.deriv x hx').fderiv, p.metric _ hx'] at he
  simpa only [evenKernel, evenLimit, wgt, mul_one, neg_div] using
    ((((hx₀.const_mul (s.d x*s.q x^2)).mul (hr r)).mul (p.slope_limit hx r)).mul he)

variable [MeasurableSpace E] [BorelSpace E]

theorem even_integral :
    Tendsto (fun h => (∫ x in s.U, ∫ y in s.U, p.evenKernel h x y) / h^(finrank ℝ E))
      (𝓝[>] 0) (𝓝 (∫ x in s.U, ∫ r, p.evenLimit x r)) := by
  obtain ⟨H,hH,hb⟩ := p.slope_bound
  obtain ⟨M,hM⟩ := s.profile.abs_bound
  obtain ⟨D,hD⟩ := s.compact.exists_bound_of_continuousOn
    (s.cd.mul (s.cq.pow 2)).continuousOn
  apply pair_limit s.compact ((Gaussian.gauss_int (E := E) (half_pos s.cpos)).const_mul
    (|D| * |M| * |M| * H^1 * exp (0 + ((1:ℕ):ℝ)^2/(2*s.c)))) (fun _ => by positivity)
  · intro h hh
    have hm : Continuous (fun x => s.m (s.R x / h)) := s.profile.cont.comp_continuous
      (s.cr.div_const _) fun x => div_nonneg (s.rn x) hh.le
    have hw : Continuous (wgt s.m s.R (fun z => s.d z*s.q z^2) h) :=
      (s.cd.mul (s.cq.pow 2)).mul hm
    have hk : Continuous (uncurry (p.evenSlope h)) :=
      ((p.cJ.mul (((p.ck.norm.pow 2).neg.div_const _).rexp)).sub
        (s.cd.comp continuous_snd)).div_const _
    have ht := s.smooth.continuous
    have hn : Continuous (uncurry (p.evenKernel h)) :=
      (((hw.comp continuous_fst).mul (hm.comp continuous_snd)).mul hk).mul
        (by unfold symCost; fun_prop)
    exact hn.measurable
  · intro h hh x hx r hy
    have hu : |wgt s.m s.R (fun z => s.d z*s.q z^2) h x * s.m (s.R (x+h • r)/h)| ≤
        |D| * |M| * |M| := by
      have hm (z : E) : |s.m (s.R z/h)| ≤ |M| :=
        (hM _ (div_nonneg (s.rn z) hh.le)).trans (le_abs_self _)
      rw [wgt, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul ((hD _ hx).trans (le_abs_self _)) (hm x)
        (abs_nonneg _) (abs_nonneg _)) (hm _) (abs_nonneg _) (by positivity)
    have he : -symCost id s.T (x,x+h • r)/h^2 ≤ 0-s.c*‖r‖^2 := by
      have ht := s.lower _ hx _ hy
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at ht
      rw [div_le_iff₀ (by positivity : 0 < h^2)]
      linarith only [ht]
    have h₁ := gauss_envelope 1 s.cpos (hb h hh _ hx r hy) he hu
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs, pow_one, evenKernel] using h₁
  · filter_upwards [interior_ae s.compact s.convex] with x hx
    exact ⟨hx, p.kernel_limit hx⟩

end NonAffineSinkhorn.Frame
