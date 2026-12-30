module

public import Formalization.SinkhornBoundary.TubeArea
public import Formalization.SinkhornBoundary.TubeJacobian
public import Formalization.SinkhornBoundary.RowTaylor

/-! ## Uniform geometric and integral bounds in the collar -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology RealInnerProductSpace NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {p x : E} {k : ℕ} {r t h c : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem collar_closed (U : Set E) (r : ℝ) : IsClosed (collar U r) :=
  isClosed_le (depth_cont U) continuous_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem depth_lip (U : Set E) : LipschitzWith 1 (depth U) := lipschitz_infDist_pt _

namespace Tube

variable (q : Tube U k r)
include q

omit [FiniteDimensional ℝ E] in
theorem shrink (ht : 0 < t) (hl : t ≤ r) : Tube U k t := by
  have hs : tubeSet U t ⊆ tubeSet U r :=
    prod_mono (Icc_subset_Icc (neg_le_neg hl) hl) Subset.rfl
  have hc : collar U t ⊆ collar U r := fun _ hx => le_trans hx hl
  exact ⟨q.opened,q.order,q.regular,q.compact,q.ne,ht,fun _ hz => q.coords _ (hs hz),
    fun _ hz => q.jac _ (hs hz),fun _ hx => q.chart _ (hc hx),fun _ hx => q.normal _ (hc hx),
    fun _ hx => q.smooth _ (hc hx),fun _ hx => q.deriv _ (hc hx)⟩

omit [FiniteDimensional ℝ E] in
theorem strip (hp : p ∈ frontier U) (ht : t ∈ seg r) : (t,p) ∈ tubeSet U r :=
  ⟨⟨(neg_nonpos.mpr q.pos.le).trans ht.1,ht.2⟩,hp⟩

omit [FiniteDimensional ℝ E] in
theorem ray_closure (hp : p ∈ frontier U) (ht : t ∈ seg r) :
    normalRay U (t,p) ∈ closure U := by
  rcases ht.1.eq_or_lt with e|e
  · rw [normalRay,← e,zero_smul,sub_zero]
    exact hp.1
  exact subset_closure ((q.mem_iff (q.strip hp ht)).mpr e)

theorem ray_dist (hp : p ∈ frontier U) (ht : t ∈ seg r) :
    dist (normalRay U (t,p)) p = t := by
  rw [dist_eq_norm,normalRay,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht.1,(regular_normal q.opened q.regular hp).unit,mul_one]

theorem depth_taylor : ∃ A ≥ 0, ∀ x v : E, depth U x + ‖v‖ ≤ r →
    |signedDepth U (x+v) - signedDepth U x + ⟪extendedNormal U x,v⟫| ≤ A*‖v‖^2 := by
  have hk : 2 ≤ (k : WithTop ℕ∞) + 1 := by
    exact_mod_cast (show 2 ≤ k + 1 from Nat.succ_le_succ q.order)
  obtain ⟨A,ha,H⟩ := compact_taylor (f := signedDepth U) q.collar_compact
    (fun y hy => (q.smooth _ hy).of_le hk)
  refine ⟨A,ha,fun x v hx => ?_⟩
  have h : closedBall x ‖v‖ ⊆ collar U r := by
    intro y hy
    have hl := (depth_lip U).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hl
    change depth U y ≤ r
    linarith only [hx,(abs_le.mp hl).2,mem_closedBall.mp hy]
  have hs := (convex_closedBall x ‖v‖).segment_subset (mem_closedBall_self (norm_nonneg v))
    (show x+v ∈ closedBall x ‖v‖ by simp [mem_closedBall,dist_eq_norm])
  have he := H x (x+v) (hs.trans h)
  rw [add_sub_cancel_left,Real.norm_eq_abs,(q.deriv _ (h (mem_closedBall_self (norm_nonneg v)))).fderiv,
    depthDifferential,neg_apply,innerSL_apply_apply,sub_neg_eq_add] at he
  exact he

theorem jacobian_bound : ∃ B ≥ 0, ∀ z ∈ tubeSet U r, |tubeJacobian U z| ≤ B := by
  have hc : ContinuousOn (tubeJacobian U) (tubeSet U r) :=
    fun _ hz => (tubeJacobian_cont q.opened q.regular hz.2).continuousWithinAt
  obtain ⟨B,hB⟩ := q.strip_compact.exists_bound_of_continuousOn hc
  obtain ⟨p,hp⟩ := q.ne
  exact ⟨B,(norm_nonneg _).trans (hB _ (q.strip hp (left_mem_Icc.mpr q.pos.le))),hB⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem estimate (hb : Bornology.IsBounded U) {g G : E → ℝ} {A B : ℝ}
    (hg : ContinuousOn g (closure U)) (hG : Integrable G (surfaceMeasure U))
    (hi : ∀ p ∈ frontier U,
      |(∫ t in Icc 0 r, tubeJacobian U (t,p)*g (normalRay U (t,p))) - G p| ≤ A)
    (he : ∀ x ∈ U \ collar U r, |g x| ≤ B) :
    |(∫ x in U, g x) - (∫ p, G p ∂surfaceMeasure U)| ≤
      A*(surfaceMeasure U).real univ + B*volume.real (U \ collar U r) := by
  let := surface_finite q.opened hb q.regular
  have hu : IntegrableOn g U := (hg.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hv := hg.mono (inter_subset_right (s := collar U r))
  have hj := (q.inside_integrable hb hv).integral_prod_right
  rw [← integral_inter_add_sdiff (collar_closed U r).measurableSet hu,inter_comm,
    q.inside_iterated hb hv,add_sub_right_comm,← integral_sub hj hG]
  apply (abs_add_le _ _).trans
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact add_le_add (norm_integral_le_of_norm_le_const ((surface_ae U).mono hi))
    (norm_setIntegral_le_of_norm_le_const (f := g) (s := U \ collar U r)
      ((measure_mono (sdiff_subset.trans subset_closure)).trans_lt hb.isCompact_closure.measure_lt_top) he)

theorem depth_integral (hb : Bornology.IsBounded U) (hc : 0 < c) :
    ∃ A ≥ 0, ∀ h : ℝ, 0 < h → (∫ x in U, exp (-c*(depth U x/h))) ≤ A*h := by
  obtain ⟨B,hB,hj⟩ := q.jacobian_bound
  have hr := q.pos
  refine ⟨B/c*(surfaceMeasure U).real univ + 1/(c*r)*volume.real (U \ collar U r),
    by positivity,fun h hh => ?_⟩
  let g := fun x => exp (-c*(depth U x/h))
  have hg : Continuous g := continuous_exp.comp (continuous_const.mul ((depth_cont U).div_const h))
  have hi (p : E) (hp : p ∈ frontier U) :
      |(∫ t in Icc 0 r, tubeJacobian U (t,p)*g (normalRay U (t,p))) - 0| ≤ B*(h*(1/c)) := by
    let w := fun s => exp (-c*s)
    have hw : IntegrableOn w (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) _
    have hl : (∫ s, w s ∂dx (r/h)) ≤ 1/c := by
      apply (setIntegral_mono_set hw (.of_forall fun _ => (exp_pos _).le)
        (show seg (r/h) ≤ᵐ[volume] Ici 0 from .of_forall fun _ hx => hx.1)).trans
      unfold w
      rw [integral_Ici_eq_integral_Ioi,integral_exp_mul_Ioi (neg_lt_zero.mpr hc)]
      simp
    have hm : Integrable (fun t => w (t/h)) (dx r) :=
      ContinuousOn.integrableOn_Icc (by unfold w; fun_prop)
    rw [sub_zero,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (hm.const_mul B) ?_).trans
    · rw [integral_const_mul,seg_scale hr.le hh w]
      gcongr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hz := q.strip hp ht
    rw [Real.norm_eq_abs,abs_mul,show g (normalRay U (t,p)) = w (t/h) by
      simp only [g,w,q.depth_eq hz,abs_of_nonneg ht.1],abs_of_pos (show 0 < w (t/h) from exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hj _ hz) (exp_pos _).le
  have he (x : E) (hx : x ∈ U \ collar U r) : |g x| ≤ 1/(c*r)*h := by
    have hx' : r < depth U x := lt_of_not_ge hx.2
    have ht : -c*(depth U x/h) ≤ -(c*r)/h := by
      rw [← mul_div_assoc,neg_mul]
      gcongr
    rw [abs_of_pos (show 0 < g x from exp_pos _)]
    exact (exp_le_exp.mpr ht).trans (by simpa using exp_tail_pow (mul_pos hc hr) hh 1)
  have H := q.estimate hb hg.continuousOn (integrable_zero _ _ _) hi he
  simp only [Pi.zero_apply,integral_zero,sub_zero] at H
  exact (le_abs_self _).trans (H.trans_eq (by ring))

theorem collar_volume (hb : Bornology.IsBounded U) :
    ∃ A ≥ 0, ∀ t : ℝ, 0 < t → volume.real (U ∩ collar U t) ≤ A*t := by
  obtain ⟨B,hB,h⟩ := q.depth_integral hb zero_lt_one
  refine ⟨exp 1*B,by positivity,fun t ht => ?_⟩
  let g := fun x => exp (-1*(depth U x/t))
  have hg : Continuous g := continuous_exp.comp (continuous_const.mul ((depth_cont U).div_const t))
  have hi : IntegrableOn g U := (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure
  have hv := setIntegral_mono_set hi (.of_forall fun x => (exp_pos _).le)
    (show U ∩ collar U t ≤ᵐ[volume] U from .of_forall fun _ hx => hx.1)
  have he : (∫ _ in U ∩ collar U t, (1:ℝ)) ≤ ∫ x in U ∩ collar U t, exp 1*g x := by
    apply setIntegral_mono_on (integrableOn_const
      ((measure_mono (inter_subset_left.trans subset_closure)).trans_lt
        hb.isCompact_closure.measure_lt_top).ne) ((hi.mono_set inter_subset_left).const_mul _)
        (q.opened.measurableSet.inter (collar_closed _ _).measurableSet)
    intro x hx
    rw [show exp 1 * g x = exp (1 + -1*(depth U x/t)) from (exp_add _ _).symm]
    exact one_le_exp_iff.mpr (by linarith only [(div_le_one ht).mpr (show depth U x ≤ t from hx.2)])
  rw [setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (hv.trans (h t ht)) (exp_pos _).le).trans_eq
    (mul_assoc _ _ _).symm)

end Tube
end SinkhornBoundary
