module
public import Formalization.SinkhornBoundary.Supplement.NormalChart

/-! A uniform two-sided tubular neighbourhood. A C^(k+1) defining
function gives a C^k nearest-point map and a C^(k+1) signed distance. -/
@[expose] public noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x p : E} {k : ℕ} {r t : ℝ}

theorem unit (ho : IsOpen U) (hd : RegularBoundary U) (h : (frontier U).Nonempty) (x : E) :
    ‖direction U x‖ = 1 := (regular_normal ho hd (nearest h x).1).unit

theorem dir_perp (ho : IsOpen U) (hd : RegularBoundary U) (h : (frontier U).Nonempty)
    (hx : DifferentiableAt ℝ (direction U) x) (v : E) :
    ⟪direction U x,fderiv ℝ (direction U) x v⟫ = 0 := by
  have he : (fun y ↦ ⟪direction U y,direction U y⟫) = fun _ ↦ (1:ℝ) := by
    funext y
    rw [real_inner_self_eq_norm_sq,unit ho hd h,one_pow]
  have hr := fderiv_inner_apply ℝ hx hx v
  rw [he,fderiv_const_apply,zero_apply,real_inner_comm (direction U x) _] at hr
  linarith

theorem foot_perp (ho : IsOpen U) (hd : RegularBoundary U) (h : (frontier U).Nonempty)
    (hx : DifferentiableAt ℝ (foot U) x) (v : E) :
    ⟪direction U x,fderiv ℝ (foot U) x v⟫ = 0 := by
  have hp := (nearest h x).1
  obtain ⟨F,hf,hn,he⟩ := hd _ hp
  have hu : F ∘ foot U =ᶠ[𝓝 x] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [hx.continuousAt.eventually (defining_frontier ho hf hn he)] with y hy
    exact hy.mp (nearest h y).1
  have ht := hu.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hf.differentiableAt (by norm_num)) hx,fderiv_const_apply] at ht
  have hw : fderiv ℝ F (foot U x) (fderiv ℝ (foot U) x v) = 0 :=
    DFunLike.congr_fun ht v
  rw [direction,Function.comp_apply,(chart_outward ho hp hf hn he).normal_eq,normal_pair,
    hw,mul_zero,neg_zero]

theorem depth_deriv (ho : IsOpen U) (hd : RegularBoundary U) (h : (frontier U).Nonempty)
    (hf : DifferentiableAt ℝ (foot U) x) (hs : DifferentiableAt ℝ (depth U) x)
    (hn : DifferentiableAt ℝ (direction U) x) :
    HasFDerivAt (depth U) (-(innerSL ℝ (direction U x))) x := by
  have hh : foot U - depth U • direction U = id := funext (recover ho hd h)
  have he := (hf.hasFDerivAt.sub (hs.hasFDerivAt.smul hn.hasFDerivAt)).fderiv
  rw [hh,fderiv_id] at he
  convert hs.hasFDerivAt using 1
  ext v
  have ht := congrArg (fun D : E →L[ℝ] E ↦ ⟪direction U x,D v⟫) he
  simp only [ContinuousLinearMap.id_apply,sub_apply,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    inner_sub_right,inner_add_right,real_inner_smul_right,foot_perp ho hd h hf,
    dir_perp ho hd h hn,real_inner_self_eq_norm_sq,unit ho hd h] at ht
  rw [neg_apply,innerSL_apply_apply]
  linarith only [ht]

theorem depth_reg (ho : IsOpen U) (hd : Boundary k U) (hk : 1 ≤ k)
    (hp : p ∈ frontier U) : ContDiffAt ℝ (k+1) (depth U) p := by
  obtain ⟨hf,hs,hn,_⟩ := local_coords ho hd hk hp
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  let D := fun x ↦ -(innerSL ℝ (direction U x))
  have hc : ContDiffAt ℝ k D p :=
    ((show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ).contDiff.contDiffAt.comp p hn).neg
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨D,⟨{y | HasFDerivAt (depth U) (D y) y},?_,
    fun y hy ↦ hy⟩,hc⟩
  filter_upwards [hf.eventually (by simp),hs.eventually (by simp),hn.eventually (by simp)]
    with y hy hys hyn
  exact depth_deriv ho (hd.regular hk) ⟨p,hp⟩ (hy.differentiableAt hk')
    (hys.differentiableAt hk') (hyn.differentiableAt hk')

structure Tube (k : ℕ) (U : Set E) (r : ℝ) : Prop where
  pos : 0 < r
  order : 1 ≤ k
  opened : IsOpen U
  regular : RegularBoundary U
  compact : IsCompact (frontier U)
  ne : (frontier U).Nonempty
  proj : ∀ x, |depth U x| < r → ContDiffAt ℝ k (foot U) x
  normal : ∀ x, |depth U x| < r → ContDiffAt ℝ k (direction U) x
  smooth : ∀ x, |depth U x| < r → ContDiffAt ℝ (k+1) (depth U) x
  inverse : ∀ p ∈ frontier U, ∀ t, |t| < r →
    foot U (along U p t) = p ∧ depth U (along U p t) = t

theorem tubular (ho : IsOpen U) (hb : Bornology.IsBounded U) (hd : Boundary k U)
    (hk : 1 ≤ k) (h : (frontier U).Nonempty) : ∃ r, Tube k U r := by
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ frontier U, p ∈ frontier U →
      foot U (along U p t) = p ∧ depth U (along U p t) = t :=
    hc.eventually_forall_of_forall_eventually fun _ hp ↦ (local_coords ho hd hk hp).2.2.2
  obtain ⟨a,ha,hi'⟩ := Metric.mem_nhds_iff.mp hi
  let W := {x | ContDiffAt ℝ k (foot U) x ∧ ContDiffAt ℝ k (direction U) x ∧
    ContDiffAt ℝ (k+1) (depth U) x}
  have hw : frontier U ⊆ interior W := by
    intro p hp
    obtain ⟨hf,_,hn,_⟩ := local_coords ho hd hk hp
    apply mem_interior_iff_mem_nhds.mpr
    exact (hf.eventually (by simp)).and ((hn.eventually (by simp)).and
      ((depth_reg ho hd hk hp).eventually (by simp)))
  obtain ⟨b,hb',hs⟩ := hc.exists_thickening_subset_open isOpen_interior hw
  have he (x) (hx : |depth U x| < min a b) : x ∈ W := by
    obtain ⟨hp,hp'⟩ := nearest h x
    exact interior_subset (hs (mem_thickening_iff.mpr ⟨_,hp,hp'.trans_lt (lt_min_iff.mp hx).2⟩))
  refine ⟨min a b,lt_min ha hb',hk,ho,hd.regular hk,hc,h,fun x hx ↦ (he x hx).1,
    fun x hx ↦ (he x hx).2.1,fun x hx ↦ (he x hx).2.2,fun p hp t ht ↦ ?_⟩
  exact hi' (mem_ball.mpr (by rw [dist_zero_right,Real.norm_eq_abs]; exact (lt_min_iff.mp ht).1))
    p hp hp

namespace Tube
variable (u : Tube k U r)
include u

theorem derivative (hx : |depth U x| < r) :
    HasFDerivAt (depth U) (-(innerSL ℝ (direction U x))) x := by
  have hn : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt u.order)
  exact depth_deriv u.opened u.regular u.ne ((u.proj _ hx).differentiableAt hn)
    ((u.smooth _ hx).differentiableAt (by simp)) ((u.normal _ hx).differentiableAt hn)

theorem unique (hx : |depth U x| < r) (hp : p ∈ frontier U)
    (he : dist x p = |depth U x|) : p = foot U x := by
  have hb := normal_segment u.opened u.regular hp he
  exact (u.inverse _ hp _ hx).1.symm.trans (congrArg (foot U) hb)

end Tube
end SinkhornBoundary.Collar
