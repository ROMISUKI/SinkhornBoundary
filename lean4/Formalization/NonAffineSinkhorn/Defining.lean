module

public import Formalization.NonAffineSinkhorn.Height
public import Mathlib.Analysis.Normed.Module.Normalize

/-! A concrete choice of depth from a regular defining function F:
  R = F / sqrt(F² + dF (DT)⁻¹ dFᵀ).
The denominator is C¹ on the closure, even though the frame is only
known to be continuous. No estimates on a family of boundary charts enter. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter NormedSpace
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn
open Local
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Model E} {F : E → ℝ}

namespace Model

structure Defining (s : Model E) (F : E → ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  inside : ∀ x ∈ interior s.U, 0 < F x
  zero : ∀ x ∈ s.U, x ∉ interior s.U → F x = 0
  regular : ∀ x ∈ s.U, x ∉ interior s.U → fderiv ℝ F x ≠ 0

def speedSq (s : Model E) (F : E → ℝ) (x : E) :=
  F x ^ 2 + fderiv ℝ F x ((fderiv ℝ s.T x).inverse
    ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)))
def speed (s : Model E) (F : E → ℝ) (x : E) := √(s.speedSq F x)

theorem invertible (s : Model E) {x : E} (hx : x ∈ s.U) :
    (fderiv ℝ s.T x).IsInvertible := by
  rw [(s.deriv _ hx).fderiv]
  have hn : (s.M x).det ≠ 0 := by
    intro he
    have hp := s.dp _ hx
    rw [s.det _ hx, he, abs_zero, Real.sqrt_zero] at hp
    exact lt_irrefl _ hp
  exact ⟨_, (s.M x).coe_toContinuousLinearEquivOfDetNeZero hn⟩

theorem speed_sq_smooth (s : Model E) (hf : ContDiff ℝ 2 F) :
    ContDiffOn ℝ 1 (s.speedSq F) s.U := by
  have h₁ := hf.fderiv_right (m := 1) (by norm_num)
  have h₂ := s.smooth.fderiv_right (m := 1) (by norm_num)
  have h₃ : ContDiffOn ℝ 1 (fun x => (fderiv ℝ s.T x).inverse) s.U :=
    fun x hx => (s.invertible hx).contDiffAt_map_inverse.comp_contDiffWithinAt x
      h₂.contDiffAt.contDiffWithinAt
  have h₄ : ContDiff ℝ 1 (fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp h₁
  exact ((hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffOn.pow 2).add
    (h₁.contDiffOn.clm_apply (h₃.clm_apply h₄.contDiffOn))

end Model

namespace Frame
variable (p : Frame s)

theorem covector_apply (x : E) (l : E →L[ℝ] ℝ) (v : E) :
    ⟪covector (p.A x) l,p.A x v⟫ = l v := by
  unfold covector
  rw [InnerProductSpace.toDual_symm_apply]
  exact congrArg _ ((p.A x).symm_apply_apply v)

theorem speed_sq_eq (F : E → ℝ) {x : E} (hx : x ∈ s.U) :
    s.speedSq F x = F x^2 + ‖covector (p.A x) (fderiv ℝ F x)‖^2 := by
  let u := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)
  let v := covector (p.A x) (fderiv ℝ F x)
  have he : p.B x u = v := by
    apply ext_inner_left ℝ
    intro w
    obtain ⟨a,rfl⟩ := (p.A x).surjective w
    rw [p.pair _ hx, real_inner_comm u, real_inner_comm v, p.covector_apply,
      show ⟪u,a⟫ = fderiv ℝ F x a from InnerProductSpace.toDual_symm_apply]
  have hi : (fderiv ℝ s.T x).inverse u = (p.A x).symm v := by
    apply (s.invertible hx).inverse_apply_eq.mpr
    apply (p.B x).injective
    rw [(s.deriv _ hx).fderiv, p.factor _ hx, he, ContinuousLinearEquiv.apply_symm_apply]
  unfold Model.speedSq
  rw [hi, ← p.covector_apply x, ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq]

end Frame

namespace Model.Defining
variable (H : s.Defining F)
include H

theorem speed_pos {x : E} (hx : x ∈ s.U) : 0 < s.speed F x := by
  apply sqrt_pos.mpr
  rw [s.frame.speed_sq_eq F hx]
  by_cases hi : x ∈ interior s.U
  · exact add_pos_of_pos_of_nonneg (pow_pos (H.inside x hi) _) (sq_nonneg _)
  have hv : covector (s.frame.A x) (fderiv ℝ F x) ≠ 0 := by
    intro he
    apply H.regular _ hx hi
    ext v
    rw [← s.frame.covector_apply x, he, inner_zero_left, zero_apply]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hv) _)

theorem speed_smooth : ContDiffOn ℝ 1 (s.speed F) s.U :=
  (s.speed_sq_smooth H.smooth).sqrt fun _ hx => (sqrt_pos.mp (H.speed_pos hx)).ne'

theorem speed_min : ∃ a > 0, ∀ x ∈ s.U, a ≤ s.speed F x := by
  rcases s.U.eq_empty_or_nonempty with he|hne
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hm⟩ := s.compact.exists_isMinOn hne H.speed_smooth.continuousOn
  exact ⟨_,H.speed_pos hx,fun _ hz => hm hz⟩

theorem depth_exists :
    ∃ R : E → ℝ, Continuous R ∧ (∀ x, 0 ≤ R x) ∧ (∀ x ∈ interior s.U, 0 < R x) ∧
      ∀ x ∈ s.U, R x = F x / s.speed F x := by
  rcases s.U.eq_empty_or_nonempty with he|hne
  · exact ⟨fun _ => 0,continuous_const,fun _ => le_rfl,by simp [he],by simp [he]⟩
  obtain ⟨r,hc,hr,he⟩ := retract_convex hne s.compact.isComplete s.convex
  let R := fun x => F (r x) / s.speed F (r x)
  refine ⟨R, (H.smooth.continuous.comp hc).div
    (H.speed_smooth.continuousOn.comp_continuous hc hr) (fun z => (H.speed_pos (hr z)).ne'),
    ?_, ?_, ?_⟩
  · intro x
    apply div_nonneg _ (H.speed_pos (hr x)).le
    by_cases h : r x ∈ interior s.U
    · exact (H.inside _ h).le
    exact (H.zero _ (hr _) h).ge
  · intro x hx
    unfold R
    rw [he _ (interior_subset hx)]
    exact div_pos (H.inside _ hx) (H.speed_pos (interior_subset hx))
  · intro x hx
    unfold R
    rw [he _ hx]

theorem taylor :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s.U, ∀ y ∈ s.U,
      |F y - F x - fderiv ℝ F x (y-x)| ≤ K * ‖y-x‖^2 := by
  obtain ⟨K,hK⟩ := (H.smooth.fderiv_right (m := 1) (by norm_num)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero s.convex s.compact
  refine ⟨K,K.coe_nonneg,?_⟩
  intro x hx y hy
  let S := s.U ∩ closedBall x ‖y-x‖
  have hv : Convex ℝ S := s.convex.inter (convex_closedBall _ _)
  have he (z : E) (hz : z ∈ S) : ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ K * ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul _ hz.1 _ hx).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) K.coe_nonneg)
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact hv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (s := S) (f' := fderiv ℝ F)
    (fun z _ => (H.smooth.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt) he
    ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hy,mem_closedBall_iff_norm.mpr le_rfl⟩

theorem normal [Nontrivial E] (p : Frame s) {x : E} (hx : x ∈ interior s.U) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ v : E, |fderiv ℝ F x v + s.speed F x * ⟪n,p.A x v⟫| ≤
      F x * ‖p.A x v‖ := by
  let w := covector (p.A x) (fderiv ℝ F x)
  have he : s.speed F x ^ 2 = F x^2 + ‖w‖^2 := by
    rw [speed, p.speed_sq_eq F (interior_subset hx), sq_sqrt (by positivity)]
  have ha : 0 < s.speed F x := H.speed_pos (interior_subset hx)
  have hf := H.inside _ hx
  have hl : |‖w‖ - s.speed F x| ≤ F x := by
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg w]
  have hn : ∃ n : E, ‖n‖ = 1 ∧ ‖w‖ • n = w := by
    by_cases h : w = 0
    · obtain ⟨n,hn⟩ := exists_norm_eq E zero_le_one
      exact ⟨n,hn,by simp [h]⟩
    exact ⟨normalize w,norm_normalize h,norm_smul_normalize _⟩
  obtain ⟨n,hn,hw⟩ := hn
  refine ⟨-n,by rw [norm_neg,hn],?_⟩
  intro v
  have hv : fderiv ℝ F x v = ‖w‖ * ⟪n,p.A x v⟫ := by
    rw [← real_inner_smul_left, hw]
    exact (p.covector_apply x _ v).symm
  rw [hv, inner_neg_left, mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul]
  have hu := abs_real_inner_le_norm n (p.A x v)
  rw [hn, one_mul] at hu
  exact mul_le_mul hl hu (abs_nonneg _) hf.le

end Model.Defining
end NonAffineSinkhorn
