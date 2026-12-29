module
public import Formalization.SinkhornBoundary.Supplement.Minkowski
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Taylor estimates on compact sets that need not be convex. The
derivative is controlled on a fixed thickening of the base set. -/
@[expose] public noncomputable section
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set E} {f : E → F}

theorem compact_lipschitz (hs : IsCompact S) (hf : ∀ p ∈ S, ContDiffAt ℝ 1 f p) :
    ∃ K, LipschitzOnWith K f S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro p hp
  obtain ⟨K,V,hv,h⟩ := (hf p hp).exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hv,h⟩

theorem compact_quad [FiniteDimensional ℝ E] (hs : IsCompact S)
    (hf : ∀ p ∈ S, ContDiffAt ℝ 2 f p) :
    ∃ a > 0, ∃ C > (0:ℝ), ∀ p ∈ S, ∀ v : E, ‖v‖ ≤ a →
      ‖f (p+v) - f p - fderiv ℝ f p v‖ ≤ C*‖v‖^2 := by
  let T := {p | ContDiffAt ℝ 2 f p}
  have ht : S ⊆ interior T := fun p hp ↦
    mem_interior_iff_mem_nhds.mpr ((hf p hp).eventually (by norm_num))
  obtain ⟨a,ha,ha'⟩ := hs.exists_cthickening_subset_open isOpen_interior ht
  have hu : ∀ x ∈ cthickening a S, ContDiffAt ℝ 2 f x := fun _ hx ↦ interior_subset (ha' hx)
  obtain ⟨K,hK⟩ := compact_lipschitz (hs.cthickening (r := a)) (f := fderiv ℝ f)
    (fun x hx ↦ (hu x hx).fderiv_right (by norm_num))
  refine ⟨a,ha,K+1,by positivity,fun p hp v hv ↦ ?_⟩
  have hsub := (closedBall_subset_closedBall hv).trans (closedBall_subset_cthickening hp a)
  have hp' : p ∈ closedBall p ‖v‖ := mem_closedBall_self (norm_nonneg _)
  have hv' : p+v ∈ closedBall p ‖v‖ := by simp [mem_closedBall]
  have hb : ∀ x ∈ closedBall p ‖v‖, ‖fderiv ℝ f x - fderiv ℝ f p‖ ≤ (K+1)*‖v‖ := by
    intro x hx
    rw [← dist_eq_norm]
    exact (hK.dist_le_mul _ (hsub hx) _ (hsub hp')).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hx dist_nonneg (by positivity))
  have he := (convex_closedBall p ‖v‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx ↦ (hu x (hsub hx)).differentiableAt (by norm_num)) hb hp' hv'
  simpa only [add_sub_cancel_left,sq,mul_assoc] using he

section Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set V} {k : ℕ} {r : ℝ} {x p : V}

theorem direction_frontier (hp : p ∈ frontier U) : direction U p = outwardNormal U p := by
  rw [direction,Function.comp_apply,foot_eq hp]

namespace Tube
variable (u : Tube k U r)
include u

omit [FiniteDimensional ℝ V] in
theorem near (hp : p ∈ frontier U) : |depth U p| < r := by
  rw [depth_zero hp,abs_zero]; exact u.pos

theorem depth_quad :
    ∃ a > 0, ∃ C > (0:ℝ), ∀ x, |depth U x| ≤ r/2 → ∀ v : V, ‖v‖ ≤ a →
      |depth U (x+v) - depth U x + ⟪direction U x,v⟫| ≤ C*‖v‖^2 := by
  have he : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) + 1 := by
    have h : 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast u.order
    exact one_add_one_eq_two.symm.le.trans (add_le_add_left h _)
  obtain ⟨a,ha,C,hC,h⟩ := compact_quad (u.closed_compact (r/2)) (f := depth U)
    (fun x hx ↦ (u.smooth x (lt_of_le_of_lt hx (half_lt_self u.pos))).of_le he)
  refine ⟨a,ha,C,hC,fun x hx v hv ↦ ?_⟩
  have hw := h x hx v hv
  rwa [(u.derivative (hx.trans_lt (half_lt_self u.pos))).fderiv,neg_apply,
    innerSL_apply_apply,sub_neg_eq_add,Real.norm_eq_abs] at hw

theorem foot_lipschitz :
    ∃ K, LipschitzOnWith K (foot U) {x | |depth U x| ≤ r/2} :=
  compact_lipschitz (u.closed_compact (r/2)) fun x hx ↦
    (u.proj x (lt_of_le_of_lt hx (half_lt_self u.pos))).of_le (by exact_mod_cast u.order)

theorem normal_lipschitz :
    ∃ K, LipschitzOnWith K (outwardNormal U) (frontier U) := by
  obtain ⟨K,hK⟩ := compact_lipschitz u.compact (f := direction U)
    fun p hp ↦ (u.normal p (u.near hp)).of_le (by exact_mod_cast u.order)
  refine ⟨K,fun x hx y hy ↦ ?_⟩
  rw [← direction_frontier hx,← direction_frontier hy]
  exact hK hx hy

end Tube
end Geometry
end SinkhornBoundary.Collar
