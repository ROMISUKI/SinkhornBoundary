module

public import Formalization.NonAffineSinkhorn.Chord
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Chord bounds from the differential assumptions on a convex source.
The cost difference is cubic even with a merely Lipschitz Hessian. -/
@[expose] public noncomputable section
open Set Real
open scoped NNReal RealInnerProductSpace
namespace NonAffineSinkhorn.Chord

variable {f g a : ℝ → ℝ}

theorem strong_scalar (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (a t) t)
    {c : ℝ} (hc : ∀ t ∈ Icc (0:ℝ) 1, c ≤ a t) :
    c ≤ 2*(f 0-f 1+g 1) := by
  let F := fun t => 2*(f 0 - f t + t * g t) - t^2 * c
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (2*t*(a t - c)) t := by
    apply (((((hf t ht).const_sub (f 0)).add
      ((hasDerivAt_id' t).mul (hg t ht))).const_mul 2).sub
      (((hasDerivAt_id' t).pow 2).mul_const c)).congr_deriv
    ring
  have hm : MonotoneOn F (Icc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt)
    fun t ht => mul_nonneg (mul_nonneg (by norm_num) (interior_subset ht).1)
      (sub_nonneg.mpr (hc t (interior_subset ht)))
  simpa [F, sub_nonneg] using hm (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem cubic_scalar (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (a t) t)
    {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |a s - a t| ≤ L) :
    |g 1 + g 0 - 2*(f 1-f 0)| ≤ L := by
  let F := fun t => t*(g t + g 0) - 2*(f t - f 0)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (t*a t - g t + g 0) t := by
    apply (((hasDerivAt_id' t).mul ((hg t ht).add_const (g 0))).sub
      (((hf t ht).sub_const (f 0)).const_mul 2)).congr_deriv
    ring
  have b (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖t*a t - g t + g 0‖ ≤ L := by
    let H := fun s => s*a t - g s
    have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt H (a t - a s) s := by
      simpa only [one_mul] using! ((hasDerivAt_id' s).mul_const (a t)).sub (hg s hs)
    have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖a t - a s‖ ≤ L := by
      rw [Real.norm_eq_abs]
      exact ha t (Ico_subset_Icc_self ht) s (Ico_subset_Icc_self hs)
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => a t - a s)
      (fun s hs => (hd s hs).hasDerivWithinAt)
      hb t (Ico_subset_Icc_self ht)
    simpa [H] using he.trans (mul_le_of_le_one_right hL
      (by rw [sub_zero]; exact ht.2.le))
  simpa [F, Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (h t ht).hasDerivWithinAt) b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {φ : E → ℝ}
    {x y : E} {c : ℝ} {K : ℝ≥0}

def path (x y : E) (t : ℝ) := x + t • (y-x)

omit [CompleteSpace E] in
theorem path_mem (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    path x y t ∈ U := by
  rw [show path x y t = (1-t) • x + t • y by unfold path; module]
  exact hu hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem chord_deriv (hu : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U)
    (hg : ∀ z ∈ U, HasGradientAt φ (T z) z) (hM : ∀ z ∈ U, HasFDerivAt T (M z) z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => φ (path x y s)) ⟪y-x,T (path x y t)⟫ t ∧
    HasDerivAt (fun s => ⟪y-x,T (path x y s)⟫) ⟪y-x,M (path x y t) (y-x)⟫ t := by
  have h : HasDerivAt (path x y) (y-x) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have hp := path_mem hu hx hy ht
  constructor
  · rw [real_inner_comm]
    exact (hg _ hp).hasFDerivAt.comp_hasDerivAt t h
  · simpa [Function.comp_def] using (hasDerivAt_const t (y-x)).inner ℝ
      ((hM _ hp).comp_hasDerivAt t h)

theorem bregman_lower (hu : Convex ℝ U) (hg : ∀ z ∈ U, HasGradientAt φ (T z) z)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z)
    (he : ∀ z ∈ U, ∀ v, c * ‖v‖^2 ≤ ⟪v,M z v⟫) (hx : x ∈ U) (hy : y ∈ U) :
    c * ‖y-x‖^2 ≤ bregman id T φ (x,y) := by
  have d := chord_deriv hu hx hy hg hM
  have h := strong_scalar (fun t ht => (d t ht).1) (fun t ht => (d t ht).2)
    (fun t ht => he _ (path_mem hu hx hy ht) (y-x))
  rw [show path x y 0 = x by simp [path], show path x y 1 = y by simp [path]] at h
  simp only [bregman, id_eq, inner_sub_left] at h ⊢
  linarith

theorem sym_lower (hu : Convex ℝ U) (hg : ∀ z ∈ U, HasGradientAt φ (T z) z)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z)
    (he : ∀ z ∈ U, ∀ v, c * ‖v‖^2 ≤ ⟪v,M z v⟫) (hx : x ∈ U) (hy : y ∈ U) :
    c * ‖y-x‖^2 ≤ symCost id T (x,y) := by
  have h := bregman_lower hu hg hM he hy hx
  rw [norm_sub_rev] at h
  have e := sym_split id T φ (x,y)
  rw [Prod.swap_prod_mk] at e
  linarith only [h, e, bregman_lower hu hg hM he hx hy]

theorem skew_bound (hu : Convex ℝ U) (hg : ∀ z ∈ U, HasGradientAt φ (T z) z)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z) (hK : LipschitzOnWith K M U)
    (hx : x ∈ U) (hy : y ∈ U) :
    |bregman id T φ (x,y) - symCost id T (x,y)| ≤ K * ‖y-x‖^3 := by
  have d := chord_deriv hu hx hy hg hM
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |⟪y-x,M (path x y s) (y-x)⟫ - ⟪y-x,M (path x y t) (y-x)⟫| ≤ K * ‖y-x‖^3 := by
    let L := M (path x y s) - M (path x y t)
    have hb : ‖L‖ ≤ K * ‖y-x‖ := by
      have hst : |s-t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
      have e := hK.dist_le_mul _ (path_mem hu hx hy hs) _ (path_mem hu hx hy ht)
      rw [dist_eq_norm, dist_eq_norm, show path x y s - path x y t = (s-t) • (y-x)
        by unfold path; module, norm_smul, Real.norm_eq_abs] at e
      exact e.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hst) (by positivity))
    rw [← inner_sub_right]
    change |⟪y-x,L (y-x)⟫| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply (mul_le_mul_of_nonneg_left ((L.le_opNorm (y-x)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)).trans_eq
    ring
  have e := cubic_scalar (fun t ht => (d t ht).1) (fun t ht => (d t ht).2) (by positivity) h
  rw [show path x y 0 = x by simp [path], show path x y 1 = y by simp [path]] at e
  apply le_trans _ e
  apply le_of_eq
  congr 1
  simp only [bregman, symCost, id_eq, inner_sub_left, inner_sub_right]
  ring

end NonAffineSinkhorn.Chord
