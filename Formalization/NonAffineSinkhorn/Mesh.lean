module

public import Formalization.NonAffineSinkhorn.Atoms
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth overlapping cutoffs for localization. Their squares form a
subpartition with total weight tending to one at every interior point.
All cutoffs, including their derivatives, are zero off the actual domain. -/
@[expose] public noncomputable section
open Real Set Filter Function Metric
open scoped Topology
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E}

structure Mesh (U : Set E) (t : ℝ) (g : E → ℝ) where
  centers : Finset E
  inside : (centers : Set E) ⊆ U
  η : E → E → ℝ
  smooth : ∀ z, ContDiff ℝ 1 (η z)
  supp : ∀ z, tsupport (η z) ⊆ U ∩ closedBall z t
  upper : ∀ x, (∑ z ∈ centers, η z x ^ 2) ≤ 1
  lower : ∀ x ∈ U, g x^2 / (t + g x^2) ≤ ∑ z ∈ centers, η z x ^ 2

namespace Mesh

variable {t : ℝ} {g : E → ℝ}

theorem choose_weight (U : Set E) :
    ∃ g : E → ℝ, support g = interior U ∧ ContDiff ℝ 1 g := by
  obtain ⟨g,hg,hd,_⟩ := (isOpen_interior (s := U)).exists_contDiff_support_eq (n := 1)
  exact ⟨g,hg,hd⟩

theorem exists_of_compact (hk : IsCompact U) (ht : 0 < t)
    (hg : support g = interior U) (hd : ContDiff ℝ 1 g) : Nonempty (Mesh U t g) := by
  classical
  obtain ⟨Z,hZ,hf,hc⟩ := hk.finite_cover_balls (half_pos ht)
  let F := hf.toFinset
  let b (z : E) : ContDiffBump z := ⟨t/2,t,half_pos ht,half_lt_self ht⟩
  let a (z x : E) := g x * b z x
  let S (x : E) := ∑ z ∈ F, a z x ^ 2
  have hs (x : E) : 0 ≤ S x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha (z : E) : ContDiff ℝ 1 (a z) := hd.mul (b z).contDiff
  have hS : ContDiff ℝ 1 S := ContDiff.sum fun i _ => (ha i).pow 2
  let w (z x : E) := a z x / √(t+S x)
  have hw (x : E) : (∑ z ∈ F, w z x ^ 2) = S x / (t+S x) := by
    have h := hs x
    simp only [w, div_pow, Real.sq_sqrt (by positivity : 0 ≤ t+S x), ← Finset.sum_div]
    rfl
  refine ⟨⟨F, ?_, w, ?_, ?_, ?_, ?_⟩⟩
  · simpa [F] using hZ
  · intro z
    exact (ha z).div ((contDiff_const.add hS).sqrt fun x => (add_pos_of_pos_of_nonneg ht
      (hs x)).ne') fun x => (sqrt_pos.mpr (add_pos_of_pos_of_nonneg ht (hs x))).ne'
  · intro z
    apply closure_minimal _ (hk.isClosed.inter isClosed_closedBall)
    intro x hx
    have hy : a z x ≠ 0 := fun h => hx (by simp [w,h])
    obtain ⟨hx₁,hx₂⟩ := mul_ne_zero_iff.mp hy
    have hu : x ∈ support g := hx₁
    have hb : x ∈ tsupport (b z) := subset_closure hx₂
    rw [hg] at hu
    rw [(b z).tsupport_eq] at hb
    exact ⟨interior_subset hu,hb⟩
  · intro x
    rw [hw, div_le_iff₀ (add_pos_of_pos_of_nonneg ht (hs x)), one_mul]
    exact le_add_of_nonneg_left ht.le
  · intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hc hx)
    have hz' : z ∈ F := hf.mem_toFinset.mpr hz
    have he : a z x = g x := by
      rw [show a z x = g x * b z x from rfl, (b z).one_of_mem_closedBall
        (ball_subset_closedBall hx'), mul_one]
    have hle : g x^2 ≤ S x := by
      rw [← he]
      exact Finset.single_le_sum (f := fun z => a z x ^ 2) (fun _ _ => sq_nonneg _) hz'
    rw [hw, div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg ht (hs x))]
    linarith only [mul_le_mul_of_nonneg_left hle ht.le]

variable (a : Mesh U t g)

theorem cutoff (z u : E) :
    Stream.Cutoff (U ∩ closedBall z t) u (a.η z) (fun x => fderiv ℝ (a.η z) x u) :=
  Stream.cutoff_of_smooth u (a.smooth z)
    ((isCompact_closedBall z t).of_isClosed_subset (isClosed_tsupport _) fun _ h =>
      (a.supp _ h).2) (a.supp z)

omit [FiniteDimensional ℝ E] in
theorem near {x z : E} (h : a.η z x ≠ 0) : dist x z ≤ t :=
  (a.supp z (subset_closure h)).2

def avg (x : E) (f : E → ℝ) := ∑ z ∈ a.centers, a.η z x ^ 2 * f z

omit [FiniteDimensional ℝ E] in
theorem avg_bound {x : E} {C : ℝ} (hC : 0 ≤ C) {f : E → ℝ}
    (hf : ∀ z ∈ U, dist x z ≤ t → |f z| ≤ C) : |a.avg x f| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ ((mul_le_mul_of_nonneg_right (a.upper x) hC).trans_eq (one_mul _)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  by_cases h : a.η z x = 0
  · simp [h]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hf z (a.inside hz) (a.near h)) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem avg_limit {T : ℝ → ℝ} (ht : Tendsto T (𝓝[>] 0) (𝓝 0))
    (A : ∀ e : ℝ, Mesh U (T e) g)
    {x : E} (hx : x ∈ U) (hg : g x ≠ 0) {F : ℝ → E → ℝ}
    (hf : ContinuousAt (uncurry F) (0,x)) :
    Tendsto (fun e => (A e).avg x (F e)) (𝓝[>] 0) (𝓝 (F 0 x)) := by
  have hw : Tendsto (fun e => ∑ z ∈ (A e).centers, (A e).η z x ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hl := tendsto_const_nhds (x := g x^2) |>.div (ht.add_const (g x^2))
      (by simpa using pow_ne_zero 2 hg)
    rw [zero_add, div_self (pow_ne_zero 2 hg)] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun e => (A e).lower _ hx) (fun e => (A e).upper x)
  have h : Tendsto (fun e => (A e).avg x (fun z => F e z - F 0 x)) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf (ε/2) (half_pos hε)
    filter_upwards [ht.eventually (gt_mem_nhds hδ), mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0:ℝ) hδ)] with e he he'
    rw [Real.dist_eq, sub_zero]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (A e).avg_bound (half_pos hε).le
    intro z _ hz
    have hz' : dist (e,z) (0,x) < δ := by
      rw [Prod.dist_eq, max_lt_iff, dist_comm z]
      exact ⟨he', hz.trans_lt he⟩
    exact (Real.dist_eq _ _ ▸ (hd hz').le : |F e z - F 0 x| ≤ ε/2)
  have hh := h.add (hw.mul_const (F 0 x))
  rw [one_mul, zero_add] at hh
  apply hh.congr
  intro e
  simp only [avg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_add_cancel]

end Mesh
end NonAffineSinkhorn
