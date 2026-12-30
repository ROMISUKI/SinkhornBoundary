module

public import Formalization.NonAffineSinkhorn.Height

/-! Detecting the side of a curved boundary from estimates valid only
inside. Stop each exterior ray at an exit point. No differentiability of
an inverse chart on the exterior or convexity of its image is required. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : ℝ → ℝ} {n : ℝ → E} {U : ℝ → Set E} {t : ℝ → E → ℝ}
  {a K L : ℝ} {N : E} {B : E → ℝ}

structure Approach (n : ℝ → E) (U : ℝ → Set E) (t : ℝ → E → ℝ) (s : ℝ → ℝ)
    (K L : ℝ) (N : E) (a : ℝ) (B : E → ℝ) : Prop where
  hK : 0 ≤ K
  hL : 1 ≤ L
  pos : 0 < a
  base : Tendsto s (𝓝[>] 0) (𝓝 a)
  normal : Tendsto n (𝓝[>] 0) (𝓝 N)
  control : ∀ᶠ h in 𝓝[>] (0:ℝ), Control (n h) (U h) (t h) (s h) h K L
  exit : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∉ U h, ∃ d ∈ Ioc (0:ℝ) 1,
    d • r ∈ U h ∧ t h (d • r) = 0
  inside : ∀ r : ℝ → E, ∀ u, Tendsto r (𝓝[>] 0) (𝓝 u) →
    (∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ U h) →
    Tendsto (fun h => (s h - ⟪n h,r h⟫ - t h (r h))/h) (𝓝[>] 0) (𝓝 (B u))

theorem small : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

namespace Approach
variable (H : Approach n U t s K L N a B)
include H

theorem unit : ‖N‖ = 1 :=
  tendsto_nhds_unique H.normal.norm (tendsto_const_nhds.congr' (H.control.mono
    fun _ h => h.unit.symm))

theorem stop (r : ℝ → E) :
    ∃ d : ℝ → ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), d h ∈ Ioc (0:ℝ) 1 ∧ d h • r h ∈ U h ∧
      (r h ∈ U h → d h = 1) ∧ (r h ∉ U h → t h (d h • r h) = 0) := by
  classical
  let P := fun (h d : ℝ) => d ∈ Ioc (0:ℝ) 1 ∧ d • r h ∈ U h ∧
      (r h ∈ U h → d = 1) ∧ (r h ∉ U h → t h (d • r h) = 0)
  refine ⟨fun h => if e : ∃ d, P h d then e.choose else 0,?_⟩
  filter_upwards [H.exit] with h he
  have e : ∃ d, P h d := by
    by_cases hr : r h ∈ U h
    · exact ⟨1,by simp [P,hr]⟩
    obtain ⟨d,hd,hu,hz⟩ := he _ hr
    exact ⟨d,hd,hu,fun h => (hr h).elim,fun _ => hz⟩
  rw [dite_eq_left e]
  exact e.choose_spec

theorem side {r : ℝ → E} {u : E} (hr : Tendsto r (𝓝[>] 0) (𝓝 u))
    {q : ℝ} (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), ⟪n h,r h⟫ = s h+h*q)
    (hn : q ≠ -B u) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ U h ↔ q ≤ -B u := by
  obtain ⟨d,hd⟩ := H.stop r
  have hz : Tendsto (fun h => s h+h*q) (𝓝[>] 0) (𝓝 a) := by
    simpa using H.base.add (small.mul_const q)
  have hw := H.base.sub ((small.const_mul K).mul ((H.base.add hr.norm).pow 2))
  simp only [mul_zero,zero_mul,sub_zero] at hw
  have hl : Tendsto (fun h => d h * (s h+h*q)) (𝓝[>] 0) (𝓝 a) := by
    have hm := hz.min hw
    rw [min_self] at hm
    apply hm.squeeze' hz
    · filter_upwards [hd,hp,H.control,self_mem_nhdsWithin,H.base.eventually_const_lt H.pos]
        with h ⟨⟨h₁,h₂⟩,_,hi,ho⟩ he hc hh hs
      by_cases hm : r h ∈ U h
      · rw [hi hm,one_mul]
        exact min_le_left _ _
      have hy := hc.near (d h • r h)
      rw [ho hm,sub_zero,abs_of_nonneg (le_max_left _ _),real_inner_smul_right,he,
        norm_smul,Real.norm_eq_abs,abs_of_pos h₁] at hy
      have hk : 0 ≤ K*h := mul_nonneg H.hK (le_of_lt hh)
      have hv := (le_max_right _ _).trans hy
      apply (min_le_right _ _).trans
      rw [sub_le_comm]
      apply hv.trans
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) h₂
    filter_upwards [hd,hz.eventually_const_lt H.pos] with h hd' hz'
    exact mul_le_of_le_one_left hz'.le hd'.1.2
  have ht := hl.div hz H.pos.ne'
  rw [div_self H.pos.ne'] at ht
  have ht' : Tendsto d (𝓝[>] 0) (𝓝 1) := ht.congr'
    ((hz.eventually_const_lt H.pos).mono fun _ he => mul_div_cancel_right₀ _ he.ne')
  have hb := ht'.smul hr
  rw [one_smul] at hb
  have he := H.inside _ _ hb (hd.mono fun _ h => h.2.1)
  rcases lt_or_gt_of_ne hn with hq|hq
  · filter_upwards [hd,hp,self_mem_nhdsWithin,hz.eventually_const_lt H.pos,
      he.eventually_lt_const (show B u < -q by linarith)] with h hd' hp' hh hz' he'
    refine iff_of_true ?_ hq.le
    by_contra ho
    rw [hd'.2.2.2 ho,sub_zero,real_inner_smul_right,hp',div_lt_iff₀ (show 0 < h from hh)] at he'
    linarith only [he',mul_le_of_le_one_left hz'.le hd'.1.2]
  filter_upwards [hd,hp,self_mem_nhdsWithin,H.control,
    he.eventually_const_lt (show -q < B u by linarith)] with h hd' hp' hh hc he'
  refine iff_of_false ?_ (not_le.mpr hq)
  intro hi
  rw [hd'.2.2.1 hi,one_smul,hp',lt_div_iff₀ (show 0 < h from hh)] at he'
  linarith only [he',hc.pos (r h)]

end Approach
end NonAffineSinkhorn.Slice
