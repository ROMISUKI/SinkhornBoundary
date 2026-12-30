module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! ## Uniform interior volume from local defining functions

The scale of the inscribed ball is proportional to the observation radius.
No convexity or connectedness is used. The chart proof only uses the strict
first derivative of each defining function.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {p : E}

/-- A positive defining function in a neighbourhood of each boundary point. -/
def RegularBoundary (U : Set E) : Prop :=
  ∀ p ∈ frontier U, ∃ F : E → ℝ, ContDiffAt ℝ 2 F p ∧ fderiv ℝ F p ≠ 0 ∧
    ∀ᶠ x in 𝓝 p, (x ∈ U ↔ 0 < F x)

def InteriorBalls (U : Set E) (r : ℝ) : Prop :=
  ∀ x ∈ closure U, ∀ h : ℝ, 0 < h → h ≤ r →
    ∃ y, ball y (h*r) ⊆ U ∩ ball x h

theorem inward_direction {D : E →L[ℝ] ℝ} (hd : D ≠ 0) :
    ∃ v : E, ‖v‖ < 1 ∧ 0 < D v := by
  obtain ⟨w,hw⟩ : ∃ w : E, D w ≠ 0 := by
    by_contra! h
    exact hd (by ext x; exact h x)
  obtain ⟨u,hu⟩ : ∃ u : E, 0 < D u := by
    rcases lt_or_gt_of_ne hw with h|h
    · exact ⟨-w,by rw [map_neg]; exact neg_pos.mpr h⟩
    · exact ⟨w,h⟩
  have hn : 0 < ‖u‖+1 := by positivity
  refine ⟨(‖u‖+1)⁻¹ • u,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_lt_iff₀ hn]
    linarith
  · rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hn) hu

theorem chart_ball {F : E → ℝ} {D : E →L[ℝ] ℝ} (hc : ContDiffAt ℝ 2 F p)
    (hd : HasStrictFDerivAt F D p) (hne : D ≠ 0)
    (he : ∀ᶠ x in 𝓝 p, (x ∈ U ↔ 0 < F x)) :
    ∃ r > 0, ∀ x ∈ ball p r, x ∈ closure U → ∀ h : ℝ, 0 < h → h ≤ r →
      ∃ y, ball y (h*r) ⊆ U ∩ ball x h := by
  obtain ⟨v,hv,hD⟩ := inward_direction hne
  let e := D v/2
  have h₀ : 0 < e := half_pos hD
  have hv' : ∀ᶠ w in 𝓝 v, ‖w‖ < 1 ∧ e < D w :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hv)).and
      (D.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hD)))
  obtain ⟨a,ha,hva⟩ := Metric.eventually_nhds_iff.mp hv'
  obtain ⟨b,hb,hdb⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound h₀)
  have hx' : ∀ᶠ x in 𝓝 p, (0 < F x → x ∈ U) ∧ (x ∈ closure U → 0 ≤ F x) := by
    filter_upwards [he,eventually_eventually_nhds.mpr he,
      hc.eventually (by norm_num)] with x hx hx' hcx
    refine ⟨hx.mpr,fun hxu => ?_⟩
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hxu).and_eventually
      (hx'.and (hcx.continuousAt.eventually (gt_mem_nhds h)))).exists
    exact (hz'.1.mp hz).not_ge hz'.2.le
  obtain ⟨c,hc',hfc⟩ := Metric.eventually_nhds_iff.mp hx'
  let r := min a (min (b/2) (c/2))
  have hr : 0 < r := lt_min ha (lt_min (half_pos hb) (half_pos hc'))
  have h₁ : r ≤ a := min_le_left _ _
  have h₂ : r ≤ b/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ c/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,fun x hx hxu h hh hs => ⟨x + h • v,fun y hy => ?_⟩⟩
  let w := h⁻¹ • (y-x)
  have hw : h • w = y-x := smul_inv_smul₀ hh.ne' _
  have hdw : dist w v < a := by
    rw [mem_ball,dist_eq_norm,← sub_sub,← hw,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos hh] at hy
    rw [dist_eq_norm]
    exact (lt_of_mul_lt_mul_left hy hh.le).trans_le h₁
  obtain ⟨hn,hpos⟩ := hva hdw
  have hyx : dist y x < h := by
    rw [dist_eq_norm,← hw,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_lt_of_lt_one_right hh hn
  rw [mem_ball] at hx
  have hyp := (dist_triangle y x p).trans_lt (show dist y x + dist x p < 2*r by linarith)
  refine ⟨(hfc (show dist y p < c by linarith)).1 ?_,hyx⟩
  have hxp := (hfc (show dist x p < c by linarith)).2 hxu
  have ht := hdb (show dist (y,x) (p,p) < b by
    rw [Prod.dist_eq]; exact max_lt (by linarith) (by linarith))
  dsimp only at ht
  rw [Real.norm_eq_abs,← dist_eq_norm,← hw,map_smul,smul_eq_mul] at ht
  linarith only [(abs_le.mp ht).1,hxp,mul_lt_mul_of_pos_left hpos hh,
    mul_lt_mul_of_pos_left hyx h₀]

theorem interior_balls (ho : IsOpen U) (hk : IsCompact (closure U)) (hc : RegularBoundary U) :
    ∃ r > 0, InteriorBalls U r := by
  have localBall (p : E) (hp : p ∈ closure U) :
      ∃ r > 0, ∀ x ∈ ball p r, x ∈ closure U → ∀ h : ℝ, 0 < h → h ≤ r →
        ∃ y, ball y (h*r) ⊆ U ∩ ball x h := by
    by_cases hu : p ∈ U
    · obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp ho p hu
      refine ⟨min 1 (a/2),lt_min zero_lt_one (half_pos ha),fun x hx _ h hh hs =>
        ⟨x,fun y hy => ?_⟩⟩
      have hyx := (mem_ball.mp hy).trans_le
        (mul_le_of_le_one_right hh.le (min_le_left _ _))
      refine ⟨ha' (mem_ball.mpr ((dist_triangle y x p).trans_lt ?_)),hyx⟩
      linarith only [hyx,mem_ball.mp hx,hs,min_le_right (1:ℝ) (a/2)]
    have hf : p ∈ frontier U := ⟨hp,by rwa [ho.interior_eq]⟩
    obtain ⟨F,hc',hne,he⟩ := hc p hf
    exact chart_ball hc' (hc'.hasStrictFDerivAt_fderiv (by norm_num)) hne he
  have ht : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ closure U, x ∈ closure U → ∀ h : ℝ, 0 < h → h ≤ r →
      ∃ y, ball y (h*r) ⊆ U ∩ ball x h := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨a,ha,hb⟩ := localBall p hp
    filter_upwards [prod_mem_nhds (gt_mem_nhds ha) (ball_mem_nhds p ha)] with z hz
    intro hx h hh hs
    have hd : z.1 < a := hz.1
    obtain ⟨y,hy⟩ := hb z.2 hz.2 hx h hh (hs.trans hd.le)
    exact ⟨y,(ball_subset_ball (mul_le_mul_of_nonneg_left hd.le hh.le)).trans hy⟩
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hr,fun x hx => h x hx hx⟩

end SinkhornBoundary
