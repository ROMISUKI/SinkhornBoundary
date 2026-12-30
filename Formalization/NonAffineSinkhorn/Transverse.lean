module

public import Formalization.NonAffineSinkhorn.Polar
public import Formalization.NonAffineSinkhorn.BoundaryJet

/-! A positive lower speed on every ray and a uniform second-order bound.
The transversality follows from convexity and the nonzero differential. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Moving Slice

theorem positive_min {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hs : IsCompact S) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ b > 0, ∀ x ∈ S, b ≤ f x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨x,hx,hm⟩ := hs.exists_isMinOn h hf
  exact ⟨_,hp _ hx,fun _ hy => hm hy⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {F : E → ℝ} {c z : E}
namespace Cone

def rate (s : Model E) (F : E → ℝ) (c : E) (u : Dir E) :=
  fderiv ℝ F (edge s c u) (c-edge s c u) / s.speed F (edge s c u)
def accel (s : Model E) (F : E → ℝ) (c : E) (u : Dir E) :=
  let v := c-edge s c u
  ((1/2:ℝ) * Hess F (edge s c u) v v -
    rate s F c u * fderiv ℝ (s.speed F) (edge s c u) v) / s.speed F (edge s c u)

theorem line_cont (hc : c ∈ interior s.U) : Continuous (uncurry (line s c)) := by
  have h := edge_cont hc
  unfold line uncurry
  fun_prop

theorem line_zero (s : Model E) (c : E) (u : Dir E) : line s c u 0 = edge s c u := by
  simp [line]

theorem line_mem (hc : c ∈ interior s.U) (u : Dir E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line s c u t ∈ s.U := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,line_zero]
    exact (edge_mem hc u).1
  exact interior_subset (line_in hc u ⟨h,ht.2⟩)

end Cone
open Cone
namespace Model.Defining
variable (H : s.Defining F)
include H

theorem supporting (hz : z ∈ s.U) (hi : z ∉ interior s.U) (hc : c ∈ interior s.U) :
    0 ≤ fderiv ℝ F z (c-z) := by
  have ht : Tendsto (fun h : ℝ => h⁻¹ • (z+h • (c-z)-z)) (𝓝[>] 0) (𝓝 (c-z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [add_sub_cancel_left,inv_smul_smul₀ (show 0 < h from hh).ne']
  have hd := first (h := id) (x := fun _ => z)
    (H.smooth.contDiffAt.hasStrictFDerivAt_fderiv (by norm_num : (2:WithTop ℕ∞) ≠ 0))
    tendsto_const_nhds (Local.move z (c-z))
    (Eventually.mono self_mem_nhdsWithin fun h hh => (show 0 < h from hh).ne') ht
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin,small.eventually_lt_const zero_lt_one] with h hh hh'
  rw [H.zero _ hz hi,sub_zero,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) (H.inside _
    (s.convex.add_smul_sub_mem_interior hz hc ⟨hh,hh'.le⟩)).le

theorem transverse (hz : z ∈ s.U) (hi : z ∉ interior s.U) (hc : c ∈ interior s.U) :
    0 < fderiv ℝ F z (c-z) := by
  apply (H.supporting hz hi hc).lt_of_ne
  intro h
  apply H.regular z hz hi
  have he (v : E) : 0 ≤ fderiv ℝ F z v := by
    obtain ⟨t,ht,hc'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      ((Local.move c v).eventually (isOpen_interior.mem_nhds hc))).exists
    have hb := H.supporting hz hi hc'
    rw [add_sub_right_comm,map_add,map_smul,smul_eq_mul,← h,zero_add] at hb
    exact nonneg_of_mul_nonneg_right hb ht
  ext v
  exact le_antisymm (by simpa using he (-v)) (he v)

variable (hc : c ∈ interior s.U)
include hc

theorem rate_cont : Continuous (rate s F c) :=
  (((H.smooth.continuous_fderiv (by norm_num)).comp (edge_cont hc)).clm_apply
    (continuous_const.sub (edge_cont hc))).div
      (H.speed_smooth.continuousOn.comp_continuous (edge_cont hc) fun u => (edge_mem hc u).1)
      fun u => (H.speed_pos (edge_mem hc u).1).ne'

theorem rate_pos (u : Dir E) : 0 < rate s F c u := by
  obtain ⟨hz,hi⟩ := edge_mem hc u
  exact div_pos (H.transverse hz hi hc) (H.speed_pos hz)

variable (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
include he

theorem depth_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Dir E, ∀ t ∈ Icc (0:ℝ) 1,
      |s.R (line s c u t)-rate s F c u*t| ≤ B*t^2 := by
  obtain ⟨d,hd,hs⟩ := H.speed_min
  obtain ⟨K,hK,ht⟩ := H.taylor
  obtain ⟨L,hL⟩ := H.speed_smooth.exists_lipschitzOnWith one_ne_zero s.convex s.compact
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn (H.rate_cont hc).continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_const (y := c) |>.sub (edge_cont hc)).continuousOn
  refine ⟨(K*|D|^2 + L * |D| * |A|)/d,by positivity,?_⟩
  intro u t h
  obtain ⟨hz,hi⟩ := edge_mem hc u
  have hy := line_mem hc u h
  let z := edge s c u
  let y := line s c u t
  let a := rate s F c u
  have hx : y-z = t • (c-z) := add_sub_cancel_left _ _
  have hr : ‖y-z‖ ≤ t * |D| := by
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left ((hD u trivial).trans (le_abs_self D)) h.1
  have ha : |a| ≤ |A| := by
    rw [← Real.norm_eq_abs]
    exact (hA u trivial).trans (le_abs_self A)
  have ht' := ht z hz y hy
  have hw : s.speed F z*a = fderiv ℝ F z (c-z) := mul_div_cancel₀ _ (H.speed_pos hz).ne'
  rw [H.zero z hz hi,sub_zero,hx,map_smul,smul_eq_mul,← hw,← hx] at ht'
  have hl := hL.dist_le_mul y hy z hz
  rw [Real.dist_eq,dist_eq_norm] at hl
  have hb : |(s.speed F z - s.speed F y)*a*t| ≤ (L*(t*|D|)) * |A| * t := by
    rw [abs_mul,abs_mul,abs_of_nonneg h.1,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hr
      L.coe_nonneg)) ha (abs_nonneg _) (by have := h.1; positivity)) h.1
  change |s.R y - a*t| ≤ _
  rw [he y hy,div_sub' (H.speed_pos hy).ne',abs_div,abs_of_pos (H.speed_pos hy),
    div_le_iff₀ (H.speed_pos hy)]
  rw [show F y - s.speed F y * (a*t) =
    (F y - t*(s.speed F z*a)) + (s.speed F z-s.speed F y)*a*t by ring]
  apply ((abs_add_le _ _).trans (add_le_add (ht'.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) hK)) hb)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs _ hy) (by positivity))
  exact le_of_eq (by field_simp)

theorem depth_lower :
    ∃ b > 0, ∀ u : Dir E, b ≤ rate s F c u ∧
      ∀ t ∈ Icc (0:ℝ) 1, b*t ≤ s.R (line s c u t) := by
  obtain ⟨a,ha,ha'⟩ := positive_min isCompact_univ (H.rate_cont hc).continuousOn
    (fun u _ => H.rate_pos hc u)
  obtain ⟨B,hB,hb⟩ := H.depth_error hc he
  let δ := a/2/(B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hi := isCompact_univ (X := Dir E) |>.prod (isCompact_Icc (a := δ) (b := 1))
  obtain ⟨d,hd,hd'⟩ := positive_min hi (s.cr.comp (line_cont hc)).continuousOn
    (fun q hq => s.rp _ (line_in hc q.1 ⟨hδ.trans_le hq.2.1,hq.2.2⟩))
  refine ⟨min (a/2) d,by positivity,?_⟩
  intro u
  have hu := ha' u trivial
  refine ⟨(min_le_left _ _).trans ((half_le_self ha.le).trans hu),?_⟩
  intro t ht
  rcases le_total δ t with h|h
  · exact (mul_le_of_le_one_right (le_min (by positivity) hd.le) ht.2).trans
      ((min_le_right _ _).trans (hd' (u,t) ⟨trivial,h,ht.2⟩))
  have hh : B*t ≤ a/2 := by
    have he' := (le_div_iff₀ (show 0 < B+1 by positivity)).mp h
    linarith [ht.1]
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1).trans
  linarith only [(abs_le.mp (hb u t ht)).1,mul_le_mul_of_nonneg_right hh ht.1,
    mul_le_mul_of_nonneg_right hu ht.1]

end Model.Defining
end NonAffineSinkhorn
