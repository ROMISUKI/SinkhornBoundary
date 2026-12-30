module

public import Formalization.NonAffineSinkhorn.Strip
public import Formalization.NonAffineSinkhorn.Residual

/-! The image may be nonconvex. A segment leaving the image meets a
zero of the depth, by openness of the midpoint map at interior points.
This gives the strip bound on the exterior side as well. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Filter
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Chart Slice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E} {U : Set E} {t : E → ℝ} {s h K L : ℝ}

namespace Slice

theorem exit_segment {V : Set E} {z : E} (hv : IsClosed V)
    (hi : (0:E) ∈ interior V) (hz : z ∉ V) :
    ∃ a ∈ Ioc (0:ℝ) 1, a • z ∈ V ∧ a • z ∉ interior V := by
  let f := fun a : ℝ => a • z
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 ∈ interior V := by simpa [f] using hi
  have h₁ : f 1 ∉ V := by simpa [f] using hz
  by_contra! he
  have hh : Icc (0:ℝ) 1 ⊆ f ⁻¹' interior V ∪ f ⁻¹' Vᶜ := by
    intro a ha
    rcases ha.1.eq_or_lt with h|h
    · exact Or.inl (h ▸ h₀)
    exact or_iff_not_imp_right.mpr fun h' => he a ⟨h,ha.2⟩ (not_not.mp h')
  obtain ⟨a,_,ha,hb⟩ := isPreconnected_Icc _ _ (isOpen_interior.preimage hf)
    (hv.isOpen_compl.preimage hf) hh ⟨0,left_mem_Icc.mpr zero_le_one,h₀⟩
      ⟨1,right_mem_Icc.mpr zero_le_one,h₁⟩
  exact hb (interior_subset ha)

theorem control_of_exit (hn : ‖n‖ = 1) (hs : 0 ≤ s) (hh : 0 < h)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hp : ∀ r, 0 ≤ t r) (ho : ∀ r ∉ U, t r = 0)
    (hl : ∀ r ∈ U, s-L*‖r‖ ≤ t r)
    (he : ∀ r ∈ U, |s-⟪n,r⟫-t r| ≤ K*h*‖r‖*(s+‖r‖))
    (hx : ∀ r ∉ U, ∃ a ∈ Ioc (0:ℝ) 1, a • r ∈ U ∧ t (a • r) = 0) :
    Control n U t s h K L := by
  have hL₀ := zero_le_one.trans hL
  have ho' (r : E) (hr : r ∉ U) :
      s ≤ L*‖r‖ ∧ s-⟪n,r⟫ ≤ K*h*(s+‖r‖)^2 := by
    obtain ⟨a,⟨ha,hb⟩,hu,hz⟩ := hx r hr
    have h₁ := hl _ hu
    have h₂ := he _ hu
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h₁
    rw [hz, sub_zero, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h₂
    constructor
    · exact (sub_nonpos.mp h₁).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hb) hL₀)
    · apply le_of_mul_le_mul_left _ ha
      calc
        a*(s-⟪n,r⟫) ≤ s-a*⟪n,r⟫ := by linarith [mul_le_of_le_one_left hs hb]
        _ ≤ _ := (le_abs_self _).trans h₂
        _ = a*(K*h*(‖r‖*(s+a*‖r‖))) := by ring
        _ ≤ _ := by
          rw [sq]
          gcongr
          · exact le_add_of_nonneg_left hs
          · exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hi (r : E) (hr : r ∈ U) : |s-⟪n,r⟫-t r| ≤ K*h*(s+‖r‖)^2 := by
    apply (he r hr).trans
    rw [sq, ← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left hs
  refine ⟨hn,hp,ho,?_,?_,?_⟩
  · intro r
    by_cases h : r ∈ U
    · exact hl _ h
    rw [ho _ h]
    exact sub_nonpos.mpr (ho' _ h).1
  · intro r
    by_cases h : r ∈ U
    · rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hi _ h)
      exact ⟨(le_sub_iff_add_le.mp h₁).trans (le_max_right _ _),
        max_le (add_nonneg (by positivity) (hp _)) (sub_le_iff_le_add.mp h₂)⟩
    rw [ho _ h, sub_zero, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (ho' r h).2
  · intro r hj
    by_cases h : r ∈ U
    · have hn' : s < ⟪n,r⟫ := by
        by_contra! hz
        exact hj (by rw [jump, flag, flag, indicator_of_mem (show r ∈ face n s from hz),
          indicator_of_mem h, sub_self])
      rw [abs_of_neg (sub_neg.mpr hn')]
      exact ⟨hn'.le.trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hn.le.trans hL) (norm_nonneg _))),
        by linarith only [(abs_le.mp (hi _ h)).1,hp r]⟩
    have hn' : ⟪n,r⟫ ≤ s := by
      by_contra hz
      exact hj (by rw [jump, flag, flag, indicator_of_notMem (show r ∉ face n s from hz),
        indicator_of_notMem h, sub_self])
    rw [abs_of_nonneg (sub_nonneg.mpr hn')]
    exact ho' _ h

end Slice

variable [FiniteDimensional ℝ E] {d : Model E}
namespace Frame
variable (p : Frame d)

def mid (x : d.U) := coord (p.A x) (p.B x) d.T x
def region (x : d.U) (h : ℝ) := (fun r => h • r) ⁻¹' (p.mid x '' d.U)
def height (x : d.U) (h : ℝ) :=
  (p.region x h).indicator (fun r => d.R (invFunOn (p.mid x) d.U (h • r)) / h)

theorem mid_smooth (x : d.U) : ContDiff ℝ 2 (p.mid x) := by
  have := d.smooth
  unfold mid coord
  fun_prop

theorem mid_interior (x : d.U) {y : E} (hy : y ∈ interior d.U) :
    p.mid x y ∈ interior (p.mid x '' d.U) := by
  let D := slope (p.A x) (p.B x) (d.M y)
  have hn : D.det ≠ 0 := slope_nondegenerate (p.pair _ x.property)
    fun v => (mul_nonneg d.cpos.le (sq_nonneg _)).trans (d.elliptic _ (interior_subset hy) v)
  let A := D.toContinuousLinearEquivOfDetNeZero hn
  have hf : HasFDerivAt (p.mid x) A.toContinuousLinearMap y := by
    rw [show A.toContinuousLinearMap = D from D.coe_toContinuousLinearEquivOfDetNeZero hn]
    exact coord_derivative (d.deriv _ (interior_subset hy)) _ _ _
  have ht := ((p.mid_smooth x).contDiffAt.hasStrictFDerivAt hf (by norm_num)).map_nhds_eq_of_equiv
  rw [mem_interior_iff_mem_nhds, ← ht]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp hy)

theorem height_eq (x : d.U) {y r : E} (hy : y ∈ d.U) (he : p.mid x y = h • r) :
    p.height x h r = d.R y / h := by
  have hi : InjOn (p.mid x) d.U := injective (p.pair _ x.property) d.cpos d.lower _
  rw [height, indicator_of_mem (show r ∈ p.region x h from ⟨y,hy,he⟩), ← he,
    hi.leftInvOn_invFunOn hy]

theorem exits (hz : ∀ y ∈ d.U, y ∉ interior d.U → d.R y = 0)
    (x : d.U) (hx : x.val ∈ interior d.U) (h : ℝ) (r : E) (hr : r ∉ p.region x h) :
    ∃ a ∈ Ioc (0:ℝ) 1, a • r ∈ p.region x h ∧ p.height x h (a • r) = 0 := by
  have hi := p.mid_interior x hx
  rw [show p.mid x x = 0 by simp [mid,coord]] at hi
  obtain ⟨a,ha,⟨y,hy,he⟩,hn⟩ := exit_segment
    (d.compact.image (p.mid_smooth x).continuous).isClosed hi
    (show h • r ∉ p.mid x '' d.U from hr)
  have hb : y ∉ interior d.U := fun h => hn (he ▸ p.mid_interior x h)
  rw [smul_comm a h] at he
  refine ⟨a,ha,⟨y,hy,he⟩,?_⟩
  rw [p.height_eq x hy he, hz _ hy hb, zero_div]

end Frame
end NonAffineSinkhorn
