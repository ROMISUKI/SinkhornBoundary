module

public import Formalization.NonAffineSinkhorn.ConeLayer

/-! Uniform integrability of the rescaled boundary layer on the sphere
times the full half-line. The cutoff error is covered by the linear term. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Cone

theorem exp_decrease {k x b t : ℝ} (hk : 0 < k) (hx : b*t ≤ x) :
    exp (-k*x) ≤ exp (-(k*b)*t) := by
  rw [← neg_mul k b,mul_assoc]
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hk.le))

theorem abs_triple {x y z a b c : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c) :
    |x+y+z| ≤ a+b+c :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz)

theorem doubled {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |2*x*y| ≤ 2*a*b := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (abs_nonneg _)
    (mul_nonneg (by norm_num) ((abs_nonneg _).trans hx))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {F f : E → ℝ} {c : E}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure s.μ]

namespace Model.Defining

theorem error_dom (H : s.Defining F) (p : Frame s) (hc : c ∈ interior s.U)
    (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
    (hf : ContDiffOn ℝ 1 f s.U) {r : E → s.U} (hr : ∀ x : s.U, r x = x) :
    ∃ M : ℝ → ℝ, Integrable M ν ∧ ∀ h : ℝ, 0 < h → ∀ u : Dir E, ∀ t : ℝ, 0 < t →
      |error s c (density p f r) (lead s F f c) h u t| ≤ M t := by
  obtain ⟨d,hd,hb⟩ := H.depth_lower hc he
  obtain ⟨K,hK,hk⟩ := H.depth_error hc he
  obtain ⟨A,hA,B,hB,hf'⟩ := jac_bounds hc hf
  obtain ⟨a,ha,L,hL,hl⟩ := s.profile.log_decay
  obtain ⟨b,hb',D,hD,hv⟩ := Radial.log_lip s.profile
  obtain ⟨k,hk',C,hC,hw⟩ := p.chart_decay (H.depth p he)
  let M := fun t : ℝ => 2*((A+B)*t)*(L*exp (-(a*d)*t)) +
    2*A*(D*exp (-(b*d)*t)*(K*t^2)) + A*(C*exp (-(k*d)*t))
  refine ⟨M,?_,?_⟩
  · have h₁ := (poly_exp_int 1 (mul_pos ha hd)).const_mul (2*(A+B)*L)
    have h₂ := (poly_exp_int 2 (mul_pos hb' hd)).const_mul (2*A*D*K)
    have h₃ := (poly_exp_int 0 (mul_pos hk' hd)).const_mul (A*C)
    apply ((h₁.add h₂).add h₃).congr
    filter_upwards with t
    simp only [Pi.add_apply,M]
    ring
  intro h hh u t ht
  obtain ⟨h₁,h₂⟩ := hb u
  obtain ⟨h₃,h₄⟩ := hf' u
  have h₅ := mul_le_mul_of_nonneg_right h₁ ht.le
  have ha' := (mul_pos hd ht).trans_le h₅
  have hlog := (hl _ ha'.le).trans (mul_le_mul_of_nonneg_left (exp_decrease ha h₅) hL.le)
  by_cases ht' : h*t < 1
  · have hs : h*t ∈ Icc (0:ℝ) 1 := ⟨(mul_pos hh ht).le,ht'.le⟩
    obtain ⟨hu,hj⟩ := h₄ _ hs
    let x := line s c u (h*t)
    have hx : d*t ≤ s.R x/h := by
      rw [le_div_iff₀ hh]
      exact le_trans (le_of_eq (by ring)) (h₂ _ hs)
    have hv' := hv _ _ _ (mul_pos hd ht).le hx h₅
    have hδ : |s.R x/h-rate s F c u*t| ≤ K*t^2*h := by
      rw [div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh,
        show h * (rate s F c u*t) = rate s F c u*(h*t) by ring]
      exact (hk _ _ hs).trans_eq (by ring)
    have hw' := hw h hh (r x)
    have hvx : (r x).val = x := congrArg Subtype.val (hr ⟨x,line_mem hc u hs⟩)
    rw [hvx] at hw'
    rw [error_eq _ _ _ _ ha' ht']
    apply abs_triple
    · apply doubled _ hlog
      rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
      apply hj.trans
      rw [mul_comm h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) ht.le) hh.le
    · apply doubled hu
      rw [abs_div,abs_of_pos hh,div_le_iff₀ hh, mul_assoc _ (K*t^2)]
      rw [← neg_mul b d,mul_assoc (-b)]
      exact hv'.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
    rw [abs_mul]
    exact mul_le_mul hu (hw'.trans (mul_le_mul_of_nonneg_left (exp_decrease hk' hx) hC))
      (abs_nonneg _) hA
  rw [error,sample,ite_eq_right ht',zero_sub,lead,max_eq_right ha'.le,abs_div,abs_neg,abs_of_pos hh]
  have hq : |f (edge s c u)|/h ≤ (A+B)*t := by
    rw [div_le_iff₀ hh,mul_assoc,mul_comm t]
    exact h₃.trans ((le_add_of_nonneg_right hB).trans
      (le_mul_of_one_le_right (add_nonneg hA hB) (le_of_not_gt ht')))
  unfold M
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [← abs_of_pos hh,← abs_div,mul_div_right_comm,mul_div_assoc]
  apply doubled _ hlog
  rwa [abs_div,abs_of_pos hh]

end Model.Defining
end NonAffineSinkhorn
