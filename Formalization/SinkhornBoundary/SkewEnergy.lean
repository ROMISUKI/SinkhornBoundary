module

public import Formalization.SinkhornBoundary.SkewBounds

/-! ## The two variational tests have the same integrated expansion -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def skewGap (L h : ℝ) (ρ p : ℝ → ℝ) :=
  let μ := intervalLaw L ρ
  (transportCost (h^2) (oriented p) μ μ).toReal / h^2 -
    (entropicCost (h^2) μ μ).toReal / h^2
def freeTest (h : ℝ) (p : ℝ → ℝ) (z : ℝ × ℝ) := 1-exp (-perturb (oriented p) p h z)
def streamTest (L h A B : ℝ) (ρ p a : ℝ → ℝ) (z : ℝ × ℝ) :=
  (1+ξ L h A B ρ p a z) * (log (1+ξ L h A B ρ p a z)+perturb (oriented p) p h z)
def skewError (A B D : ℝ) := 2*A*∫ r, errorKernel A D (totalWeight A B D) r

variable {L h A B D : ℝ} {ρ a p x y : ℝ → ℝ}

theorem skewError_nn (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) : 0 ≤ skewError A B D :=
  mul_nonneg (by positivity) (error_majorant (total_weight ha hb hd) _ _).mass

namespace Localized

variable (u : Localized L A h ρ a) (v : CurrentBounds L B (current L ρ p))
  (e : Aligned L p x y) (q : SmoothBounds L p D)
include u

theorem plan_int {F : ℝ × ℝ → ℝ} (hf : ContinuousOn F (seg L ×ˢ seg L)) :
    Integrable F (selfPlan L h a) := by
  have hc : Coupling (intervalLaw L ρ) (intervalLaw L ρ) (selfPlan L h a) :=
    (u.scale.value u.pos u.density).1
  let := hc.prob
  exact integrable_compact_ae (u.density.compact.prod u.density.compact) hf (u.density.coupling_ae hc)

include v

theorem xi_mean : ∫ z, ξ L h A B ρ p a z ∂selfPlan L h a = 0 := by
  have hb := u.correction_balanced v
  have hc : Coupling (intervalLaw L ρ) (intervalLaw L ρ) (selfPlan L h a) :=
    (u.scale.value u.pos u.density).1
  have hs := selfPlan_swap u.scale u.pos (ξ L h A B ρ p a)
  have he : (fun z => ξ L h A B ρ p a z.swap) =ᵐ[selfPlan L h a]
      (fun z => -ξ L h A B ρ p a z) := by
    filter_upwards [u.density.coupling_ae hc] with z hz
    rw [ξ,variation, hb.skew z hz, planDensity_swap, neg_div]
    rfl
  rw [integral_congr_ae he, integral_neg] at hs
  exact eq_zero_of_neg_eq hs

include e

theorem sandwich :
    (∫ z, freeTest h p z ∂selfPlan L h a) ≤ skewGap L h ρ p ∧
      skewGap L h ρ p ≤ ∫ z, streamTest L h A B ρ p a z ∂selfPlan L h a := by
  have hd := fun z (_ : z ∈ seg L ×ˢ seg L) => oriented_nonneg p z
  refine ⟨(u.scale.variational_bounds u.density u.pos e.continuous hd e.cont).1, ?_⟩
  apply (u.scale.relative u.density u.pos e.continuous hd e.cont).1
  obtain ⟨hu,hv⟩ := perturb_cont e.continuous e.cont h
  have hw : ContinuousOn (perturb (oriented p) p h) (seg L ×ˢ seg L) := hu.add hv
  obtain ⟨hQ,hk,he⟩ := u.scale.varied_value u.pos u.density (u.correction_balanced v)
    (u.xi_pos v) hw
  exact ⟨_,hQ,hk,he.symm⟩

include q

theorem uniform_jets (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    let R := totalWeight A B D (disp h z)
    JetEstimate h R (U (oriented p) h z) (V (oriented p) p h z)
      (evenTerm L h p z) (oddTerm L h p z) ∧
    |ξ L h A B ρ p a z| ≤ h*R ∧
    |ξ L h A B ρ p a z + oddTerm L h p z| ≤ h*losses L h ρ a z*R := by
  have h₀ := (jet_weight q.pos.le).nn (disp h z)
  have h₁ := (xi_weight v.pos.le A).nn (disp h z)
  have h₂ := (match_weight u.Apos.le v.pos.le q.pos.le).nn (disp h z)
  have hl := u.pos.trans_le (losses_parts u.pos ρ a L z).1
  exact ⟨e.jet_estimate q u.pos u.small z hz (by unfold totalWeight; linarith),
    (u.xi_size v z hz).2.trans (mul_le_mul_of_nonneg_left (by unfold totalWeight; linarith) u.pos.le),
    (u.xi_match v q z hz).trans (mul_le_mul_of_nonneg_left (by unfold totalWeight; linarith)
      (mul_nonneg u.pos.le hl.le))⟩

theorem match_squared :
    ∫ z, (ξ L h A B ρ p a z + V (oriented p) p h z)^2 ∂selfPlan L h a ≤
      (2*A*∫ r, (A^2*(4*(totalWeight A B D r)^2))*G r)*h^3 := by
  have w := total_weight u.Apos.le v.pos.le q.pos.le
  have k := ((Weight.const (sq_nonneg A)).mul
    ((Weight.const (by norm_num : (0:ℝ) ≤ 4)).mul (w.pow 2))).gaussian
  rw [selfPlan_integral u.scale u.pos, show (2*A*∫ r, (A^2*(4*(totalWeight A B D r)^2))*G r)*h^3 =
    h^2*(2*A*∫ r, (A^2*(4*(totalWeight A B D r)^2))*G r)*h by ring]
  apply (le_abs_self _).trans
  apply u.estimate k (sq_nonneg h)
  intro z hz
  obtain ⟨j,hs,hm⟩ := u.uniform_jets v e q z hz
  have hh := u.pos
  have hg := G_pos (disp h z)
  have ht := (losses_parts hh ρ a L z).1
  change |planDensity h a z * _| ≤ _
  rw [abs_mul,abs_of_pos (u.scale.density_pos hh z hz),abs_of_nonneg (sq_nonneg _),plan_formula]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (u.mul_le z hz) (by positivity))
    (j.square ht hs hm) (sq_nonneg _) (by positivity)).trans_eq (by ring)

theorem tests :
    |(∫ z, freeTest h p z ∂selfPlan L h a) - ∫ z, leading L h p z ∂selfPlan L h a| ≤
        skewError A B D*h^3 ∧
    |(∫ z, streamTest L h A B ρ p a z ∂selfPlan L h a) -
        ∫ z, leading L h p z ∂selfPlan L h a| ≤ skewError A B D*h^3 := by
  obtain ⟨hu,hv⟩ := perturb_cont e.continuous e.cont h
  have hw : ContinuousOn (perturb (oriented p) p h) (seg L ×ˢ seg L) := hu.add hv
  have hξ := u.xi_cont v
  have hc : ContinuousOn (fun z => 1+ξ L h A B ρ p a z) (seg L ×ˢ seg L) :=
    continuousOn_const.add hξ
  have hl : ContinuousOn (leading L h p) (seg L ×ˢ seg L) := by
    have hd := box_left q.slope_cont
    unfold leading evenTerm oddTerm H disp
    fun_prop
  have hf : ContinuousOn (freeTest h p) (seg L ×ˢ seg L) := continuousOn_const.sub hw.neg.rexp
  have hs : ContinuousOn (streamTest L h A B ρ p a) (seg L ×ˢ seg L) :=
    hc.mul ((hc.log (fun z hz => (u.xi_pos v z hz).ne')).add hw)
  have w := total_weight u.Apos.le v.pos.le q.pos.le
  have hz := selfPlan_skew u.scale u.pos (oriented p) p
  have hi : Integrable (fun z => ξ L h A B ρ p a z + V (oriented p) p h z) (selfPlan L h a) :=
    (u.plan_int hξ).add (u.plan_int hv)
  have hj : (∫ z, ξ L h A B ρ p a z + V (oriented p) p h z ∂selfPlan L h a) = 0 := by
    rw [integral_add (u.plan_int hξ) (u.plan_int hv), hz, u.xi_mean v, add_zero]
  have ht {F J : ℝ × ℝ → ℝ} (iF : Integrable F (selfPlan L h a))
      (iJ : Integrable J (selfPlan L h a)) (hJ : ∫ z, J z ∂selfPlan L h a = 0) :
      (∫ z, F z ∂selfPlan L h a) - (∫ z, leading L h p z ∂selfPlan L h a) =
        ∫ z, F z-J z-leading L h p z ∂selfPlan L h a := by
    have hsub : Integrable (fun z => F z - J z) (selfPlan L h a) := iF.sub iJ
    rw [integral_sub hsub (u.plan_int hl), integral_sub iF iJ,hJ,sub_zero]
  rw [ht (u.plan_int hf) (u.plan_int hv) hz, ht (u.plan_int hs) hi hj]
  constructor
  · apply u.taylor_integral q w
    intro z hmem
    have t := (u.uniform_jets v e q z hmem).1
    apply t.lower.trans
    have hr := t.nn
    rw [pow_succ h 2,perturb]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (losses_parts u.pos ρ a L z).1 (sq_nonneg _))
      (by unfold cubicBound; positivity)
  · apply u.taylor_integral q w
    intro z hmem
    obtain ⟨t,h₁,h₂⟩ := u.uniform_jets v e q z hmem
    have hl' := (losses_parts u.pos ρ a L z).1
    apply (t.upper hl' h₁ h₂ (u.xi_size v z hmem).1).trans
    have hr := t.nn
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (mul_nonneg (sq_nonneg h) (u.pos.le.trans hl'))

theorem gap_leading :
    |skewGap L h ρ p - ∫ z, leading L h p z ∂selfPlan L h a| ≤ skewError A B D*h^3 := by
  obtain ⟨h₁,h₂⟩ := u.tests v e q
  obtain ⟨h₃,h₄⟩ := u.sandwich v e
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Localized
end SinkhornBoundary
