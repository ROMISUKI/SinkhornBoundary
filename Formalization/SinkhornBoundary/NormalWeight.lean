module

public import Formalization.SinkhornBoundary.CollarBounds
public import Formalization.SinkhornBoundary.NormalMoments

/-! ## Density times the Jacobian along an inward ray -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {f : E → ℝ} {p : E} {r t : ℝ} {k : ℕ} {L : ℝ≥0}

def normalWeight (U : Set E) (f : E → ℝ) (p : E) (t : ℝ) :=
  tubeJacobian U (t,p)*f (normalRay U (t,p))

def inwardDerivative (U : Set E) (f : E → ℝ) (p : E) :=
  -fderiv ℝ f p (outwardNormal U p)

def weightSlope (U : Set E) (f : E → ℝ) (p : E) :=
  inwardDerivative U f p - curvature U p * f p

namespace Tube

variable (q : Tube U k r)
include q

theorem weight_cont (hf : ContinuousOn f (closure U)) (hp : p ∈ frontier U) :
    ContinuousOn (normalWeight U f p) (seg r) := by
  have hj : ContinuousOn (fun t => tubeJacobian U (t,p)) (seg r) := by
    intro t _
    have hv : ContinuousAt (fun a : ℝ => (a,p)) t := by fun_prop
    exact ((tubeJacobian_cont q.opened q.regular (z := (t,p)) hp).comp
      (f := fun a : ℝ => (a,p)) (x := t) hv).continuousWithinAt
  have hc : Continuous (fun t => normalRay U (t,p)) := by
    simp only [normalRay]
    fun_prop
  exact hj.mul (hf.comp hc.continuousOn (fun _ ht => q.ray_closure hp ht))

omit [FiniteDimensional ℝ E] in
theorem ray_segment (hp : p ∈ frontier U) (ht : t ∈ seg r) :
    segment ℝ p (normalRay U (t,p)) ⊆ closure U := by
  rw [segment_eq_image']
  rintro _ ⟨s,hs,rfl⟩
  have hm : s*t ∈ seg r := ⟨mul_nonneg hs.1 ht.1,
    (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩
  convert q.ray_closure hp hm using 1
  simp only [normalRay,mul_smul,smul_sub]
  abel

theorem weight_first (hb : Bornology.IsBounded U) (hl : LipschitzOnWith L f (closure U)) :
    ∃ D ≥ 0, ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t →
      |(seg r).indicator (normalWeight U f p) t - f p - 0*t| ≤ D*t^1 := by
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨A,hA,ha⟩ := q.jacobian_first
  obtain ⟨x,hx⟩ := q.ne
  have hB₀ := (norm_nonneg _).trans (hB _ hx.1)
  have hr := q.pos
  refine ⟨A*B+L+B/r,by positivity,fun p hp =>
    extend_linear hr (by positivity) (hB _ hp.1) (fun t ht => ?_)⟩
  let y := normalRay U (t,p)
  have hy := q.ray_closure hp ht
  have h₁ := hl.dist_le_mul _ hy _ hp.1
  rw [Real.dist_eq,q.ray_dist hp ht] at h₁
  have h₂ : |tubeJacobian U (t,p)-1| ≤ A*t := by
    simpa only [abs_of_nonneg ht.1] using ha _ (q.strip hp ht)
  rw [normalWeight,show tubeJacobian U (t,p)*f y-f p =
    (tubeJacobian U (t,p)-1)*f y+(f y-f p) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul h₂ (hB _ hy) (abs_nonneg _) (mul_nonneg hA ht.1))
    h₁).trans_eq (by ring)

theorem slope_cont (hf : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) :
    ContinuousOn (weightSlope U f) (frontier U) := by
  have hc : ContinuousOn (fderiv ℝ f) (frontier U) :=
    fun x hx => ((hf x hx.1).continuousAt_fderiv (by norm_num)).continuousWithinAt
  exact (hc.clm_apply (normal_smooth q.opened q.regular).continuousOn).neg.sub
    ((curvature_cont q.opened q.regular).mul (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt))

theorem weight_second (hb : Bornology.IsBounded U)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) :
    ∃ D ≥ 0, ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t →
      |(seg r).indicator (normalWeight U f p) t - f p - weightSlope U f p*t| ≤ D*t^2 := by
  have hc : ContinuousOn f (closure U) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc
  obtain ⟨M,hM⟩ := q.compact.exists_bound_of_continuousOn (q.slope_cont hf)
  obtain ⟨H,hH⟩ := q.compact.exists_bound_of_continuousOn (curvature_cont q.opened q.regular)
  obtain ⟨L,hL⟩ := compact_lipschitz (f := f) hb.isCompact_closure
    (fun x hx => (hf x hx).of_le (by norm_num))
  obtain ⟨A,hA,ha⟩ := q.jacobian_second
  obtain ⟨D,hD,hd⟩ := compact_taylor hb.isCompact_closure hf
  obtain ⟨x,hx⟩ := q.ne
  have hB₀ := (norm_nonneg _).trans (hB _ hx.1)
  have hH₀ := (norm_nonneg _).trans (hH _ hx)
  have hM₀ := (norm_nonneg _).trans (hM _ hx)
  have hr := q.pos
  refine ⟨D + A*B + H*L + B/r^2 + M/r,by positivity,fun p hp =>
    extend_quadratic hr (by positivity) (hB _ hp.1) (hM _ hp) (fun t ht => ?_)⟩
  let y := normalRay U (t,p)
  have hy := q.ray_closure hp ht
  have h₁ := hL.dist_le_mul _ hy _ hp.1
  rw [Real.dist_eq,q.ray_dist hp ht] at h₁
  have h₂ : |tubeJacobian U (t,p)-1+t*curvature U p| ≤ A*t^2 := ha _ (q.strip hp ht)
  have h₃ : |f y-f p-inwardDerivative U f p*t| ≤ D*t^2 := by
    have e := hd p y (q.ray_segment hp ht)
    rw [Real.norm_eq_abs,← dist_eq_norm,q.ray_dist hp ht,
      show y-p = -(t • outwardNormal U p) by unfold y normalRay; abel,map_neg,map_smul,
      smul_eq_mul] at e
    rw [inwardDerivative,neg_mul,mul_comm (fderiv ℝ f p _)]
    exact e
  have ht' := ht.1
  have h₄ := mul_le_mul h₂ (show |f y| ≤ B from hB _ hy) (abs_nonneg _) (by positivity)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left (show |curvature U p| ≤ H from hH p hp) ht')
    h₁ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₄
  rw [show t*|curvature U p| = |t*curvature U p| by rw [abs_mul,abs_of_nonneg ht'],
    ← abs_mul] at h₅
  change |tubeJacobian U (t,p)*f y - f p - (inwardDerivative U f p-curvature U p*f p)*t| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅]

end Tube
end SinkhornBoundary
