module
public import Formalization.SinkhornBoundary.Supplement.CollarIntegral

/-! Uniform Taylor estimates for the density times the volume element.
Only the second estimate needs an extension of the density. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {k : ℕ} {r t : ℝ} {p x : E} {f : E → ℝ} {L : ℝ≥0}

def inward (U : Set E) (f : E → ℝ) (p : E) := -fderiv ℝ f p (outwardNormal U p)
def densitySlope (U : Set E) (f : E → ℝ) (p : E) := inward U f p - curvature U p * f p
def volumeWeight (U : Set E) (f : E → ℝ) (z : E × ℝ) :=
  jac U z.1 z.2 * f (along U z.1 z.2)

theorem inward_gradient (U : Set E) (f : E → ℝ) (p : E) :
    inward U f p = -⟪outwardNormal U p,chartGradient f p⟫ := by
  rw [inward,real_inner_comm,chartGradient,InnerProductSpace.toDual_symm_apply]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem depth_nn (hx : x ∈ closure U) : 0 ≤ depth U x := by
  rw [depth,infDist_zero_of_mem_closure hx,sub_zero]
  exact infDist_nonneg

theorem domain_bound (hb : Bornology.IsBounded U) (hc : ContinuousOn f (closure U)) :
    ∃ B > (0:ℝ), ∀ x ∈ closure U, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc
  refine ⟨|B|+1,by positivity,fun x hx ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

namespace Tube
variable (u : Tube k U r)
include u

theorem inward_cont (hc : ∀ p ∈ frontier U, ContDiffAt ℝ 2 f p) :
    ContinuousOn (inward U f) (frontier U) := by
  have hd : ContinuousOn (fderiv ℝ f) (frontier U) := fun p hp ↦
    ((hc p hp).continuousAt_fderiv (by norm_num)).continuousWithinAt
  exact (hd.clm_apply (normal_smooth u.opened u.regular).continuousOn).neg

theorem slope_cont (hc : ∀ p ∈ frontier U, ContDiffAt ℝ 2 f p) :
    ContinuousOn (densitySlope U f) (frontier U) :=
  (u.inward_cont hc).sub (u.curvature_continuous.mul
    (fun x hx ↦ (hc x hx).continuousAt.continuousWithinAt))

theorem dist_along (hp : p ∈ frontier U) (ht : 0 ≤ t) : dist (along U p t) p = t := by
  rw [along,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul_of_nonneg ht,
    (regular_normal u.opened u.regular hp).unit,mul_one]

theorem along_lip (hl : LipschitzOnWith L f (closure U)) (hp : p ∈ frontier U)
    (ht : 0 ≤ t) (hr : t < r) :
    |f (along U p t) - f p| ≤ L*t := by
  have he := hl.dist_le_mul _ (u.along_mem hp ht hr) _ hp.1
  rwa [Real.dist_eq,u.dist_along hp ht] at he

theorem jac_first :
    ∃ d > 0, d < r ∧ ∃ K > (0:ℝ), ∀ p ∈ frontier U, ∀ t ∈ seg d, |jac U p t - 1| ≤ K*t := by
  obtain ⟨a,ha,D,hD,he⟩ := u.jac_quad
  obtain ⟨B,hB,hb⟩ := u.frontier_bound u.curvature_continuous
  refine ⟨min a (r/2),lt_min ha (half_pos u.pos),
    (min_le_right _ _).trans_lt (half_lt_self u.pos),D*a+B,by positivity,fun p hp t ht ↦ ?_⟩
  have ht' := ht.2.trans (min_le_left _ _)
  have h := he p hp t (by rwa [abs_of_nonneg ht.1])
  have h₁ := abs_sub_le (jac U p t - 1 + t*curvature U p) 0 (t*curvature U p)
  rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hb p hp) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' ht.1) hD.le
  linarith only [h,h₁,h₂,h₃]

theorem density_first (hu : Bornology.IsBounded U) (hl : LipschitzOnWith L f (closure U)) :
    ∃ d > 0, d < r ∧ ∃ K ≥ (0:ℝ), ∀ p ∈ frontier U, ∀ t ∈ seg d,
      |volumeWeight U f (p,t) - f p| ≤ K*t := by
  obtain ⟨d,hd,hr,K,hK,he⟩ := u.jac_first
  obtain ⟨A,hA,ha⟩ := domain_bound hu hl.continuousOn
  refine ⟨d,hd,hr,K*A+L,by positivity,fun p hp t ht ↦ ?_⟩
  have ht' := ht.2.trans_lt hr
  have hb := ha _ (u.along_mem hp ht.1 ht')
  have hw := u.along_lip hl hp ht.1 ht'
  let v := f (along U p t)
  rw [show volumeWeight U f (p,t) - f p = (jac U p t-1)*v + (v-f p) by
    unfold volumeWeight v; dsimp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (he p hp t ht) hb (abs_nonneg _) (mul_nonneg hK.le ht.1))
    hw).trans_eq (by ring)

theorem density_second (hu : Bornology.IsBounded U)
    (hf : ∀ p ∈ closure U, ContDiffAt ℝ 2 f p) :
    ∃ d > 0, d < r ∧ ∃ K ≥ (0:ℝ), ∀ p ∈ frontier U, ∀ t ∈ seg d,
      |volumeWeight U f (p,t) - f p - densitySlope U f p*t| ≤ K*t^2 := by
  obtain ⟨L,hL⟩ := compact_lipschitz hu.isCompact_closure
    (f := f) (fun _ hp ↦ (hf _ hp).of_le (by norm_num))
  obtain ⟨A,hA,ha⟩ := domain_bound hu hL.continuousOn
  obtain ⟨a,ha',D,hD,he⟩ := u.jac_quad
  obtain ⟨b,hb,Q,hQ,hq⟩ := compact_quad u.compact (f := f) (fun _ hp ↦ hf _ hp.1)
  obtain ⟨B,hB,hB'⟩ := u.frontier_bound u.curvature_continuous
  refine ⟨min (min a b) (r/2),lt_min (lt_min ha' hb) (half_pos u.pos),
    (min_le_right _ _).trans_lt (half_lt_self u.pos),D*A+B*L+Q,by positivity,
    fun p hp t ht ↦ ?_⟩
  obtain ⟨hab,hr⟩ := le_min_iff.mp ht.2
  have ht' := hr.trans_lt (half_lt_self u.pos)
  have ht₀ := ht.1
  let n := outwardNormal U p
  let v := f (along U p t)
  have hv : |v| ≤ A := ha _ (u.along_mem hp ht.1 ht')
  have hn : ‖(-t) • n‖ = t := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht.1,
      (regular_normal u.opened u.regular hp).unit,mul_one]
  have h₁ := he p hp t ((abs_of_nonneg ht.1).trans_le (le_min_iff.mp hab).1)
  have h₂ : |v-f p| ≤ L*t := u.along_lip hL hp ht.1 ht'
  have h₃ : |v-f p-inward U f p*t| ≤ Q*t^2 := by
    have h := hq p hp ((-t) • n) (hn.trans_le (le_min_iff.mp hab).2)
    rwa [hn,Real.norm_eq_abs,map_smul,smul_eq_mul,neg_mul,mul_comm t,neg_smul,
      ← sub_eq_add_neg,← neg_mul] at h
  rw [show volumeWeight U f (p,t) - f p - densitySlope U f p*t =
    (jac U p t-1+t*curvature U p)*v + (-(t*curvature U p))*(v-f p) +
      (v-f p-inward U f p*t) by unfold volumeWeight densitySlope v; dsimp; ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) h₃).trans
  rw [abs_mul,abs_mul,abs_neg,abs_mul,abs_of_nonneg ht.1]
  have h₄ := mul_le_mul h₁ hv (abs_nonneg _) (by positivity)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left (hB' p hp) ht.1) h₂ (abs_nonneg _)
    (by positivity)
  exact (add_le_add (add_le_add h₄ h₅) le_rfl).trans_eq (by ring)

end Tube
end SinkhornBoundary.Collar
