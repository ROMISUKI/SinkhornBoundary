module

public import Formalization.NonAffineSinkhorn.Defining

/-! Apply the geometric criterion to a regular defining function. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Filter
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn

theorem quotient_remainder {a b x y u v z d K L C r : ℝ}
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) (ha : d ≤ a)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (he : |b*y-a*x-u| ≤ K*r^2) (hn : |u+a*v| ≤ a*x*(C*r))
    (hl : |b-a| ≤ L*r) (hg : y ≤ x+z*r) (hz : 0 ≤ z) :
    |x-v-y| ≤ (C + (K+L+L*z)/d) * r * (x+r) := by
  have hp := hd.trans_le ha
  have h₁ : |(b-a)*y| ≤ L*r*(x+z*r) := by
    rw [abs_mul, abs_of_nonneg hy]
    exact mul_le_mul hl hg hy (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [show a * |x-v-y| = |a*(x-v-y)| by rw [abs_mul, abs_of_pos hp]]
  rw [show a*(x-v-y) = (b-a)*y - (b*y-a*x-u) - (u+a*v) by ring]
  apply ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ he)) hn)).trans
  have h₂ : (K+L+L*z) ≤ a*((K+L+L*z)/d) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm (K+L+L*z)]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ r*(x+r)),
    show 0 ≤ a*C*r^2 by positivity, show 0 ≤ L*r^2 by positivity,
    show 0 ≤ (K+L*z)*r*x by positivity]

namespace Model.Defining
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E} {F : E → ℝ} (H : s.Defining F)
include H

theorem depth_lip (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ s.U, ∀ y ∈ s.U, s.R x - s.R y ≤ L * ‖y-x‖ := by
  have hs : ContDiffOn ℝ 1 s.R s.U := by
    apply ContDiffOn.congr _ he
    exact ((H.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffOn.div
      H.speed_smooth fun _ hx => (H.speed_pos hx).ne')
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith one_ne_zero s.convex s.compact
  refine ⟨L,L.coe_nonneg,fun x hx y hy => ?_⟩
  have h := hL.dist_le_mul x hx y hy
  rw [Real.dist_eq, dist_comm, dist_eq_norm] at h
  exact (le_abs_self _).trans h

theorem plane_bound (p : Frame s) (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ interior s.U, ∀ n : E,
      (∀ v : E, |fderiv ℝ F x v + s.speed F x * ⟪n,p.A x v⟫| ≤ F x * ‖p.A x v‖) →
      ∀ y ∈ s.U, |s.R x - ⟪n,p.A x (y-x)⟫ - s.R y| ≤ D*‖y-x‖*(s.R x+‖y-x‖) := by
  obtain ⟨z,hz,hz'⟩ := H.depth_lip he
  obtain ⟨a,ha,ha'⟩ := H.speed_min
  obtain ⟨K,hK,ht⟩ := H.taylor
  obtain ⟨L,hL⟩ := H.speed_smooth.exists_lipschitzOnWith one_ne_zero s.convex s.compact
  obtain ⟨C,hC⟩ := s.compact.exists_bound_of_continuousOn p.ca.continuousOn
  refine ⟨|C| + (K+L+L*z)/a, by positivity, ?_⟩
  intro x hx n hu y hy
  have hx' := interior_subset hx
  have hf (w : E) (hw : w ∈ s.U) : s.speed F w * s.R w = F w := by
    rw [he _ hw, mul_div_cancel₀ _ (H.speed_pos hw).ne']
  have h := hL.dist_le_mul y hy x hx'
  rw [Real.dist_eq, dist_eq_norm] at h
  apply quotient_remainder (a := s.speed F x) (b := s.speed F y) (u := fderiv ℝ F x (y-x))
    (norm_nonneg _) (s.rn _) (s.rn _) ha (ha' _ hx') hK L.coe_nonneg (abs_nonneg _) _ _ h _ hz
  · rw [hf _ hx',hf _ hy]
    exact ht _ hx' _ hy
  · rw [hf _ hx']
    exact (hu _).trans (mul_le_mul_of_nonneg_left
      (((p.A x).toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((hC _ hx').trans (le_abs_self _)) (norm_nonneg _))) (H.inside _ hx).le)
  · have h' := hz' _ hy _ hx'
    rw [norm_sub_rev] at h'
    linarith

variable [Nontrivial E]

theorem depth (p : Frame s) (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x) : p.Depth := by
  have hz (y) (hy : y ∈ s.U) (hi : y ∉ interior s.U) : s.R y = 0 := by
    rw [he _ hy, H.zero _ hy hi, zero_div]
  obtain ⟨D,hD,hd⟩ := H.plane_bound p he
  refine ⟨hz,H.depth_lip he,D,hD,?_⟩
  intro x hx
  obtain ⟨n,hn,hu⟩ := H.normal p hx
  exact ⟨n,hn,hd x hx n hu⟩

def normalized : Model E :=
  { s with
    R := H.depth_exists.choose
    cr := H.depth_exists.choose_spec.1
    rn := H.depth_exists.choose_spec.2.1
    rp := H.depth_exists.choose_spec.2.2.1 }

omit [Nontrivial E] in
theorem normalized_eq : ∀ x ∈ s.U, H.normalized.R x = F x / s.speed F x :=
  H.depth_exists.choose_spec.2.2.2

theorem normalized_depth (p : Frame H.normalized) : p.Depth := by
  have h : H.normalized.Defining F := ⟨H.smooth,H.inside,H.zero,H.regular⟩
  exact h.depth p H.normalized_eq

variable [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure s.μ]

theorem normalized_limit [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    let p := H.normalized.frame
    Tendsto (fun h : ℝ => (s.value h - p.layer h)/h^2) (𝓝[>] 0)
      (𝓝 (∫ x in s.U, p.integrand b x)) := by
  intro p
  have : IsProbabilityMeasure H.normalized.μ := ‹IsProbabilityMeasure s.μ›
  exact p.value_interior b (H.normalized_depth p)

end Model.Defining
end NonAffineSinkhorn
