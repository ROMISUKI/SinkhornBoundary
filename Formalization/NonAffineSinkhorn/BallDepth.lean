module

public import Formalization.NonAffineSinkhorn.BallModels

/-! The cross depth 3/2 times the Euclidean depth and the target depth
in source coordinates. The nonlinear target correction decays exponentially. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem speed_gap {x : E} (hx : x ∈ body E) : |3/2 - √(lam x)| ≤ 4 * depth x := by
  have h : ‖x‖ ≤ 1 := by simpa [body] using hx
  have h' : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr h
  have he : √(lam x) ≤ 3/2 := by
    rw [sqrt_le_left (by norm_num : (0:ℝ) ≤ 3/2),lam]
    nlinarith [norm_nonneg x]
  rw [abs_of_nonneg (sub_nonneg.mpr he),depth_eq hx]
  have hu := sq_sqrt (lam_pos x).le
  have hl := mul_nonneg (sub_nonneg.mpr he) (sqrt_nonneg (lam x))
  have hv : 9/4 - lam x ≤ 15/4 * (1-‖x‖) := by
    unfold lam
    linarith only [sq_nonneg (1-‖x‖)]
  linarith only [hu,hl,hv,h']

theorem normal_frame {A B : E ≃L[ℝ] E} {x n : E} (hn : ‖n‖ = 1) (he : ‖x‖ • n = x)
    (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫)
    (hf : ∀ v, B (fderiv ℝ T x v) = A v) :
    ∃ m : E, ‖m‖ = 1 ∧ ∀ v, ⟪m,A v⟫ = √(lam x)*⟪n,v⟫ := by
  have h (v : E) : ⟪A n,A v⟫ = lam x * ⟪n,v⟫ := by rw [← hf v,hp,eigen hn he]
  have hm : ‖A n‖ = √(lam x) := by
    rw [← sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,h,
      real_inner_self_eq_norm_sq, hn,one_pow,mul_one]
  have ha := sqrt_pos.mpr (lam_pos x)
  refine ⟨(√(lam x))⁻¹ • A n,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hm,inv_mul_cancel₀ ha.ne']
  intro v
  rw [real_inner_smul_left,h,← mul_assoc]
  congr 1
  field_simp
  exact (sq_sqrt (lam_pos x).le).symm

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem cross_depth (a : Param) : (crossFrame E a).Depth := by
  let p := crossFrame E a
  constructor
  · intro x hx hi
    change 3/2 * depth x = 0
    exact mul_eq_zero_of_right _ ((depth_ok E a).zero _ hx hi)
  · refine ⟨3/2,by norm_num,?_⟩
    intro x hx y hy
    have h := depth_lip.dist_le_mul x y
    rw [Real.dist_eq,dist_comm,dist_eq_norm] at h
    change 3/2 * depth x - 3/2 * depth y ≤ _
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa using (le_abs_self _).trans h
  · refine ⟨7,by norm_num,?_⟩
    intro x hx
    have hx' : x ∈ body E := interior_subset hx
    obtain ⟨n,hn,he,hd⟩ := radial_normal _ hx'
    obtain ⟨m,hm,hu⟩ := normal_frame hn he (p.pair x hx') (p.factor x hx')
    refine ⟨m,hm,?_⟩
    intro y hy
    change |3/2 * depth x - ⟪m,p.A x (y-x)⟫ - 3/2 * depth y| ≤
      7*‖y-x‖*(3/2*depth x + ‖y-x‖)
    rw [hu,show 3/2 * depth x - √(lam x) * ⟪n,y-x⟫ - 3/2 * depth y =
      3/2 * (depth x - ⟪n,y-x⟫ - depth y) + (3/2-√(lam x))*⟪n,y-x⟫ by ring]
    have hg := abs_real_inner_le_norm n (y-x)
    rw [hn,one_mul] at hg
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    have ht := mul_le_mul (speed_gap hx') hg (abs_nonneg _)
      (mul_nonneg (by norm_num) (depth_nonneg _))
    linarith only [hd _ hy,ht,mul_nonneg (depth_nonneg x) (norm_nonneg (y-x)),sq_nonneg ‖y-x‖]

theorem target_depth (a : Param) : (targetFrame E a).Depth :=
  ⟨(depth_ok E a).zero,(depth_ok E a).lip,(depth_ok E a).plane⟩

end NonAffineSinkhorn.Radial
