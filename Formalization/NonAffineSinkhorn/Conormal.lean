module

public import Formalization.NonAffineSinkhorn.Normalize
public import Formalization.NonAffineSinkhorn.Secant

/-! The outward unit conormal in midpoint coordinates, and the speed
correction incurred by extending a defining function into the interior. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric NormedSpace
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Moving Slice Local
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Model E} {F : E → ℝ} {z : E}

namespace Frame
variable (p : Frame s)

def omega (F : E → ℝ) (x : E) := covector (p.A x) (fderiv ℝ F x)
def outer (F : E → ℝ) (x : E) := -normalize (p.omega F x)

theorem omega_cont (hf : ContDiff ℝ 2 F) : Continuous (p.omega F) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((hf.continuous_fderiv (by norm_num)).clm_comp p.ci)

theorem omega_deriv (F : E → ℝ) (x v : E) :
    fderiv ℝ F x v = -‖p.omega F x‖ * ⟪p.outer F x,p.A x v⟫ := by
  rw [outer,inner_neg_left,neg_mul_neg,← real_inner_smul_left,norm_smul_normalize]
  exact (p.covector_apply x _ _).symm

theorem omega_sq (F : E → ℝ) {x : E} (hx : x ∈ s.U) :
    s.speed F x ^ 2 = F x ^ 2 + ‖p.omega F x‖ ^ 2 := by
  rw [Model.speed,p.speed_sq_eq F hx,sq_sqrt (by positivity)]
  rfl

end Frame

namespace Model.Defining
variable (H : s.Defining F) (p : Frame s)
include H

theorem speed_at (hz : z ∈ s.U) : ContDiffAt ℝ 1 (s.speed F) z := by
  have h₁ := H.smooth.fderiv_right (m := 1) (by norm_num)
  have h₂ := s.smooth.fderiv_right (m := 1) (by norm_num)
  have hi : ContDiffAt ℝ 1 (fun x => (fderiv ℝ s.T x).inverse) z :=
    (s.invertible hz).contDiffAt_map_inverse.comp z h₂.contDiffAt
  have h₃ : ContDiff ℝ 1 (fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F x)) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp h₁
  have ht : ContDiffAt ℝ 1 (s.speedSq F) z :=
    ((H.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt.pow 2).add
      (h₁.contDiffAt.clm_apply (hi.clm_apply h₃.contDiffAt))
  exact ht.sqrt (sqrt_pos.mp (H.speed_pos hz)).ne'

theorem omega_on (hz : z ∈ s.U) (hi : z ∉ interior s.U) :
    ‖p.omega F z‖ = s.speed F z := by
  have he := p.omega_sq F hz
  rw [H.zero _ hz hi,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (H.speed_pos hz).le).mp he.symm

theorem outer_cont (hz : z ∈ s.U) (hi : z ∉ interior s.U) :
    ContinuousAt (p.outer F) z := by
  have h := (p.omega_cont H.smooth).continuousAt (x := z)
  have hn : ‖p.omega F z‖ ≠ 0 := (H.omega_on p hz hi).trans_ne (H.speed_pos hz).ne'
  exact ((h.norm.inv₀ hn).smul h).neg

theorem outer_plane {x : E} (hx : x ∈ interior s.U) (v : E) :
    |fderiv ℝ F x v + s.speed F x * ⟪p.outer F x,p.A x v⟫| ≤ F x * ‖p.A x v‖ := by
  have hf := H.inside x hx
  have hs := H.speed_pos (interior_subset hx)
  have he := p.omega_sq F (interior_subset hx)
  have h : |s.speed F x - ‖p.omega F x‖| ≤ F x := by
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg (p.omega F x)]
  have hu : ‖p.outer F x‖ ≤ 1 := by
    rw [Frame.outer,norm_neg]
    by_cases h₀ : p.omega F x = 0
    · simp [h₀]
    exact (norm_normalize h₀).le
  rw [p.omega_deriv,← add_mul,neg_add_eq_sub,abs_mul]
  exact mul_le_mul h ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)) (abs_nonneg _) hf.le

variable {x : ℝ → s.U} {a : ℝ}

theorem norm_gap (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
    (hz : z ∈ s.U) (hi : z ∉ interior s.U)
    (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
    (ha : Tendsto (fun h => s.R (x h)/h) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun h => (‖p.omega F (x h)‖ - s.speed F (x h))/h) (𝓝[>] 0) (𝓝 0) := by
  have hs := (H.speed_at hz).continuousAt.tendsto.comp hx
  have hF := (H.smooth.continuous.tendsto _).comp hx
  have hw := ((p.omega_cont H.smooth).tendsto _).comp hx
  have ht := (((ha.mul hs).mul hF).neg).div (hw.norm.add hs)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (H.speed_pos hz)).ne'
  rw [H.zero z hz hi,mul_zero,neg_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn := H.speed_pos (x h).property
  have hp : 0 < h := hh
  have hm := add_pos_of_nonneg_of_pos (norm_nonneg (p.omega F (x h))) hn
  simp only [Pi.div_apply,comp_apply,he _ (x h).property]
  field_simp
  nlinarith only [p.omega_sq F (x h).property]

theorem controlled [Nontrivial E] (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
    (hz : z ∈ s.U) (hi : z ∉ interior s.U)
    (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
    (hx' : ∀ᶠ h in 𝓝[>] (0:ℝ), (x h).val ∈ interior s.U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Control (p.outer F (x h)) (p.region (x h) h) (p.height (x h) h) (s.R (x h)/h) h K L := by
  obtain ⟨D,hD,hd⟩ := H.plane_bound p he
  obtain ⟨K,hK,L,hL,hc⟩ := p.control_at (H.depth p he) hD
  refine ⟨K,hK,L,hL,?_⟩
  have ht := (((p.omega_cont H.smooth).tendsto _).comp hx).norm
  rw [H.omega_on p hz hi] at ht
  filter_upwards [hx',ht.eventually_const_lt (H.speed_pos hz),self_mem_nhdsWithin] with h hu hw hh
  apply hc (x h) hu _ _ (hd _ hu _ (H.outer_plane p hu)) _ hh
  rw [Frame.outer,norm_neg]
  exact norm_normalize (norm_pos_iff.mp hw)

end Model.Defining
end NonAffineSinkhorn
