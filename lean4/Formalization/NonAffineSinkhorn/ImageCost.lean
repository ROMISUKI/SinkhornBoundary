module

public import Formalization.NonAffineSinkhorn.ImageRow

/-! Passage to the target self infimum. The repair uses small balls
in the source labels; both the reference law and the coupling are
transported together. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice Model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def φY (x : X.U) := ‖P.target x‖^2/2

theorem self_bregman (x y : X.U) :
    bregman P.target P.target P.φY (x,y) = symCost P.target P.target (x,y) := by
  rw [bregman,symCost,real_inner_self_eq_norm_sq,norm_sub_sq_real,inner_sub_left,
    real_inner_self_eq_norm_sq,φY,φY]
  ring

theorem self_support (x y : X.U) :
    P.φY y + ⟪P.target x-P.target y,P.target y⟫ ≤ P.φY x := by
  have he := P.self_bregman x y
  rw [bregman,symCost,real_inner_self_eq_norm_sq] at he
  linarith only [he,sq_nonneg ‖P.target x-P.target y‖]

theorem tilt_zero (h : ℝ) : tilt P.target P.target P.φY (fun _ => 0) (h^2) = fun _ => 0 := by
  funext ⟨x,y⟩
  simp [tilt,P.self_bregman]

variable [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure X.prob] {h : ℝ}

def valueY (h : ℝ) := centered X.prob X.prob P.target P.target P.gY P.gY (h^2)
  ((finrank ℝ E:ℝ)*log (h*√π))
def layerY (h : ℝ) := 2*ent X.prob (P.profileY h) + massDefect X.prob (P.trialY h) P.weightY

theorem residual_integral {G : X.U × X.U → ℝ} (hg : Continuous G) :
    (∫ x, residual X.prob G x ∂X.prob) = 1 - ∫ z, G z ∂X.prob.prod X.prob := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  have hi := compact_int (μ := X.prob.prod X.prob) hg
  rw [integral_prod _ hi]
  simp only [residual]
  rw [integral_sub (integrable_const _) hi.integral_prod_left,integral_const,probReal_univ,one_smul]

theorem layerY_row (hh : 0 < h) :
    P.layerY h = ∫ x, 2*log (P.profileY h x) + residual X.prob (P.flatY h) x ∂X.prob := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  rw [integral_add ((compact_int ((P.profile_cont hh).log
    (fun x => (P.profile_pos hh x).ne'))).const_mul _)
    (compact_int (residual_cont X.prob (P.flat_cont hh))),integral_const_mul,
    residual_integral (P.flat_cont hh)]
  rfl

theorem valueY_bound : ∃ D > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ A : ℝ, 0 ≤ A → (∀ x, |residual X.prob (P.trialY h) x| ≤ A*h) → A*D*h ≤ 1/2 →
    |P.valueY h - (P.layerY h + gradEnergy X.prob (P.trialY h) P.weightY)| ≤
      3*D*(∫ x, residual X.prob (P.trialY h) x^2 ∂X.prob) +
      4*(A*D*h)^3*(∫ z, P.trialY h z ∂X.prob.prod X.prob) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨D,hD,hd⟩ := P.averagesY
  refine ⟨D,hD,?_⟩
  intro h hh hh' A hA hr hs
  obtain ⟨hk,hp⟩ := hd h hh hh'
  have hv (z) : |variation X.prob (Repair.localAvg X.prob h) (P.trialY h) (fun _ => 0) z| ≤
      A*D*h := by
    exact (variation_small hk (P.trial_cont hh) (P.trial_pos h) hp (mul_nonneg hA hh.le) hr
      (B := 0) (J := fun _ => 0) (by simp) z).trans_eq (by ring)
  have hφ : Continuous P.φY := (P.target_cont.norm.pow 2).div_const _
  have ht := centered_bound (p := P.target) (t := P.target) (φ := P.φY) (j := fun _ => 0)
    (J := fun _ => 0) P.target_cont P.target_cont hφ P.self_support continuous_const
    P.log_gY P.log_gY ((P.profile_cont hh).log fun x => (P.profile_pos hh x).ne')
    P.weight_cont (fun x => P.Q_pos x) (pow_pos hh 2) hk hD hp continuous_const
    (by simp) (by simp) hv hs
  rw [valueY,← scale_log E hh,layerY]
  simp only [P.tilt_zero,quadraticValue,errorBudget,mismatch,expError,zero_div,
    zero_pow (by decide : 2 ≠ 0),abs_zero,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,
    integral_zero,sub_zero,add_zero] at ht
  exact ht

variable [Nontrivial E]

theorem trial_mass :
    Tendsto (fun h => ∫ z, P.trialY h z ∂X.prob.prod X.prob) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨A,_,ha⟩ := P.uniform_row
  have ht := small.const_mul A
  rw [mul_zero] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const hε] with h hh he
  rw [dist_comm,Real.dist_eq,← residual_integral (P.trial_cont hh),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (integrable_const (A*h))
    (ae_of_all _ fun x => ha h hh x)).trans_lt
  rwa [integral_const,probReal_univ,one_smul]

theorem valueY_interior :
    Tendsto (fun h => (P.valueY h-P.layerY h)/h^2) (𝓝[>] 0) (𝓝 P.bulkY) := by
  obtain ⟨D,_,hd⟩ := P.valueY_bound
  obtain ⟨A,hA,ha⟩ := P.uniform_row
  have ht := (P.row_energy.const_mul (3*D)).add
    ((small.const_mul (4*(A*D)^3)).mul P.trial_mass)
  rw [mul_zero,mul_zero,zero_mul,add_zero] at ht
  have hs := small.const_mul (A*D)
  rw [mul_zero] at hs
  have he : Tendsto (fun h => (P.valueY h -
      (P.layerY h + gradEnergy X.prob (P.trialY h) P.weightY))/h^2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin,small.eventually_le_const zero_lt_one,
      hs.eventually_le_const (half_pos zero_lt_one)] with h hh hh' hδ
    have hp : 0 < h := hh
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp 2)]
    apply (div_le_div_of_nonneg_right (hd _ hp hh' _ hA (ha h hp) hδ) (sq_nonneg h)).trans_eq
    field_simp
  have hl := he.add P.grad_limit
  rw [zero_add] at hl
  apply hl.congr
  intro h
  ring

end NonAffineSinkhorn.Body.Gradient
