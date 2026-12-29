module

public import Formalization.NonAffineSinkhorn.Divergence
public import Formalization.NonAffineSinkhorn.BallLog

/-! Exact formulas for the three boundary terms after transport to the
source, and cancellation of their common geometric contributions. -/
@[expose] public noncomputable section
open MeasureTheory Real Function Set Filter SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Radial
open Trace
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
attribute [local instance] Measure.Subtype.measureSpace

theorem scaled_integral (a : Param) (h : ℝ) (u : ℝ → body E → ℝ) :
    Z E a * (∫ x, u h x ∂(data E a).μ) = average E a u h := by
  let s := data E a
  erw [Model.μ,weighted_integral s.cf.measurable (fun x => (s.fp x).le) (u h),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  erw [f_eq E a x,← mul_assoc,mul_div_cancel₀ _ (Z_pos E a).ne']

theorem scaled_target (a : Param) (h : ℝ) (u : ℝ → body E → ℝ) :
    Z E a * (∫ x, u h x ∂(target E a).μ) =
      average E a (fun t x => u t (onBody E x)) h := by
  rw [← pushforward E a]
  erw [integral_map_equiv]
  exact scaled_integral E a h (fun t x => u t (onBody E x))

theorem scaled_cross (a : Param) {h : ℝ} (hh : 0 < h) :
    Z E a * (crossFrame E a).layer h =
      2 * ballLog E profile (shape a) (2/3) h + average E a (crossErr E) h := by
  have := cross_prob E a
  have hr : residual (cross E a).μ ((crossFrame E a).chartP h) = crossErr E h :=
    funext (cross_same E a hh)
  have he : (fun x => log ((cross E a).v h x)) = ideal (2/3) h := by
    funext x
    change log (profile (3/2*depth x.val/h)) = log (profile (depth x.val/(2/3)/h))
    rw [show depth x.val/(2/3) = 3/2*depth x.val by ring]
  rw [Frame.layer,(crossFrame E a).boundary_row hh,ent,hr,he,cross_measure E a,
    mul_add,mul_left_comm]
  erw [scaled_integral E a h (ideal (2/3)),avg_ideal,
    scaled_integral E a h (crossErr E)]

theorem scaled_source (a : Param) (h : ℝ) :
    Z E a * (euclidean E a).layer h =
      2 * ballLog E profile (shape a) 1 h + Z E a * (euclidean E a).boundary h := by
  have he : (fun x => log ((data E a).v h x)) = ideal 1 h := by
    funext x
    simp only [ideal,div_one]
    rfl
  rw [Frame.layer,ent,he,mul_add,mul_left_comm,scaled_integral E a h (ideal 1),avg_ideal]

theorem scaled_dest (a : Param) {h : ℝ} (hh : 0 < h) :
    Z E a * (targetFrame E a).layer h =
      2 * (ballLog E profile (shape a) ((2/3)^2) h + average E a shift h) +
        average E a (targetErr E) h := by
  have := target_prob E a
  have h₁ : Z E a * ent (target E a).μ ((target E a).v h) = average E a actual h :=
    scaled_target E a h (fun t x => log (profile (depth x.val/t)))
  have h₂ : Z E a * (targetFrame E a).boundary h = average E a (targetErr E) h := by
    rw [(targetFrame E a).boundary_row hh]
    refine (scaled_target E a h (fun t => residual (target E a).μ
      ((targetFrame E a).chartP t))).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg _ (target_same E a hh x)
  rw [Frame.layer,mul_add,mul_left_comm,h₁,h₂,avg_actual E a hh]

def nuisance (a : Param) (h : ℝ) :=
  average E a (crossErr E) h - Z E a * (euclidean E a).boundary h / 2 -
    average E a (targetErr E) h / 2 - average E a shift h

theorem layer_formula (a : Param) {h : ℝ} (hh : 0 < h) :
    Z E a * layers E a h = nuisance E a h +
      2*ballLog E profile (shape a) (2/3) h - ballLog E profile (shape a) 1 h -
        ballLog E profile (shape a) ((2/3)^2) h := by
  rw [layers,mul_sub,mul_sub,← mul_div_assoc,← mul_div_assoc,scaled_cross E a hh,
    scaled_source E a h,scaled_dest E a hh,nuisance]
  ring

theorem nuisance_limit [Nontrivial E] :
    Tendsto (fun h : ℝ => (nuisance E wave h-nuisance E flat h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  have he := (((cross_compare E).sub ((boundary_diff_limit E).div_const 2)).sub
    ((target_compare E).div_const 2)).sub (shift_limit E)
  simp only [zero_div,sub_zero] at he
  apply he.congr
  intro h
  unfold nuisance boundaryDiff
  ring

def contrast (h : ℝ) :=
  (Z E wave * bias E wave (h^2) - Z E flat * bias E flat (h^2))/h^4

def fixedPart := Z E wave * bulk E wave - Z E flat * bulk E flat

theorem contrast_limit [Nontrivial E] :
    Tendsto (fun h : ℝ => contrast E h -
      2*(ballDifference E profile (shape wave) (2/3) h -
         ballDifference E profile (shape flat) (2/3) h))
      (𝓝[>] 0) (𝓝 (fixedPart E)) := by
  have he := (((bias_limit E wave).const_mul (Z E wave)).sub
    ((bias_limit E flat).const_mul (Z E flat))).add (nuisance_limit E)
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hl (a : Param) := layer_formula E a (h := h) hh
  unfold contrast ballDifference ballSecond
  linear_combination -(1/h^2) * hl wave + (1/h^2) * hl flat

end NonAffineSinkhorn.Radial
