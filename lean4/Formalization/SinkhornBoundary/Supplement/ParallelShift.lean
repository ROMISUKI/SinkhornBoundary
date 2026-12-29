module
public import Formalization.SinkhornBoundary.Supplement.SignedDepth
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Translation along normals and its volume factor. On an overlap of
two collars the Jacobians compose exactly. This lets us disintegrate
Lebesgue measure by depth using ordinary full-dimensional changes of variables. -/
@[expose] public noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {x p : E} {k : ℕ} {r t s b : ℝ}

def shift (U : Set E) (t : ℝ) (x : E) := x - t • direction U x
def shape (U : Set E) := fderiv ℝ (direction U)
def stretch (U : Set E) (x : E) (t : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - t • shape U x
def jac (U : Set E) (x : E) (t : ℝ) := |(stretch U x t).det|
def weight (U : Set E) (x : E) := (jac U (foot U x) (depth U x))⁻¹

@[simp] theorem shift_zero (U : Set E) (x : E) : shift U 0 x = x := by simp [shift]

@[simp] theorem jac_zero (U : Set E) (x : E) : jac U x 0 = 1 := by
  rw [jac,stretch,zero_smul,sub_zero]
  change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| = 1
  rw [LinearMap.det_id,abs_one]

variable [FiniteDimensional ℝ E]

theorem shift_frontier (hp : p ∈ frontier U) (t : ℝ) : shift U t p = along U p t := by
  rw [shift,direction,Function.comp_apply,foot_eq hp,along]

namespace Tube

variable (u : Tube k U r)
include u

theorem shift_eq (x : E) (t : ℝ) :
    shift U t x = along U (foot U x) (depth U x+t) := by
  have he := recover u.opened u.regular u.ne x
  rw [shift,direction,Function.comp_apply,along,add_smul,← sub_sub,← along,he]

theorem shifted (h : |depth U x+t| < r) :
    foot U (shift U t x) = foot U x ∧ depth U (shift U t x) = depth U x+t := by
  rw [u.shift_eq]
  exact u.inverse _ (nearest u.ne x).1 _ h

theorem shift_comp (h : |depth U x+s| < r) (t : ℝ) :
    shift U t (shift U s x) = shift U (s+t) x := by
  rw [u.shift_eq,(u.shifted h).1,(u.shifted h).2,u.shift_eq,add_assoc]

theorem shift_inv (h : |depth U x+s| < r) : shift U (-s) (shift U s x) = x := by
  rw [u.shift_comp h,add_neg_cancel,shift_zero]

omit [FiniteDimensional ℝ E] in
theorem regular_shift (hx : |depth U x| < r) (t : ℝ) :
    HasFDerivAt (shift U t) (stretch U x t) x := by
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt u.order
  exact (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (((u.normal x hx).differentiableAt hk).hasFDerivAt.const_smul t)

theorem jac_comp (hx : |depth U x| < r) (h : |depth U x+s| < r) (t : ℝ) :
    jac U x (s+t) = jac U (shift U s x) t * jac U x s := by
  have hh : shift U t ∘ shift U s =ᶠ[𝓝 x] shift U (s+t) := by
    filter_upwards [(((depth_cont U).add continuous_const).abs.continuousAt
      (x := x)).eventually (gt_mem_nhds h)] with y hy
    exact u.shift_comp hy t
  have he : stretch U x (s+t) = (stretch U (shift U s x) t).comp (stretch U x s) := by
    have hg : |depth U (shift U s x)| < r := by rwa [(u.shifted h).2]
    exact (u.regular_shift hx _).fderiv.symm.trans
      ((hh.symm.fderiv_eq (𝕜 := ℝ)).trans
        ((u.regular_shift hg t).comp x (u.regular_shift hx s)).fderiv)
  rw [jac,he]
  change |LinearMap.det ((stretch U (shift U s x) t).toLinearMap.comp
    (stretch U x s).toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]
  rfl

theorem jac_pos (hx : |depth U x| < r) (ht : |depth U x+t| < r) :
    0 < jac U x t := by
  have he := u.jac_comp hx ht (-t)
  rw [add_neg_cancel,jac_zero] at he
  exact lt_of_le_of_ne (abs_nonneg _) (fun he' ↦ one_ne_zero (by rw [he,← he',mul_zero]))

theorem front_jac_pos (hp : p ∈ frontier U) (ht : |t| < r) :
    0 < jac U p t := by
  apply u.jac_pos
  · rw [depth_zero hp,abs_zero]; exact u.pos
  rwa [depth_zero hp,zero_add]

theorem weight_pos (hx : |depth U x| < r) : 0 < weight U x :=
  inv_pos.mpr (u.front_jac_pos (nearest u.ne x).1 hx)

theorem jac_ratio (hx : |depth U x| < r) (t : ℝ) :
    jac U x t = jac U (foot U x) (depth U x+t) * weight U x := by
  have hp := (nearest u.ne x).1
  have hz : |depth U (foot U x)| < r := by rw [depth_zero hp,abs_zero]; exact u.pos
  have hh : |depth U (foot U x)+depth U x| < r := by rwa [depth_zero hp,zero_add]
  have he := u.jac_comp hz hh t
  rw [shift_frontier hp,recover u.opened u.regular u.ne] at he
  rw [weight,he,mul_inv_cancel_right₀ (u.front_jac_pos hp hx).ne']

theorem weight_shift (hx : |depth U x| < r) (ht : |depth U x+t| < r) :
    jac U x t * weight U (shift U t x) = weight U x := by
  have he : weight U (shift U t x) = (jac U (foot U x) (depth U x+t))⁻¹ := by
    rw [weight,(u.shifted ht).1,(u.shifted ht).2]
  rw [u.jac_ratio hx t,he,mul_comm _ (weight U x),
    mul_inv_cancel_right₀ (u.front_jac_pos (nearest u.ne x).1 ht).ne']

omit [FiniteDimensional ℝ E] in
theorem shape_cont (hx : |depth U x| < r) : ContinuousAt (shape U) x :=
  (u.normal x hx).continuousAt_fderiv (by exact_mod_cast Nat.ne_of_gt u.order)

omit [FiniteDimensional ℝ E] in
theorem jac_cont (hx : |depth U x| < r) (t : ℝ) :
    ContinuousAt (fun z : E × ℝ ↦ jac U z.1 z.2) (x,t) := by
  have hc : ContinuousAt (fun z : E × ℝ ↦ stretch U z.1 z.2) (x,t) :=
    continuousAt_const.sub (continuousAt_snd.smul
      ((u.shape_cont hx).comp (f := Prod.fst) (g := shape U) continuousAt_fst))
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp hc).abs

theorem weight_cont (hx : |depth U x| < r) : ContinuousAt (weight U) x := by
  have hp := (nearest u.ne x).1
  have hz : |depth U (foot U x)| < r := by rw [depth_zero hp,abs_zero]; exact u.pos
  have hc := (u.proj x hx).continuousAt.prodMk_nhds ((depth_cont U).continuousAt (x := x))
  exact ((u.jac_cont hz (depth U x)).tendsto.comp hc).inv₀ (u.front_jac_pos hp hx).ne'

end Tube
end SinkhornBoundary.Collar
