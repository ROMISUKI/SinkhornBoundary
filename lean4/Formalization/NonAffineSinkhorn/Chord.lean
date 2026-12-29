module

public import Formalization.NonAffineSinkhorn.Jacobian
public import Formalization.NonAffineSinkhorn.Transport
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Directional limits of the skew cost and the even kernel. All gradients
in the last two statements are in a fixed affine frame at the base point. -/
@[expose] public noncomputable section
open Real Set Filter
open scoped RealInnerProductSpace Topology

namespace NonAffineSinkhorn.Chord
open Jacobian

theorem chain_quotient {α : Type*} {l : Filter α} {s v : α → ℝ} {a b c : ℝ}
    {f : ℝ → ℝ} (hf : HasDerivAt f b a) (hv : Tendsto v l (𝓝 a))
    (hd : Tendsto (fun t => (v t-a)/s t) l (𝓝 c)) :
    Tendsto (fun t => (f (v t)-f a)/s t) l (𝓝 (c*b)) := by
  have h := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hv
  rw [dslope_same, hf.deriv] at h
  refine (hd.mul h).congr fun t => ?_
  have e := sub_smul_dslope f a (v t)
  rw [smul_eq_mul] at e
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div, e]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem log_det {α : Type*} {l : Filter α} {s : α → ℝ} {L : α → Mat ι} {D : Mat ι}
    (hL : Tendsto L l (𝓝 1))
    (hd : Tendsto (fun t => (s t)⁻¹ • (L t - 1)) l (𝓝 D)) :
    Tendsto (fun t => log (L t).det / s t) l (𝓝 D.trace) := by
  have h := det_difference (s := s) hL (tendsto_const_nhds (x := 1)) hd
  rw [Matrix.det_one] at h
  simpa using chain_quotient (Real.hasDerivAt_log one_ne_zero) (det_limit hL) h

/-- Taylor remainders are combined *before* integration. Only three
derivatives of the potential occur. -/
theorem trapezoid {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Tendsto (fun h => (h*(deriv f h + deriv f 0) - 2*(f h - f 0))/h^3)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 3 f 0 / 6)) := by
  have hf' : ContDiff ℝ 2 (deriv f) := ContDiff.deriv' (n := 2) hf
  have a := (taylor_isLittleO_univ (x₀ := 0) (n := 3) hf).tendsto_div_nhds_zero
  have b := (taylor_isLittleO_univ (x₀ := 0) (n := 2) hf').tendsto_div_nhds_zero
  have d := ((b.sub (a.const_mul 2)).add_const (iteratedDeriv 3 f 0 / 6))
  rw [mul_zero, sub_zero, zero_add] at d
  apply (d.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := (show 0 < h from hh).ne'
  norm_num [taylor_within_apply, Finset.sum_range_succ, Nat.factorial,
    iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] [Fintype ι] in
theorem second_chord {T : ℝ → E} (hT : ContDiff ℝ 2 T) :
    Tendsto (fun h => (h^2)⁻¹ • ((1/2:ℝ) • (T h - T 0 - h • deriv T 0)))
      (𝓝[>] 0) (𝓝 ((1/4:ℝ) • iteratedDeriv 2 T 0)) := by
  have a := (taylor_isLittleO_univ (x₀ := 0) (n := 2) hT).tendsto_inv_smul_nhds_zero
  have d := (a.const_smul (1/2:ℝ)).add_const ((1/4:ℝ) • iteratedDeriv 2 T 0)
  rw [smul_zero, zero_add] at d
  apply (d.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have he : h ≠ 0 := (show 0 < h from hh).ne'
  norm_num [taylor_within_apply, Finset.sum_range_succ, Nat.factorial,
    iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero]
  match_scalars <;> field_simp
  ring

theorem even_product {α : Type*} {l : Filter α} {s : α → ℝ} {J k : α → ℝ}
    {A B : ℝ} (hj : Tendsto (fun t => (1-J t)/s t) l (𝓝 A))
    (hk : Tendsto k l (𝓝 0)) (hb : Tendsto (fun t => k t/s t) l (𝓝 B)) :
    Tendsto (fun t => (1-J t*exp (k t))/s t) l (𝓝 (A-B)) := by
  have h := chain_quotient (Real.hasDerivAt_exp 0) hk
    (show Tendsto (fun t => (k t - 0)/s t) l (𝓝 B) by simpa using hb)
  have d := (hj.mul hk.rexp).sub h
  rw [exp_zero, mul_one, mul_one] at d
  exact d.congr fun t => by ring

theorem midpoint_limit {L : ℝ → Mat ι} {D : Mat ι}
    (hL : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hd : Tendsto (fun h => h⁻¹ • (L h - 1)) (𝓝[>] 0) (𝓝 D))
    {T : ℝ → E} (hT : ContDiff ℝ 2 T) :
    let k := fun h : ℝ => (1/2:ℝ) • (T h - T 0 - h • deriv T 0)
    Tendsto (fun h => (1 - ratio (L h) * exp (‖k h‖^2/h^2))/h^2) (𝓝[>] 0)
      (𝓝 ((D*D).trace/8 - ‖iteratedDeriv 2 T 0‖^2/16)) := by
  intro k
  have hr : Tendsto (fun h => ‖k h‖^2/h^2/h^2) (𝓝[>] 0)
      (𝓝 (‖iteratedDeriv 2 T 0‖^2/16)) := by
    have h := (second_chord hT).norm.pow 2
    simp only [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs] at h
    convert! h using 2
    · unfold k
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · ring
  apply even_product (ratio_limit hL hd) _ hr
  have hz : Tendsto (fun h : ℝ => h^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))
      (a := 0))).pow 2
  have d := hr.mul hz
  rw [mul_zero] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < h from hh).ne')

variable [CompleteSpace E] {φ : E → ℝ} {T : E → E}

theorem ray_deriv (hg : ∀ y, HasGradientAt φ (T y) y) (x r : E) (h : ℝ) :
    deriv (fun t : ℝ => φ (x + t • r)) h = ⟪r,T (x+h • r)⟫ := by
  have d : HasDerivAt (fun t : ℝ => x + t • r) r h := by
    simpa using ((hasDerivAt_id' h).smul_const r).const_add x
  rw [real_inner_comm]
  exact ((hg _).hasFDerivAt.comp_hasDerivAt h d).deriv

theorem skew_limit (hφ : ContDiff ℝ 3 φ) (hg : ∀ y, HasGradientAt φ (T y) y) (x r : E) :
    Tendsto (fun h : ℝ =>
      (bregman id T φ (x,x+h • r) - symCost id T (x,x+h • r))/h^3) (𝓝[>] 0)
      (𝓝 (iteratedDeriv 3 (fun t : ℝ => φ (x+t • r)) 0 / 6)) := by
  have hc : ContDiff ℝ 3 (fun t : ℝ => φ (x+t • r)) := by fun_prop
  refine (trapezoid hc).congr fun h => ?_
  rw [ray_deriv hg, ray_deriv hg]
  simp only [bregman, symCost, id_eq, zero_smul, add_zero, sub_add_cancel_left,
    inner_neg_left, real_inner_smul_left, inner_sub_right]
  ring

theorem tilt_limit (hφ : ContDiff ℝ 3 φ) (hg : ∀ y, HasGradientAt φ (T y) y) (x r : E)
    {M : E → Mat ι} (hx : M x = 1) (hM : ContinuousAt M x) {D : Mat ι}
    (hd : Tendsto (fun h : ℝ => h⁻¹ • (M (x+h • r) - 1)) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun h : ℝ => tilt id T φ (fun y => log (M y).det) (h^2) (x,x+h • r)/h)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 3 (fun t : ℝ => φ (x+t • r)) 0 / 6 - D.trace/4)) := by
  have hc : Continuous (fun h : ℝ => x + h • r) := by fun_prop
  have hv : Tendsto (fun h : ℝ => x + h • r) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ha := hM.tendsto.comp hv
  rw [hx] at ha
  have hl := log_det (s := id) ha hd
  refine ((skew_limit hφ hg x r).sub (hl.div_const 4)).congr fun h => ?_
  simp only [tilt, hx, Matrix.det_one, log_one, sub_zero, id_eq, Function.comp_apply]
  ring

end NonAffineSinkhorn.Chord
