module

public import Formalization.SinkhornBoundary.Moments
public import Formalization.SinkhornBoundary.LayerMoments

/-! ## The half-line second moment defect is minus the logarithmic mass

The first-coordinate weighted flux is absolutely integrable after
subtraction of the free kernel. Its symmetrization gives the second
moment correction. The remaining free half-line term is computed by
integration by parts in the second coordinate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace SinkhornBoundary

def momentDefect (m U : ℝ → ℝ) (x : ℝ) :=
  (∫ y, U (x-y)*planRay m x y ∂ν) - ∫ r, U r*G r

def J₂ := ∫ x, momentDefect profile (fun r => r^2) x ∂ν

def secondKernel (x y : ℝ) := (x-y)^2 * G (x-y)

theorem secondKernel_int (x : ℝ) : Integrable (secondKernel x) :=
  (integrable_comp_sub_left (fun t => t^2 * G t) x (μ := volume)).mpr (G_pow_int 2)

theorem secondKernel_row (x : ℝ) :
    (∫ y, secondKernel x y ∂ν) = (1 - missing x - x * G x) / 2 := by
  let F := fun y => (y-x) * G (y-x)
  have hd (y : ℝ) (_ : 0 < y) :
      HasDerivAt F (G (x-y) - 2 * secondKernel x y) y := by
    convert! ((hasDerivAt_id' y).sub_const x).mul (G_deriv y x) using 1
    rw [secondKernel,Gd,G_swap x y]
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => y-x) atTop atTop :=
      tendsto_atTop.2 fun a => (eventually_ge_atTop (a+x)).mono fun _ hy => by linarith
    simpa only [F,Function.comp_def,pow_one] using (G_moment 1).2.comp h
  have hi : Integrable (fun y => G (x-y)) ν := (G_shift_int x).integrableOn
  have hj : Integrable (secondKernel x) ν := (secondKernel_int x).integrableOn
  have hc : Continuous F := (continuous_id.sub continuous_const).mul
    (G_cont.comp (continuous_id.sub continuous_const))
  have he := integral_ray_deriv hc.continuousOn hd (hi.sub (hj.const_mul 2)) ht
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,show F 0 = -x * G x by simp [F,G_even]] at he
  unfold missing
  linarith only [he]

theorem secondKernel_product {f : ℝ → ℝ} (hf : Integrable f ν) :
    Integrable (fun z : ℝ × ℝ => f z.1 * secondKernel z.1 z.2) quadrant := by
  refine kernel_integrable (K := secondKernel) (by unfold secondKernel G; fun_prop)
    (fun x => (secondKernel_int x).integrableOn) (M := 1/2) (fun x => ?_) hf
  have h (y) : 0 ≤ secondKernel x y := mul_nonneg (sq_nonneg _) (G_pos _).le
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (h _)]
  exact (setIntegral_le_integral (secondKernel_int x) (.of_forall h)).trans_eq
    ((integral_sub_left_eq_self (fun t => t^2*G t) volume x).trans full_second)

def firstFlux (m : ℝ → ℝ) (z : ℝ × ℝ) := z.1 * fluxDefect m z

def secondCorrection (m : ℝ → ℝ) (z : ℝ × ℝ) :=
  (m z.1*m z.2 - 1) * secondKernel z.1 z.2

namespace IsProfile

variable {m : ℝ → ℝ} (hm : IsProfile m)
include hm

theorem firstFlux_int : Integrable (firstFlux m) quadrant := by
  obtain ⟨c,hc,A,_,h⟩ := hm.decay
  have hi : Integrable (fun x => x*(m x-1)) ν := by
    simpa only [pow_one,Pi.sub_apply] using (moment_of_decay hc (hm.cont.sub continuousOn_const) h 1).1
  have h₁ := Gd_kernel_integrable hi
  have h₂ := (secondKernel_product hm.diff_int).swap.const_mul 2
  apply (((hm.mul_second h₁).sub h₁.swap).sub h₂).congr
  filter_upwards with z
  simp only [Pi.sub_apply,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,firstFlux,fluxDefect,
    secondKernel,Gd,G_swap z.1 z.2]
  ring

theorem firstFlux_value : ∫ z, firstFlux m z ∂quadrant =
    (∫ x, log (m x) ∂ν) - 1/(2*√π) := by
  have he (x) : ∫ y, firstFlux m (x,y) ∂ν = x * (flux m x - G x) := by
    unfold firstFlux
    rw [integral_const_mul,hm.fluxDefect_row]
  have hi := hm.firstFlux_int.integral_prod_left
  simp_rw [he,mul_sub] at hi
  have hg : Integrable (fun x => x*G x) ν := by simpa using (G_moment 1).1
  have hf : Integrable (fun x => x*flux m x) ν := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add hg
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => t * log (m t))
      (log (m x) - x*flux m x) x := by
    simpa only [Pi.mul_def,one_mul,mul_neg,sub_eq_add_neg] using (hasDerivAt_id' x).mul (hm.log_deriv x hx)
  obtain ⟨c,hc,A,_,h⟩ := hm.log_decay
  have ht : Tendsto (fun x => x*log (m x)) atTop (𝓝 0) := by
    simpa using (moment_of_decay hc hm.log_cont h 1).2
  have hv := integral_ray_deriv (continuousOn_id.mul hm.log_cont) hd (hm.log_int.sub hf) ht
  rw [integral_sub hm.log_int hf] at hv
  simp only [Pi.mul_apply,id,zero_mul,neg_zero] at hv
  rw [integral_prod _ hm.firstFlux_int]
  simp_rw [he,mul_sub]
  rw [integral_sub hf hg,G_first,sub_eq_zero.mp hv]

theorem secondCorrection_integral :
    Integrable (secondCorrection m) quadrant ∧
    (∫ z, secondCorrection m z ∂quadrant) = -(∫ x, log (m x) ∂ν) + 1/(2*√π) := by
  have he : secondCorrection m = fun z => (-1/2) * (firstFlux m z + firstFlux m z.swap) := by
    funext z
    simp only [secondCorrection,secondKernel,firstFlux,fluxDefect,Prod.fst_swap,Prod.snd_swap,
      Gd,G_swap z.1 z.2]
    ring
  rw [he]
  refine ⟨(hm.firstFlux_int.add hm.firstFlux_int.swap).const_mul _,?_⟩
  have hswap : Integrable (fun z : ℝ × ℝ => firstFlux m z.swap) quadrant := hm.firstFlux_int.swap
  rw [integral_const_mul,integral_add hm.firstFlux_int hswap,
    integral_prod_swap,hm.firstFlux_value]
  ring

theorem second_defect :
    Integrable (momentDefect m (fun r => r^2)) ν ∧
      (∫ x, momentDefect m (fun r => r^2) x ∂ν) = -(∫ x, log (m x) ∂ν) := by
  obtain ⟨hi,hv⟩ := hm.secondCorrection_integral
  have he : momentDefect m (fun r => r^2) = fun x =>
      (∫ y, secondCorrection m (x,y) ∂ν) - (missing x + x*G x)/2 := by
    funext x
    have hj : Integrable (secondKernel x) ν := (secondKernel_int x).integrableOn
    have hk := (hm.mul_m hj).const_mul (m x)
    have h₁ (y) : secondCorrection m (x,y) = m x * (secondKernel x y*m y) - secondKernel x y := by
      unfold secondCorrection; dsimp; ring
    have h₂ (y) : (x-y)^2 * planRay m x y = m x * (secondKernel x y*m y) := by
      unfold planRay secondKernel; ring
    unfold momentDefect
    simp_rw [h₁,h₂]
    rw [integral_sub hk hj,secondKernel_row,full_second]
    ring
  have h₁ : Integrable missing ν := by simpa using (missing_moment 0).1
  have h₂ : Integrable (fun x => x*G x) ν := by simpa using (G_moment 1).1
  rw [he]
  refine ⟨hi.integral_prod_left.sub ((h₁.add h₂).div_const _),?_⟩
  rw [integral_sub hi.integral_prod_left ((h₁.fun_add h₂).div_const _),
    ← integral_prod _ hi,hv,integral_div,integral_add h₁ h₂,missing_mass,G_first]
  ring

end IsProfile

theorem second_defect_value : J₂ = -C := by
  simpa only [J₂,C,logMoment,pow_zero,one_mul,ν,ray] using isProfile_profile.second_defect.2

end SinkhornBoundary
