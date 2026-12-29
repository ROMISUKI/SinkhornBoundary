module

public import Formalization.NonAffineSinkhorn.ConeLayer

/-! Two normal moments in the actual variation of a truncated row.
The atom at zero is accounted for by integration by parts on the ray. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Slice

variable {m : ℝ → ℝ}

theorem flux_moment (hm : IsProfile m) (k : ℕ) :
    Integrable (fun t => t^k * flux m t) ν := by
  obtain ⟨c,hc,D,_,hd⟩ := hm.derivative_decay
  have hb (t : ℝ) (h : 0 ≤ t) : |flux m t| ≤ D * exp (-c*t) :=
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hd t h)
  exact (moment_of_decay hc (hm.cont.mul (row_deriv_cont hm).continuousOn) hb k).1

theorem slope_moment (hm : IsProfile m) (k : ℕ) :
    Integrable (fun t => t^k * slopeAt m t) ν := by
  apply (hm.mul_m (flux_moment hm k)).neg.congr
  filter_upwards with t
  simp [slopeAt,mul_assoc]

theorem slope_cont (hm : IsProfile m) : ContinuousOn (slopeAt m) ray :=
  (hm.cont.mul (row_deriv_cont hm).continuousOn).neg.mul hm.cont

theorem slope_bound (hm : IsProfile m) : ∃ D > 0, ∀ t, 0 ≤ t → |slopeAt m t| ≤ D := by
  obtain ⟨c,hc,D,hD,hd⟩ := hm.derivative_decay
  refine ⟨D,hD,fun t ht => ?_⟩
  have h := hd t ht
  rw [(hm.hasDeriv t ht).derivWithin (uniqueDiffOn_Ici _ t ht)] at h
  exact le_trans (le_trans (le_add_of_nonneg_left (abs_nonneg _))
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h))
      (mul_le_of_le_one_right hD.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)))

theorem flux_second :
    (∫ t, t^2 * flux profile t ∂ν) = 2*C₁ := by
  have hm := isProfile_profile
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun t => t^2 * log (profile t))
      (2*(s*log (profile s))-s^2 * flux profile s) s := by
    convert! ((hasDerivAt_id' s).pow 2).mul (hm.log_deriv s hs) using 1
    norm_num
    ring
  obtain ⟨c,hc,A,_,h⟩ := hm.log_decay
  have hi : Integrable (fun s => s*log (profile s)) ν := by
    simpa using (moment_of_decay hc hm.log_cont h 1).1
  have hj := flux_moment hm 2
  have he := integral_ray_deriv ((continuousOn_id.pow 2).mul hm.log_cont) hd
    ((hi.const_mul 2).sub hj) (moment_of_decay hc hm.log_cont h 2).2
  rw [integral_sub (hi.const_mul 2) hj,integral_const_mul] at he
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,neg_zero,sub_eq_zero] at he
  simpa [C₁,logMoment,ν,ray] using he.symm

theorem slope_kernel (hm : IsProfile m) (s : ℝ) (k : ℕ) :
    Integrable (fun u => (u^k * slopeAt m u)*G (s-u)) ν := by
  apply (slope_moment hm k).mul_bdd (c := 1/√π)
    (G_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  filter_upwards with u
  change ‖G (s-u)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_pos (G_pos _),G]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (sqrt_nonneg _)

theorem jump_identity (hm : IsProfile m) (s : ℝ) :
    (∫ u, slopeAt m u * G (s-u) ∂ν) + m 0 * G s = row ν Gd m s := by
  obtain ⟨B,hB⟩ := hm.abs_bound
  have hi : Integrable (fun u => slopeAt m u * G (s-u)) ν := by
    simpa using slope_kernel hm s 0
  have hj := Gd_int_mul hm.cont hB s
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (fun t => m t * G (t-s))
      (slopeAt m u * G (s-u) - Gd s u * m u) u := by
    convert! (profile_strict hm hu).hasDerivAt.mul (G_deriv u s) using 1
    rw [G_swap s u,Gd_swap u s]
    ring
  have ht : Tendsto (fun t => m t * G (t-s)) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => t-s) atTop atTop :=
      tendsto_atTop.2 fun a => (eventually_ge_atTop (a+s)).mono fun t ht => by linarith
    have hb : Tendsto m atTop (𝓝 1) := by
      have he := hm.log_tendsto.rexp
      rw [exp_zero] at he
      exact he.congr' ((eventually_ge_atTop 0).mono fun t h => exp_log (hm.pos t h))
    simpa only [comp_def,mul_zero] using hb.mul (G_tendsto.comp ha)
  have he := integral_ray_deriv (hm.cont.mul
    (G_cont.comp (continuous_id.sub continuous_const)).continuousOn) hd (hi.sub hj) ht
  rw [integral_sub hi hj,Pi.mul_apply,comp_apply,Pi.sub_apply,id_eq,G_swap s 0,sub_zero] at he
  unfold row
  linarith

def folded (m : ℝ → ℝ) (s : ℝ) := ∫ u, (u^2*slopeAt m u)*G (s-u) ∂ν

theorem folded_moment (hm : IsProfile m) :
    Integrable (fun s => m s * folded m s) ν ∧
    (∫ s, m s * folded m s ∂ν) = -(∫ t, t^2 * flux m t ∂ν) := by
  let K := fun z : ℝ × ℝ => (z.1^2 * slopeAt m z.1) * G (z.1-z.2) * m z.2
  have hi : Integrable K quadrant := hm.mul_second (G_kernel_integrable (slope_moment hm 2))
  have he (s : ℝ) : (∫ u, K (u,s) ∂ν) = m s * folded m s := by
    unfold K folded
    simp only [G_swap s _,integral_mul_const]
    ring
  have hj := hi.integral_prod_right
  simp_rw [he] at hj
  refine ⟨hj,?_⟩
  simp_rw [← he]
  rw [← integral_prod_symm _ hi,integral_prod _ hi,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_ray] with u hu
  simp only [K,mul_assoc,integral_const_mul,slopeAt]
  have h : m u * (∫ s, G (u-s)*m s ∂ν) = 1 := hm.eq u hu
  rw [h]
  ring

/-- The scalar multiplier of the normal component of the Hessian. -/
def normalRow (m : ℝ → ℝ) (s : ℝ) := s^2 * flux m s - m s * folded m s

theorem normal_moment :
    Integrable (normalRow profile) ν ∧ (∫ s, normalRow profile s ∂ν) = 4*C₁ := by
  have hi := flux_moment isProfile_profile 2
  obtain ⟨hj,he⟩ := folded_moment isProfile_profile
  refine ⟨hi.sub hj,?_⟩
  unfold normalRow
  rw [integral_sub hi hj,he,flux_second]
  ring

end NonAffineSinkhorn.Slice
