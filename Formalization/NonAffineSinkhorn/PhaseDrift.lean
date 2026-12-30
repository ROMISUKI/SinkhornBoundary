module

public import Formalization.NonAffineSinkhorn.Obstruction

/-! The oscillation in the example is controlled at every scale. Compactness
of the phases allows a single limit after removing the oscillating term. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn
namespace Trace

theorem slow_phase {b : ℝ} (hb : 0 < b) :
    Tendsto (fun h => phase (h*b) - phase h) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h => 1 - log h) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1-a))] with h hh
    linarith
  have hr := (tendsto_log_comp_add_sub_log (-log b)).comp ht
  apply squeeze_zero_norm' _ (by simpa using hr.abs)
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0),
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-log b))] with h hh h₁ h₂
  rw [norm_eq_abs,phase,phase,log_mul (show 0 < h from hh).ne' hb.ne',abs_of_neg h₁,
    abs_of_neg (by linarith : log h + log b < 0),neg_add,← add_assoc,← sub_eq_add_neg]
  exact abs_sin_sub_sin_le _ _

theorem phase_shell {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    {z : ℝ} (hz : Tendsto (fun k => phase (u k)) atTop (𝓝 z))
    (n : ℕ) (a : ℝ) {b : ℝ} (hb : 0 < b) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => (shell n (fun _ => 1) a b (u k*s) -
      shell n (fun _ => 1) a b 0)/(u k*s)) atTop (𝓝 (b^2 * (a*z - n))) := by
  let t := fun k => u k * (b*s)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(hu.eventually self_mem_nhdsWithin).mono fun _ h => mul_pos h (mul_pos hb hs)⟩
    simpa using (hu.mono_right nhdsWithin_le_nhds).mul_const (b*s)
  have hv : Tendsto (fun k => phase (t k)) atTop (𝓝 z) := by
    simpa only [comp_apply,sub_add_cancel,zero_add] using
      (((slow_phase (mul_pos hb hs)).comp hu).add hz)
  have hd : HasDerivAt (fun y : ℝ => (1-y)^n) (-(n:ℝ)) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow n
  have hl : Tendsto (fun k => ((1-t k)^n-1)/t k) atTop (𝓝 (-(n:ℝ))) := by
    simpa [comp_def,div_eq_inv_mul] using hd.tendsto_slope_zero_right.comp ht
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hm := (((ht'.const_sub 1).pow n).mul (hv.const_mul a))
  simp only [sub_zero,one_pow,one_mul] at hm
  rw [sub_eq_neg_add]
  apply ((hl.add hm).const_mul (b^2)).congr'
  filter_upwards [ht'.eventually_lt_const zero_lt_one,hu.eventually self_mem_nhdsWithin]
    with k hk hu'
  have he : b * (u k*s) = t k := by unfold t; ring
  have hp : 0 < u k := hu'
  rw [shell_zero]
  simp only [shell,radial,he,ite_eq_left hk,perturb,osc,mul_one]
  rw [← he]
  field_simp
  ring

end Trace

namespace Radial
open Trace
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem along_phase {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    {z : ℝ} (hz : Tendsto (fun k => phase (u k)) atTop (𝓝 z)) :
    Tendsto (fun k => contrast E (u k)) atTop (𝓝 (fixedPart E - oscillation E * z)) := by
  let n := finrank ℝ E - 1
  have hl (a : Param) {b : ℝ} (hb : 0 < b) :
      Tendsto (fun k => ballSecond E profile (shape a) b (u k)) atTop
        (𝓝 (area E * (b^2 * (a.val*z - n) * moment profile))) := by
    have h := quotient_limit isProfile_profile
      (shell_measurable (χ := fun _ => 1) continuous_const n a.val b)
      (shell_bound n (by simp) hb) (hu.eventually self_mem_nhdsWithin)
      (fun _ hs => phase_shell hu hz n a.val hb hs)
    apply (h.const_mul (area E)).congr
    intro k
    rw [quotient,ballSecond,shape,ballLog_eq E _ _ _ _ hb,shell_zero]
    unfold n
    ring
  have hb : (0:ℝ) < 2/3 := by norm_num
  have h (a : Param) :=
    ((hl a hb).sub ((hl a one_pos).div_const 2)).sub ((hl a (pow_pos hb 2)).div_const 2)
  have he := ((contrast_limit E).comp hu).add (((h wave).sub (h flat)).const_mul 2)
  simp only [comp_apply,ballDifference,sub_add_cancel] at he
  convert! he using 2
  unfold oscillation wave flat
  ring

theorem contrast_drift :
    Tendsto (fun h => contrast E h + oscillation E * phase h)
      (𝓝[>] 0) (𝓝 (fixedPart E)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨z,_,v,hv,hz⟩ := isCompact_Icc.tendsto_subseq (x := fun k => phase (u k))
    (fun k => abs_le.mp (phase_bound _))
  have he := (along_phase E (hu.comp hv.tendsto_atTop) hz).add (hz.const_mul (oscillation E))
  rw [sub_add_cancel] at he
  exact ⟨v,he⟩

end Radial
end NonAffineSinkhorn
