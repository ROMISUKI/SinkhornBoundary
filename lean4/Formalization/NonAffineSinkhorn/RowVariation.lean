module

public import Formalization.NonAffineSinkhorn.ProfileSlope
public import Formalization.NonAffineSinkhorn.Stop

/-! First variation of a half-space row, including the moving jump of
the truncated profile. The signed strip has width `B` in scaled units. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Slice

def stepDiff (b q : ℝ) : ℝ := (if q ≤ 0 then 1 else 0) - (if q ≤ -b then 1 else 0)

theorem step_mass (b : ℝ) : (∫ q : ℝ, stepDiff b q) = b := by
  rcases le_total 0 b with hb|hb
  · have he : stepDiff b = (Ioc (-b) 0).indicator (fun _ => (1:ℝ)) := by
      funext q
      simp only [stepDiff,indicator,mem_Ioc]
      split_ifs <;> norm_num <;> grind
    rw [he,integral_indicator_const _ measurableSet_Ioc,volume_real_Ioc_of_le (neg_nonpos.mpr hb),
      smul_eq_mul]
    ring
  have he : stepDiff b = fun q => -((Ioc 0 (-b)).indicator (fun _ => (1:ℝ)) q) := by
    funext q
    simp only [stepDiff,indicator,mem_Ioc]
    split_ifs <;> norm_num <;> grind
  rw [he,integral_neg,integral_indicator_const _ measurableSet_Ioc,
    volume_real_Ioc_of_le (neg_nonneg.mpr hb),smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : ℝ → ℝ} {n : ℝ → E} {U : ℝ → Set E} {t : ℝ → E → ℝ}
  {a K L : ℝ} {N : E} {B : E → ℝ} {m : ℝ → ℝ}

def regularPart (m : ℝ → ℝ) (N : E) (a : ℝ) (B : E → ℝ) (r : E) :=
  if ⟪N,r⟫ < a then B r * slopeAt m (a-⟪N,r⟫) * weight r else 0

namespace Approach
variable (H : Approach n U t s K L N a B)
include H

theorem strip_point (x : E) (q : ℝ) (hq : q ≠ -B (point N x a)) :
    Tendsto (fun h => stripKernel (n h) (U h) (s h) h x q) (𝓝[>] 0)
      (𝓝 (stepDiff (B (point N x a)) q * weight x * exp (-a^2))) := by
  let r := fun h => point (n h) x (s h+h*q)
  have hz : Tendsto (fun h => s h+h*q) (𝓝[>] 0) (𝓝 a) := by
    simpa using H.base.add (small.mul_const q)
  have hr : Tendsto r (𝓝[>] 0) (𝓝 (point N x a)) :=
    tendsto_const_nhds.add ((hz.sub (H.normal.inner tendsto_const_nhds)).smul H.normal)
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), ⟪n h,r h⟫ = s h+h*q :=
    H.control.mono fun _ hc => projection hc.unit _ _
  apply ((hz.pow 2).neg.rexp.const_mul _).congr'
  filter_upwards [H.side hr hp hq,hp,self_mem_nhdsWithin] with h hu he hh
  have hd : r h ∈ face (n h) (s h) ↔ q ≤ 0 := by
    change ⟪n h,r h⟫ ≤ s h ↔ _
    rw [he,add_le_iff_nonpos_right]
    exact ⟨fun he => le_of_not_gt (fun hq => (mul_pos hh hq).not_ge he),
      fun hq => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh) hq⟩
  unfold stripKernel
  change _ = jump (n h) (s h) (U h) (r h) * _ * _
  simp only [stepDiff,jump,flag,indicator,hd,hu]

theorem regular_point (hm : IsProfile m) (r : E) (hr : ⟪N,r⟫ ≠ a) :
    Tendsto (fun h => regular m (n h) (s h) (t h) r / h * weight r)
      (𝓝[>] 0) (𝓝 (regularPart m N a B r)) := by
  have hz := H.base.sub (H.normal.inner (tendsto_const_nhds (x := r)))
  have hb := (small.const_mul K).mul ((H.base.add_const ‖r‖).pow 2)
  rw [mul_zero,zero_mul] at hb
  rcases lt_or_gt_of_ne hr with hl|hl
  · have hv := sub_pos.mpr hl
    have ht : Tendsto (fun h => t h r) (𝓝[>] 0) (𝓝 (a-⟪N,r⟫)) := by
      have hu := hz.sub hb
      have hw := hz.add hb
      rw [sub_zero] at hu
      rw [add_zero] at hw
      apply hu.squeeze' hw
      · filter_upwards [H.control] with h hc
        linarith only [(abs_le.mp (hc.near r)).2,le_max_right 0 (s h-⟪n h,r⟫)]
      filter_upwards [H.control,hz.eventually_const_lt hv] with h hc hp
      have he := (abs_le.mp (hc.near r)).1
      rw [max_eq_right hp.le] at he
      linarith
    have hi := H.inside (fun _ => r) r tendsto_const_nhds (by
      filter_upwards [H.control,ht.eventually_const_lt hv] with h hc hp
      exact by_contra fun hn => hp.ne' (hc.off _ hn))
    rw [regularPart,ite_eq_left hl]
    apply ((profile_difference hm hv hz ht hi).mul_const _).congr'
    filter_upwards [hz.eventually_const_lt hv] with h hp
    rw [regular,max_eq_right hp.le]
  rw [regularPart,ite_eq_right (not_lt.mpr hl.le)]
  have hn := sub_neg.mpr hl
  have hp := hz.add hb
  rw [add_zero] at hp
  apply tendsto_const_nhds.congr'
  filter_upwards [H.control,hz.eventually_lt_const hn,hp.eventually_lt_const hn] with h hc h₁ h₂
  have ho : r ∉ U h := by
    intro hi
    have hj : jump (n h) (s h) (U h) r ≠ 0 := by
      rw [jump,flag,flag,indicator_of_mem hi,indicator_of_notMem (show r ∉ face (n h) (s h)
        from not_le.mpr (sub_neg.mp h₁))]
      norm_num
    linarith only [h₂,(abs_le.mp (hc.strip _ hj).2).1]
  rw [regular,hc.off _ ho,max_eq_left h₁.le,sub_self,zero_div,zero_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strip_limit (hU : ∀ᶠ h in 𝓝[>] (0:ℝ), MeasurableSet (U h)) :
    Tendsto (fun h => ∫ x, ∫ q, stripKernel (n h) (U h) (s h) h x q) (𝓝[>] 0)
      (𝓝 (∫ x, B (point N x a) * weight x * exp (-a^2))) := by
  obtain ⟨C,hC,hb⟩ := strip_dom (E := E) H.hK L
  let g (x : E) := C * exp (-(1/2)*‖x‖^2)
  have hi : Integrable g := (Gaussian.gauss_int (half_pos zero_lt_one)).const_mul _
  have hd : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x q, ‖stripKernel (n h) (U h) (s h) h x q‖ ≤
      g x * (1+q^2)⁻¹ := by
    filter_upwards [H.base.eventually_const_lt H.pos,H.control,self_mem_nhdsWithin] with h hs hc hh
    intro x q
    apply (hb hs.le hh hc x q).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      hC.le (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))) (exp_pos _).le) (by positivity)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => g x * π)
  · exact hU.mono fun _ hu => (strip_meas hu _ _ _).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  · filter_upwards [hd] with h he
    filter_upwards with x
    rw [← integral_univ_inv_one_add_sq,← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ (he x))
  · exact hi.mul_const _
  filter_upwards with x
  let b := B (point N x a)
  have he : B (point N x a) * weight x * exp (-a^2) =
      ∫ q, stepDiff b q * weight x * exp (-a^2) := by
    rw [integral_mul_const,integral_mul_const,step_mass]
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun q => g x*(1+q^2)⁻¹)
  · exact hU.mono fun _ hu => ((strip_meas hu _ _ _).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact hd.mono fun _ he => ae_of_all _ (he x)
  · exact integrable_inv_one_add_sq.const_mul _
  have hn : ∀ᵐ q : ℝ, q ≠ -b := by simp [ae_iff]
  exact hn.mono fun q hq => H.strip_point x q hq

theorem regular_limit (hm : IsProfile m) (ht : ∀ᶠ h in 𝓝[>] (0:ℝ), Measurable (t h)) :
    Tendsto (fun h => ∫ r, regular m (n h) (s h) (t h) r / h * weight r) (𝓝[>] 0)
      (𝓝 (∫ r, regularPart m N a B r)) := by
  obtain ⟨c,hc,C,hC,hd⟩ := regular_dom (E := E) hm H.hK H.hL
  apply tendsto_integral_filter_of_dominated_convergence (fun r => C*exp (-(1/2)*‖r‖^2))
  · filter_upwards [H.control,ht] with h hu ht'
    exact (((regular_meas hm ht' hu.pos _ _).div_const h).mul
      (by unfold weight; fun_prop)).aestronglyMeasurable
  · filter_upwards [H.control,H.base.eventually_const_lt H.pos,self_mem_nhdsWithin] with h hu hs hh
    filter_upwards with r
    apply (hd hs.le hh hu r).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hs.le)))
      (exp_pos _).le
  · exact (Gaussian.gauss_int (half_pos zero_lt_one)).const_mul _
  exact (plane_ae H.unit a).mono fun r hr => H.regular_point hm r hr

omit H in
def variation (m : ℝ → ℝ) (N : E) (a : ℝ) (B : E → ℝ) :=
  m a / Gaussian.mass E * ((∫ r, regularPart m N a B r) +
    m 0 * ((∫ x, B (point N x a) * weight x * exp (-a^2)) / √π))

theorem deficit_limit (hm : IsProfile m) (hU : ∀ᶠ h in 𝓝[>] (0:ℝ), MeasurableSet (U h))
    (ht : ∀ᶠ h in 𝓝[>] (0:ℝ), Measurable (t h)) :
    Tendsto (fun h => deficit m (U h) (t h) (s h)/h) (𝓝[>] 0)
      (𝓝 (variation m N a B)) := by
  have ha := (hm.cont.continuousAt (Ici_mem_nhds H.pos)).tendsto.comp H.base
  apply ((ha.div_const (Gaussian.mass E)).mul ((H.regular_limit hm ht).add
    (((H.strip_limit hU).div_const √π).const_mul (m 0)))).congr'
  filter_upwards [H.control,H.base.eventually_const_lt H.pos,self_mem_nhdsWithin,hU,ht]
    with h hc hs hh hu ht'
  exact (split_deficit hm hs.le hh hu ht' hc).symm

end Approach
end NonAffineSinkhorn.Slice
