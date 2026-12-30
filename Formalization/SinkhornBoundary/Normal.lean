module

public import Formalization.SinkhornBoundary.SurfaceMeasure
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! ## Outward unit normal from local positive defining functions -/

@[expose] public section
noncomputable section

open InnerProductSpace Set Filter
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {p n b : E} {F : E → ℝ}

structure Outward (U : Set E) (p n : E) : Prop where
  unit : ‖n‖ = 1
  inward : ∀ v, ⟪n,v⟫ < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, p+t • v ∈ U
  outward : ∀ v, 0 < ⟪n,v⟫ → ∀ᶠ t : ℝ in 𝓝[>] 0, p+t • v ∉ U

theorem Outward.unique (hn : Outward U p n) (hb : Outward U p b) : n = b := by
  by_contra hne
  have h := (inner_lt_one_iff_real_of_norm_eq_one hn.unit hb.unit).mpr hne
  have h₁ : ⟪n,b-n⟫ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hn.unit,one_pow]
    exact sub_neg.mpr h
  have h₂ : 0 < ⟪b,b-n⟫ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hb.unit,one_pow,real_inner_comm]
    exact sub_pos.mpr h
  obtain ⟨_,hx,hx'⟩ := ((hn.inward _ h₁).and (hb.outward _ h₂)).exists
  exact hx' hx

def outwardNormal (U : Set E) (p : E) : E := Classical.epsilon (Outward U p)

theorem Outward.normal_eq (hn : Outward U p n) : outwardNormal U p = n :=
  Outward.unique (Classical.epsilon_spec (p := Outward U p) ⟨n,hn⟩) hn

variable [FiniteDimensional ℝ E]

def chartGradient (F : E → ℝ) (x : E) := (toDual ℝ E).symm (fderiv ℝ F x)

def chartNormal (F : E → ℝ) (x : E) := -(‖chartGradient F x‖⁻¹ • chartGradient F x)

theorem chart_outward (ho : IsOpen U) (hp : p ∈ frontier U) (hc : ContDiffAt ℝ 2 F p)
    (hn : fderiv ℝ F p ≠ 0) (he : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x) :
    Outward U p (chartNormal F p) := by
  let D := fderiv ℝ F p
  have h₀ := defining_zero ho hp hc.continuousAt he
  have hpos : 0 < ‖chartGradient F p‖ := by
    rw [chartGradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hn
  have hdir (v : E) : ⟪chartNormal F p,v⟫ = -(‖chartGradient F p‖⁻¹ * D v) := by
    rw [chartNormal,inner_neg_left,real_inner_smul_left,chartGradient,toDual_symm_apply]
  have ht (v : E) : Tendsto (fun t : ℝ => t⁻¹ * F (p+t • v)) (𝓝[>] 0) (𝓝 (D v)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, p+t • v ∈ U ↔ 0 < F (p+t • v) := by
    let w := fun t : ℝ => p + t • v
    have hw : HasDerivAt w v 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
    have hw₀ : w 0 = p := by simp [w]
    have hv : HasFDerivAt F D (w 0) := by
      rw [hw₀]
      exact (hc.differentiableAt (by norm_num)).hasFDerivAt
    have hl := (hv.comp_hasDerivAt 0 hw).tendsto_slope_zero_right
    have hw' : Tendsto w (𝓝[>] 0) (𝓝 p) := hw₀ ▸ hw.continuousAt.continuousWithinAt
    refine ⟨?_,hw'.eventually he⟩
    simpa only [Function.comp_apply,zero_add,hw₀,h₀,sub_zero,smul_eq_mul] using hl
  refine ⟨?_,fun v hv => ?_,fun v hv => ?_⟩
  · rw [chartNormal,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  · rw [hdir,neg_lt_zero] at hv
    have hD : 0 < D v := pos_of_mul_pos_right hv (inv_pos.mpr hpos).le
    filter_upwards [(ht v).1.eventually (lt_mem_nhds hD),(ht v).2,self_mem_nhdsWithin]
      with t ht' he' ht₀
    exact he'.mpr (pos_of_mul_pos_right ht' (inv_pos.mpr (show 0 < t from ht₀)).le)
  · rw [hdir,neg_pos] at hv
    have hD : D v < 0 := neg_of_mul_neg_right hv (inv_pos.mpr hpos).le
    filter_upwards [(ht v).1.eventually (gt_mem_nhds hD),(ht v).2,self_mem_nhdsWithin]
      with t ht' he' ht₀
    exact fun hx => ht'.not_ge (mul_pos (inv_pos.mpr (show 0 < t from ht₀)) (he'.mp hx)).le

theorem regular_normal (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    Outward U p (outwardNormal U p) := by
  obtain ⟨F,hc,hn,he⟩ := hd p hp
  have h := chart_outward ho hp hc hn he
  rw [h.normal_eq]
  exact h

theorem normal_smooth (ho : IsOpen U) (hd : RegularBoundary U) :
    ContDiffOn ℝ 1 (outwardNormal U) (frontier U) := by
  intro p hp
  obtain ⟨F,hc,hn,he⟩ := hd p hp
  have hg : ContDiffAt ℝ 1 (chartGradient F) p := by
    let J : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact J.contDiff.contDiffAt.comp p (hc.fderiv_right (m := 1) (by norm_num))
  have hg₀ : chartGradient F p ≠ 0 := by
    apply norm_pos_iff.mp
    rw [chartGradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hn
  have h : ContDiffAt ℝ 1 (chartNormal F) p :=
    (((hg.norm ℝ hg₀).inv (norm_ne_zero_iff.mpr hg₀)).smul hg).neg
  refine h.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hc.eventually (by norm_num)),
    mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr he),
    mem_nhdsWithin_of_mem_nhds ((hc.continuousAt_fderiv (by norm_num)).eventually
      (isOpen_ne.mem_nhds hn))] with x hx h₁ h₂ h₃
  exact (chart_outward ho hx h₁ h₃ h₂).normal_eq

end SinkhornBoundary
