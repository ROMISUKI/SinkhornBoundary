module
public import Formalization.SinkhornBoundary.Supplement.ConormalMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A trace formula for an arbitrary continuous defining function D
with a known, positive one-sided normal derivative. A continuous tent
of width h avoids a moving discontinuity under change of variables. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {F D A S : E → ℝ} {k : ℕ} {r h b a : ℝ}

def tent (s : ℝ) := max (1-s) 0
def tentMass (U : Set E) (F D : E → ℝ) (h : ℝ) :=
  (∫ x in U, F x * tent (D x/h))/h

theorem tent_cont : Continuous tent := by unfold tent; fun_prop

theorem tent_zero (ha : 1 ≤ a) : tent a = 0 := max_eq_right (sub_nonpos.mpr ha)

theorem tent_le (ha : 0 ≤ a) : ‖tent a‖ ≤ 1 := by
  rw [tent,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ ha) zero_le_one

theorem tent_mass {s : ℝ} (hs : 0 < s) (hs' : s ≤ b) (he : a*s = 1) :
    (∫ t in Ioo 0 b, tent (a*t)) = s/2 := by
  have ha : 0 < a := pos_of_mul_pos_left (he.symm ▸ zero_lt_one : 0 < a*s) hs.le
  have hw : ∀ t ∈ Ioo 0 b \ Ioo 0 s, tent (a*t) = 0 := by
    intro t ht
    have h : s ≤ t := le_of_not_gt (fun h ↦ ht.2 ⟨ht.1.1,h⟩)
    exact tent_zero (he.symm.trans_le (mul_le_mul_of_nonneg_left h ha.le))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    (Ioo_subset_Ioo le_rfl hs') hw]
  have hi : (∫ t in Ioo 0 s, tent (a*t)) = ∫ t in Ioo 0 s, (1-a*t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact max_eq_left (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2.le ha.le).trans_eq he))
  rw [hi,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ ↦ a*t) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_id,smul_eq_mul]
  linarith only [congrArg (· * s) he]

theorem scale_open (F : ℝ → ℝ) (hh : 0 < h) (hb : 0 < b) :
    (∫ t in Ioo 0 (h*b), F t)/h = ∫ s in Ioo 0 b, F (h*s) := by
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (mul_pos hh hb).le,
    ← intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_comp_mul_left F hh.ne',
    mul_zero,smul_eq_mul,div_eq_inv_mul]

theorem right_mul (ha : 0 < a) : Tendsto (fun h : ℝ ↦ h*a) (𝓝[>] 0) (𝓝[>] 0) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.mul_const a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos ht ha

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem rescale_cont {G : E × ℝ → ℝ} (hg : ContinuousOn G (frontier U ×ˢ Icc 0 a))
    (hh : 0 < h) (hb : h*b ≤ a) :
    ContinuousOn (fun z : E × ℝ ↦ G (z.1,h*z.2)) (frontier U ×ˢ Icc 0 b) := by
  let f := fun z : E × ℝ ↦ (z.1,h*z.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : MapsTo f (frontier U ×ˢ Icc 0 b) (frontier U ×ˢ Icc 0 a) :=
    fun _ hz ↦ ⟨hz.1,mul_nonneg hh.le hz.2.1,(mul_le_mul_of_nonneg_left hz.2.2 hh.le).trans hb⟩
  exact hg.comp hc.continuousOn hm

namespace Tube
variable (u : Tube k U r)
include u

theorem scaled_layer (hf : ContinuousOn F (closure U)) (hh : 0 < h) (hb : 0 < b)
    (hr : h*b < r) :
    (∫ x in slab U (Ioo 0 (h*b)), F x)/h =
      ∫ z, jac U z.1 (h*z.2) * F (along U z.1 (h*z.2)) ∂cylinder U b := by
  let := u.area_finite
  have hc : ContinuousOn (fun z : E × ℝ ↦ jac U z.1 (h*z.2) * F (along U z.1 (h*z.2)))
      (frontier U ×ˢ Icc 0 b) :=
    rescale_cont (u.layer_cont hr hf) hh le_rfl
  have hi := u.cylinder_int hc le_rfl
  rw [u.layer_integral hr hf,← integral_div,cylinder,integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun p ↦
    scale_open (fun t ↦ jac U p t * F (along U p t)) hh hb)

theorem tent_local (hf : ContinuousOn F (closure U)) (hd : ContinuousOn D (closure U))
    (hb : 0 < b) (hl : ∀ x ∈ U, depth U x ≤ b*D x) (hh : 0 < h) (hr : h*b < r) :
    tentMass U F D h = ∫ z, jac U z.1 (h*z.2) *
      (F (along U z.1 (h*z.2)) * tent (D (along U z.1 (h*z.2))/h)) ∂cylinder U b := by
  let f := fun x ↦ F x * tent (D x/h)
  have hc : ContinuousOn f (closure U) := hf.mul
    (tent_cont.comp_continuousOn (hd.div_const h))
  have hs : slab U (Ioo 0 (h*b)) ⊆ U := fun x hx ↦ (depth_pos u.opened u.ne).mp hx.1
  have he : ∀ x ∈ U \ slab U (Ioo 0 (h*b)), f x = 0 := by
    intro x hx
    have h₁ : h*b ≤ depth U x :=
      le_of_not_gt fun ht ↦ hx.2 ⟨(depth_pos u.opened u.ne).mpr hx.1,ht⟩
    have h₂ := h₁.trans (hl x hx.1)
    rw [mul_comm h] at h₂
    have hz : 1 ≤ D x/h := by
      rw [le_div_iff₀ hh,one_mul]; exact le_of_mul_le_mul_left h₂ hb
    simp [f,tent_zero hz]
  rw [tentMass,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero u.opened.measurableSet hs he]
  exact u.scaled_layer hc hh hb hr

set_option maxHeartbeats 800000 in
theorem tent_limit (hf : ContinuousOn F (closure U)) (hd : ContinuousOn D (closure U))
    (hb : 0 < b) (hl : ∀ x ∈ U, depth U x ≤ b*D x) (ha : ContinuousOn A (frontier U))
    (hs : ∀ p ∈ frontier U, 0 < S p ∧ S p ≤ b ∧ A p*S p = 1)
    (ht : ∀ p ∈ frontier U, Tendsto (fun t ↦ D (along U p t)/t) (𝓝[>] 0) (𝓝 (A p))) :
    Tendsto (tentMass U F D) (𝓝[>] 0) (𝓝 ((∫ p, F p * S p ∂area U)/2)) := by
  let := u.area_finite
  let : IsFiniteMeasure (cylinder U b) := by unfold cylinder; infer_instance
  let G := fun h (z : E × ℝ) ↦ jac U z.1 (h*z.2) *
    (F (along U z.1 (h*z.2)) * tent (D (along U z.1 (h*z.2))/h))
  let g := fun z : E × ℝ ↦ F z.1 * tent (A z.1*z.2)
  have hm₀ : MapsTo Prod.fst (frontier U ×ˢ Icc 0 b) (frontier U) := fun _ hz ↦ hz.1
  have hg : ContinuousOn g (frontier U ×ˢ Icc 0 b) :=
    ((hf.mono frontier_subset_closure).comp continuousOn_fst hm₀).mul (tent_cont.comp_continuousOn
      ((ha.comp continuousOn_fst hm₀).mul continuousOn_snd))
  have hi : (∫ z, g z ∂cylinder U b) = (∫ p, F p * S p ∂area U)/2 := by
    have hi' := u.cylinder_int hg le_rfl
    rw [cylinder,integral_prod _ hi',← integral_div]
    apply integral_congr_ae
    filter_upwards [u.area_ae] with p hp
    obtain ⟨hs₁,hs₂,hs₃⟩ := hs p hp
    simp only [g,integral_const_mul,tent_mass hs₁ hs₂ hs₃,mul_div_assoc]
  obtain ⟨K,hK⟩ := (u.compact.prod isCompact_Icc).exists_bound_of_continuousOn
    (u.layer_cont (half_lt_self u.pos) hf)
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h*b < r/2 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos u.pos) hb)] with h hh
    exact ⟨hh.1,(lt_div_iff₀ hb).mp hh.2⟩
  have ht' : Tendsto (fun h ↦ ∫ z, G h z ∂cylinder U b) (𝓝[>] 0)
      (𝓝 (∫ z, g z ∂cylinder U b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [he] with h hh
      have hc := hf.mul (tent_cont.comp_continuousOn (hd.div_const h))
      have hc' : ContinuousOn (G h) (frontier U ×ˢ Icc 0 b) :=
        rescale_cont (u.layer_cont (half_lt_self u.pos) hc) hh.1 hh.2.le
      exact (u.cylinder_int hc' le_rfl).aestronglyMeasurable
    · filter_upwards [he] with h hh
      filter_upwards [u.cylinder_ae b] with z hz
      have ht₀ := mul_pos hh.1 hz.2.1
      have ht₁ := (mul_lt_mul_of_pos_left hz.2.2 hh.1).trans hh.2
      have he' := (u.inverse z.1 hz.1 (h*z.2) (by rw [abs_of_pos ht₀]
                                                  exact ht₁.trans (half_lt_self u.pos))).2
      have hx := (depth_pos u.opened u.ne).mp (ht₀.trans_eq he'.symm)
      have hn := pos_of_mul_pos_right ((ht₀.trans_eq he'.symm).trans_le (hl _ hx)) hb.le
      unfold G
      rw [← mul_assoc,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (tent_le (div_nonneg hn.le hh.1.le))).trans
        (hK (z.1,h*z.2) ⟨hz.1,ht₀.le,ht₁.le⟩)
    · filter_upwards [u.cylinder_ae b] with z hz
      have hl' := right_mul hz.2.1
      have hl₀ := hl'.mono_right nhdsWithin_le_nhds
      have hq : Tendsto (fun h : ℝ ↦ (z.1,h*z.2)) (𝓝[>] 0)
          (𝓝[frontier U ×ˢ Icc 0 (r/2)] (z.1,0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hl₀,?_⟩
        filter_upwards [hl'.eventually (Ioo_mem_nhdsGT (half_pos u.pos))] with h hh
        exact ⟨hz.1,hh.1.le,hh.2.le⟩
      have hm := ((u.layer_cont (half_lt_self u.pos) hf) (z.1,0)
        ⟨hz.1,left_mem_Icc.mpr (half_pos u.pos).le⟩).tendsto.comp hq
      have hw : Tendsto (fun h ↦ D (along U z.1 (h*z.2))/h) (𝓝[>] 0) (𝓝 (A z.1*z.2)) := by
        refine (((ht _ hz.1).comp hl').mul_const z.2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        dsimp only [Function.comp_apply]
        rw [div_mul_eq_div_div,div_mul_cancel₀ _ hz.2.1.ne']
      have hm' := hm.mul (tent_cont.continuousAt.tendsto.comp hw)
      simpa only [g,G,Function.comp_def,jac_zero,along,zero_smul,sub_zero,one_mul,
        mul_assoc] using hm'
  rw [hi] at ht'
  exact ht'.congr' (he.mono fun _ hh ↦ (u.tent_local hf hd hb hl hh.1
    (hh.2.trans (half_lt_self u.pos))).symm)

theorem normal_tent (hf : ContinuousOn F (closure U)) :
    Tendsto (tentMass U F (depth U)) (𝓝[>] 0) (𝓝 ((∫ p, F p ∂area U)/2)) := by
  have ht (p) (hp : p ∈ frontier U) :
      Tendsto (fun t ↦ depth U (along U p t)/t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT u.pos] with t ht
    rw [(u.inverse p hp t (by rw [abs_of_pos ht.1]; exact ht.2)).2,div_self ht.1.ne']
  simpa only [mul_one] using u.tent_limit hf (depth_cont U).continuousOn zero_lt_one
    (fun _ _ ↦ by simp) (A := fun _ ↦ 1) (S := fun _ ↦ 1) continuousOn_const
    (fun _ _ ↦ by simp) ht

end Tube
end SinkhornBoundary.Collar
