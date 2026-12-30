module

public import Formalization.NonAffineSinkhorn.ImageControl

/-! The two jets of the target height in the translated image. In this
chart the quadratic displacement is the full Taylor remainder of `T`. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {z : E} {x : ℝ → X.U}
  {a : ℝ} (hz : z ∈ X.U) (hi : z ∉ interior X.U)
  (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
  (ha : Tendsto (fun h => P.depth (x h)/h) (𝓝[>] 0) (𝓝 a))

include hz hx in
theorem secant {r y : ℝ → E} {u : E} (hr : Tendsto r (𝓝[>] 0) (𝓝 u))
    (hy : ∀ᶠ h in 𝓝[>] (0:ℝ), y h ∈ X.U ∧ P.chart (x h) (y h) = h • r h) :
    Tendsto y (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun h => h⁻¹ • (y h-(x h).val)) (𝓝[>] 0) (𝓝 (P.inv z u)) := by
  let b := P.ellipticity⁻¹
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖y h-(x h).val‖ ≤ b*(h*‖r h‖) := by
    filter_upwards [hy,self_mem_nhdsWithin] with h ⟨hm,he⟩ hh
    have hu : ‖y h-(x h).val‖ ≤ b*‖P.chart (x h) (y h)‖ := P.lower_dist (x h).property hm
    rwa [he,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < h from hh)] at hu
  have hc := (small.mul hr.norm).const_mul b
  rw [zero_mul,mul_zero] at hc
  have ht := (squeeze_zero_norm' hb hc).add hx
  simp only [sub_add_cancel,zero_add] at ht
  refine ⟨ht,?_⟩
  have hk : Tendsto (fun h => h⁻¹ • P.remT (x h) (y h)) (𝓝[>] 0) (𝓝 0) := by
    have hm := (small.mul ((hr.norm.const_mul b).pow 2)).const_mul (P.model.K:ℝ)
    rw [zero_mul,mul_zero] at hm
    apply squeeze_zero_norm' _ hm
    filter_upwards [hy,hb,self_mem_nhdsWithin] with h hy' h₁ hh
    have hh' : 0 < h := hh
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hh',← div_eq_inv_mul,div_le_iff₀ hh']
    apply (P.remT_bound (x h).property hy'.1).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      P.model.K.coe_nonneg).trans_eq (by ring)
  have hd := hr.sub hk
  rw [sub_zero] at hd
  have heval : Continuous (fun q : (E →L[ℝ] E) × E => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  apply ((heval.tendsto _).comp
    (((P.inv_at hz).continuousAt.tendsto.comp hx).prodMk_nhds hd)).congr'
  filter_upwards [hy,self_mem_nhdsWithin] with h ⟨_,he⟩ hh
  change P.inv (x h) (r h - h⁻¹ • P.remT (x h) (y h)) = _
  have h₁ : P.chart (x h) (y h) - P.remT (x h) (y h) =
      fderiv ℝ P.T (x h) (y h-(x h).val) := by unfold chart remT; abel
  rw [he] at h₁
  rw [← P.inv_eq (x h).property (h⁻¹ • (y h-(x h).val)),map_smul,← h₁,smul_sub,
    inv_smul_smul₀ (show 0 < h from hh).ne']

include hz hi hx ha in
theorem norm_gap :
    Tendsto (fun h => (‖P.normalVector (x h)‖-P.speed (x h))/h) (𝓝[>] 0) (𝓝 0) := by
  have hs := (P.speed_at hz).continuousAt.tendsto.comp hx
  have hF := (X.smooth.continuous.tendsto _).comp hx
  have hw := (P.vector_at hz).continuousAt.tendsto.comp hx
  have ht := (((ha.mul hs).mul hF).neg).div (hw.norm.add hs)
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (P.speed_pos hz)).ne'
  rw [X.zero z hz hi,mul_zero,neg_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn := P.speed_pos (x h).property
  have hp : 0 < h := hh
  have hm := add_pos_of_nonneg_of_pos (norm_nonneg (P.normalVector (x h))) hn
  simp only [Pi.div_apply,comp_apply,P.depth_eq (x h).property]
  field_simp
  nlinarith only [P.speed_sq (x h)]

variable [Nontrivial E]

def heightPoly (z : E) (a : ℝ) (u : E) :=
  let v := P.inv z u
  let N := P.direction z
  (-(1/2:ℝ) * Hess X.F z v v - ‖P.normalVector z‖ * ⟪N,(1/2:ℝ) • Hess P.T z v v⟫ +
    fderiv ℝ P.speed z v * (a-⟪N,u⟫)) / P.speed z

include hz hi hx ha
theorem inner_height (r : ℝ → E) (u : E) (hr : Tendsto r (𝓝[>] 0) (𝓝 u))
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ P.region (x h) h) :
    Tendsto (fun h => (P.depth (x h)/h-⟪P.direction (x h),r h⟫-P.height (x h) h (r h))/h)
      (𝓝[>] 0) (𝓝 (P.heightPoly z a u)) := by
  let y := fun h => invFunOn (P.chart (x h)) X.U (h • r h)
  have hy : ∀ᶠ h in 𝓝[>] (0:ℝ), y h ∈ X.U ∧ P.chart (x h) (y h) = h • r h :=
    hm.mono fun _ hmem => ⟨invFunOn_mem hmem,invFunOn_eq hmem⟩
  obtain ⟨hy',hv⟩ := P.secant hz hx hr hy
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), id h ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun h h' => (show 0 < h from h').ne'
  have ht := Moving.second X.smooth hx hy' hh hv
  have hd := Moving.first ((P.speed_at hz).hasStrictFDerivAt_fderiv one_ne_zero) hx hy' hh hv
  have hn := (P.direction_at hz hi).tendsto.comp hx
  have hk := hn.inner (𝕜 := ℝ) (Moving.second P.smooth hx hy' hh hv)
  have hs := (P.speed_at hz).continuousAt.tendsto.comp hy'
  have hw := ((P.vector_at hz).continuousAt.tendsto.comp hx).norm
  have hv' := hn.inner (𝕜 := ℝ) hr
  have hlim := (((ht.neg.sub (hw.mul hk)).add ((P.norm_gap hz hi hx ha).mul hv')).add
    (hd.mul (ha.sub hv'))).div hs (P.speed_pos hz).ne'
  simp only [zero_mul,add_zero,comp_apply,id_eq,real_inner_smul_right,smul_eq_mul,
    ← div_eq_inv_mul] at hlim
  unfold heightPoly
  simp only [neg_mul,real_inner_smul_right]
  apply hlim.congr'
  filter_upwards [hy,hh] with h ⟨hu,he⟩ hh'
  rw [Pi.div_apply,P.hi_eq _ hu he]
  apply difference_identity hh' (P.speed_pos hu).ne' (P.speed_depth (x h).property)
    (P.speed_depth hu)
  have h₁ : fderiv ℝ P.T (x h) (y h-(x h).val) = h • r h - P.remT (x h) (y h) := by
    rw [← he]
    unfold chart remT
    abel
  conv_lhs => rw [P.direction_pair (x h).property,h₁,inner_sub_right,real_inner_smul_right]
  rfl

theorem deficit_limit [MeasurableSpace E] [BorelSpace E]
    (hx' : ∀ᶠ h in 𝓝[>] (0:ℝ), (x h).val ∈ interior X.U) (ha' : 0 < a) :
    Tendsto (fun h => deficit profile (P.region (x h) h) (P.height (x h) h) (P.depth (x h)/h)/h)
      (𝓝[>] 0) (𝓝 (Approach.variation profile (P.direction z) a (P.heightPoly z a))) := by
  obtain ⟨K,hK,L,hL,hc⟩ := P.controlled
  have hA : Approach (fun h => P.direction (x h)) (fun h => P.region (x h) h)
      (fun h => P.height (x h) h) (fun h => P.depth (x h)/h) K L (P.direction z) a
      (P.heightPoly z a) :=
    ⟨hK,hL,ha',ha,(P.direction_at hz hi).tendsto.comp hx,
      (hx'.and self_mem_nhdsWithin).mono fun h h' => hc _ h'.1 h h'.2,
      hx'.mono fun h h' => P.exits _ h' h,P.inner_height hz hi hx ha⟩
  exact hA.deficit_limit isProfile_profile (.of_forall fun _ => P.region_meas _ _)
    (.of_forall fun _ => P.height_meas _ _)

end NonAffineSinkhorn.Body.Gradient
