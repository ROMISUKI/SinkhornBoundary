module
public import Formalization.SinkhornBoundary.Supplement.LayerJets

/-! Integration of a boundary layer with varying normal scale. The
bound is uniform over all integrands with the given normal expression,
and permits arbitrary modifications beyond the collar. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Real Metric
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {k m : ℕ} {r d h T : ℝ}
  {a b σ f : E → ℝ} {g : ℝ → ℝ} {W : E × ℝ → ℝ}

def layerPoly (U : Set E) (a b σ : E → ℝ) (g : ℝ → ℝ) (h : ℝ) :=
  h*moment g 0 * (∫ p, σ p*a p ∂surfaceMeasure U) +
  h^2*moment g 1 * (∫ p, (σ p)^2*b p ∂surfaceMeasure U)

namespace Tube
variable (u : Tube k U r)
include u

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem frontier_bound (hf : ContinuousOn f (frontier U)) :
    ∃ B > (0:ℝ), ∀ p ∈ frontier U, |f p| ≤ B := by
  obtain ⟨B,hB⟩ := u.compact.exists_bound_of_continuousOn hf
  refine ⟨|B|+1,by positivity,fun p hp ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem frontier_min (hf : ContinuousOn f (frontier U)) (hp : ∀ p ∈ frontier U, 0 < f p) :
    ∃ c > (0:ℝ), ∀ p ∈ frontier U, c ≤ f p := by
  obtain ⟨x,hx,hm⟩ := u.compact.exists_isMinOn u.ne hf
  exact ⟨f x,hp _ hx,fun _ hy ↦ hm hy⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] u in
theorem model_cont (hw : ContinuousOn W (frontier U ×ˢ Icc 0 d))
    (hg : LocalizedWeight g) (hs : ContinuousOn σ (frontier U)) (hp : ∀ p ∈ frontier U, 0 < σ p)
    (hh : 0 < h) :
    ContinuousOn (fun z : E × ℝ ↦ W z * g (z.2/(h*σ z.1))) (frontier U ×ˢ Icc 0 d) := by
  have hc := hs.comp (continuousOn_fst (s := frontier U ×ˢ Icc (0:ℝ) d)) (fun _ hz ↦ hz.1)
  exact hw.mul (hg.1.comp (continuousOn_snd.div (continuousOn_const.mul hc)
    (fun _ hz ↦ (mul_pos hh (hp _ hz.1)).ne')) (fun _ hz ↦
      div_nonneg hz.2.1 (mul_pos hh (hp _ hz.1)).le))

set_option maxHeartbeats 600000 in
theorem slab_expansion (hd : 0 < d) (hr : d < r)
    (hw : ContinuousOn W (frontier U ×ˢ Icc 0 d))
    (ha : ContinuousOn a (frontier U)) (hb : ContinuousOn b (frontier U))
    (hs : ContinuousOn σ (frontier U)) (hp : ∀ p ∈ frontier U, 0 < σ p)
    (hg : LocalizedWeight g) (ht : 0 ≤ T)
    (hj : ∀ p ∈ frontier U, ∀ t ∈ seg d, |W (p,t)-a p-b p*t| ≤ T*t^(m+1)) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h → ∀ F : E → ℝ,
      (∀ p ∈ frontier U, ∀ t ∈ Ioo 0 d,
        jac U p t * F (along U p t) = W (p,t) * g (t/(h*σ p))) →
      |(∫ x in slab U (Ioo 0 d), F x) - layerPoly U a b σ g h| ≤ D*h^(m+2) := by
  let := u.area_finite
  obtain ⟨A,hA,hA'⟩ := u.frontier_bound ha
  obtain ⟨B,hB,hB'⟩ := u.frontier_bound hb
  obtain ⟨S,hS,hS'⟩ := u.frontier_bound hs
  let C := (T+A/d^(m+1)+B/d^m)*absMoment g (m+1)
  have hM : 0 ≤ absMoment g (m+1) := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*S^(m+2)*(area U).real univ,by positivity,fun h hh F hF ↦ ?_⟩
  let G := fun z : E × ℝ ↦ W z*g (z.2/(h*σ z.1))
  have hi : Integrable G (cylinder U d) := u.cylinder_int (model_cont hw hg hs hp hh) le_rfl
  have he : (fun z : E × ℝ ↦ jac U z.1 z.2 * F (along U z.1 z.2)) =ᵐ[cylinder U d] G :=
    (u.cylinder_ae d).mono fun _ hz ↦ hF _ hz.1 _ hz.2
  have he' : (∫ x in slab U (Ioo 0 d), F x) = ∫ z, G z ∂cylinder U d :=
    (u.normal_integral hr F (hi.aestronglyMeasurable.congr he.symm)).trans (integral_congr_ae he)
  have i₁ : Integrable (fun p ↦ h*moment g 0*(σ p*a p)) (area U) :=
    (u.area_int (hs.mul ha)).const_mul (h*moment g 0)
  have i₂ : Integrable (fun p ↦ h^2*moment g 1*(σ p^2*b p)) (area U) :=
    (u.area_int ((hs.pow 2).mul hb)).const_mul (h^2*moment g 1)
  rw [he',layerPoly,← u.area_eq,← integral_const_mul,← integral_const_mul,← integral_add i₁ i₂,
    cylinder,integral_prod _ hi,← integral_sub hi.integral_prod_left (i₁.fun_add i₂),
    ← Real.norm_eq_abs,mul_right_comm _ ((area U).real univ)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [u.area_ae] with p hmem
  have hσ := hp p hmem
  have hle := (le_abs_self (σ p)).trans (hS' p hmem)
  have hw' : ContinuousOn (fun t ↦ W (p,t)) (seg d) :=
    hw.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨hmem,hx⟩)
  have hline := hg.line hd (mul_pos hh hσ) hw' (hA' p hmem) (hB' p hmem) ht (hj p hmem)
  rw [Real.norm_eq_abs,show h*moment g 0*(σ p*a p) + h^2*moment g 1*(σ p^2*b p) =
    h*σ p*moment g 0*a p + (h*σ p)^2*moment g 1*b p by ring]
  apply hline.trans
  change C*(h*σ p)^(m+2) ≤ _
  rw [mul_pow,mul_comm (h^(m+2)),← mul_assoc]
  gcongr

theorem off_slab (hb : Bornology.IsBounded U) (hf : ContinuousOn f (closure U))
    (hT : ∀ x ∈ U, d ≤ depth U x → |f x| ≤ T) :
    |(∫ x in U, f x) - (∫ x in slab U (Ioo 0 d), f x)| ≤
      T*volume.real (U \ slab U (Ioo 0 d)) := by
  have hi : IntegrableOn f U := (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hs : slab U (Ioo 0 d) ⊆ U := fun _ hx ↦ (depth_pos u.opened u.ne).mp hx.1
  rw [← setIntegral_sdiff (slab_meas U measurableSet_Ioo) hi hs,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (hb.subset sdiff_subset).measure_lt_top
  intro x hx
  rw [Real.norm_eq_abs]
  exact hT x hx.1 (le_of_not_gt fun hh ↦ hx.2 ⟨(depth_pos u.opened u.ne).mpr hx.1,hh⟩)

theorem expansion (hd : 0 < d) (hr : d < r) (hu : Bornology.IsBounded U)
    (hw : ContinuousOn W (frontier U ×ˢ Icc 0 d))
    (ha : ContinuousOn a (frontier U)) (hb : ContinuousOn b (frontier U))
    (hs : ContinuousOn σ (frontier U)) (hp : ∀ p ∈ frontier U, 0 < σ p)
    (hg : LocalizedWeight g) (ht : 0 ≤ T)
    (hj : ∀ p ∈ frontier U, ∀ t ∈ seg d, |W (p,t)-a p-b p*t| ≤ T*t^(m+1))
    {F : ℝ → E → ℝ} (hc : ∀ h, 0 < h → ContinuousOn (F h) (closure U))
    (he : ∀ h, 0 < h → ∀ p ∈ frontier U, ∀ t ∈ Ioo 0 d,
        jac U p t * F h (along U p t) = W (p,t)*g (t/(h*σ p)))
    {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ h, 0 < h → ∀ x ∈ U, d ≤ depth U x → |F h x| ≤ R*h^(m+2)) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h →
      |(∫ x in U, F h x) - layerPoly U a b σ g h| ≤ D*h^(m+2) := by
  obtain ⟨D,hD,h⟩ := u.slab_expansion hd hr hw ha hb hs hp hg ht hj
  refine ⟨R*volume.real (U \ slab U (Ioo 0 d))+D,by positivity,fun s hs' ↦ ?_⟩
  apply (abs_sub_le _ (∫ x in slab U (Ioo 0 d), F s x) _).trans
  exact (add_le_add (u.off_slab hu (hc s hs') (hF s hs')) (h s hs' (F s) (he s hs'))).trans_eq
    (by ring)

end Tube
end SinkhornBoundary.Collar
