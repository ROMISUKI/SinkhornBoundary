module

public import Formalization.NonAffineSinkhorn.SmoothData

/-! Recover the pointwise density equation, including its boundary
values, from pushforward of the ambient probability measures. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
open scoped Topology ENNReal RealInnerProductSpace
namespace NonAffineSinkhorn.Body
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X Y : Body E}

namespace Gradient
variable (P : X.Gradient) (ho : P.T '' X.U = Y.U)
include ho

theorem maps : MapsTo P.T X.U Y.U := fun _ hx => ho ▸ mem_image_of_mem _ hx

def label (ho : P.T '' X.U = Y.U) : X.U ≃ₜ Y.U := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  let t : X.U → Y.U := fun x => ⟨P.T x,P.maps ho x.property⟩
  have h : Bijective t := by
    constructor
    · exact fun x y he => Subtype.ext (P.injective x.property y.property (congrArg Subtype.val he))
    intro y
    obtain ⟨x,hx,h⟩ := (show y.val ∈ P.T '' X.U by rw [ho]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective t h)
    ((P.smooth.continuous.comp continuous_subtype_val).subtype_mk _)

theorem label_val (x : X.U) : (P.label ho x).val = P.T x := rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem label_push (hp : X.law.map P.T = Y.law) :
    X.prob.map (P.label ho).toMeasurableEquiv = Y.prob := by
  apply (MeasurableEmbedding.subtype_coe Y.compact.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (P.label ho).toMeasurableEquiv.measurable,
    Y.push_val,← hp,← X.push_val,Measure.map_map P.smooth.continuous.measurable measurable_subtype_coe]
  rfl

theorem jacobi (hp : X.law.map P.T = Y.law) (x : E) (hx : x ∈ X.U) :
    |(fderiv ℝ P.T x).det| * Y.f (P.T x) = X.f x := by
  let e := (P.label ho).toMeasurableEquiv
  let J := fun x => |(fderiv ℝ P.T x).det| * Y.f (P.T x)
  have hc : ContinuousOn J X.U := P.det_smooth.continuous.abs.continuousOn.mul
    (Y.density.continuousOn.comp P.smooth.continuous.continuousOn (P.maps ho))
  have he : (weighted volume (J ∘ (Subtype.val : X.U → E))).map e = Y.prob := by
    ext V hv
    let D := V.indicator (fun y => ENNReal.ofReal (Y.f y.val))
    let G := extend (Subtype.val : Y.U → E) D 0
    have hG (y : Y.U) : G y = D y := Subtype.val_injective.extend_apply _ _ _
    have hd := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume X.compact.measurableSet
      (fun z hz => (P.model.deriv z hz).hasFDerivWithinAt) P.injective G
    change (∫⁻ y in P.T '' X.U, G y) =
      ∫⁻ z in X.U, ENNReal.ofReal |(fderiv ℝ P.T z).det| * G (P.T z) at hd
    rw [ho,← lintegral_subtype_comap Y.compact.measurableSet,
      ← lintegral_subtype_comap X.compact.measurableSet] at hd
    rw [Measure.map_apply e.measurable hv,prob,weighted,weighted,
      withDensity_apply _ (e.measurable hv),withDensity_apply _ hv,
      ← lintegral_indicator (e.measurable hv),← lintegral_indicator hv]
    change _ = ∫⁻ y, D y ∂(volume : Measure Y.U)
    simp_rw [← hG]
    refine Eq.trans ?_ hd.symm
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal |(fderiv ℝ P.T z).det| * G (e z)
    rw [hG]
    by_cases hm : e z ∈ V
    · rw [indicator_of_mem (show z ∈ e ⁻¹' V from hm),
        show D (e z) = _ from indicator_of_mem hm _,← ENNReal.ofReal_mul (abs_nonneg _)]
      rfl
    rw [indicator_of_notMem (show z ∉ e ⁻¹' V from hm),
      show D (e z) = 0 from indicator_of_notMem hm _,mul_zero]
  have hq := e.measurableEmbedding.map_injective (he.trans (P.label_push ho hp).symm)
  have hs : weighted volume (X.U.indicator J) = X.law := by
    rw [← extend_density X.compact.measurableSet,← X.push_val]
    exact congrArg (Measure.map Subtype.val) hq
  classical
  have hm₁ : Measurable (X.U.indicator J) :=
    hc.measurable_piecewise continuousOn_const X.compact.measurableSet
  have hm₂ : Measurable (X.U.indicator X.f) :=
    X.density.continuousOn.measurable_piecewise continuousOn_const X.compact.measurableSet
  have hm := (withDensity_eq_iff_of_sigmaFinite hm₁.ennreal_ofReal.aemeasurable
    hm₂.ennreal_ofReal.aemeasurable).mp hs
  have hu : J =ᵐ[volume.restrict X.U] X.f := by
    filter_upwards [ae_restrict_of_ae hm,ae_restrict_mem X.compact.measurableSet] with z h hz
    rw [indicator_of_mem hz,indicator_of_mem hz] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (abs_nonneg _)
      (Y.positive _ (P.maps ho hz)).le) (X.positive _ hz).le).mp h
  apply Measure.eqOn_of_ae_eq hu hc X.density.continuousOn _ hx
  rw [X.convex.closure_interior_eq_closure_of_nonempty_interior ⟨_,X.center⟩]
  exact subset_closure

end Gradient
end NonAffineSinkhorn.Body
