module

public import Formalization.NonAffineSinkhorn.ImageCost
public import Formalization.NonAffineSinkhorn.ImageLayer
public import Formalization.NonAffineSinkhorn.Positive

/-! The expansion for a convex source and its image under a smooth
uniformly elliptic gradient. No convexity condition on the image.
The target probability is determined by the source and the transport. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace ENNReal
namespace NonAffineSinkhorn.Body.Gradient
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : Body E} (P : X.Gradient)

def imageDensity := (P.T '' X.U).indicator (fun z => P.Q (invFunOn P.T X.U z)^2)

theorem image_law : X.law.map P.T = weighted volume P.imageDensity := by
  have hm := (X.compact.image P.smooth.continuous).measurableSet
  have he : (fun z => ENNReal.ofReal (P.imageDensity z)) =
      (P.T '' X.U).indicator (fun z => ENNReal.ofReal (P.Q (invFunOn P.T X.U z)^2)) := by
    funext z
    by_cases h : z ∈ P.T '' X.U <;> simp [imageDensity,h]
  rw [← X.push_val,Measure.map_map P.smooth.continuous.measurable measurable_subtype_coe,
    weighted,he,withDensity_indicator hm]
  ext V hv
  let G := V.indicator (fun z => ENNReal.ofReal (P.Q (invFunOn P.T X.U z)^2))
  have ht : Measurable (P.T ∘ (Subtype.val : X.U → E)) :=
    P.smooth.continuous.measurable.comp measurable_subtype_coe
  have hd := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume X.compact.measurableSet
    (fun z _ => (P.smooth.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
    P.injective G
  rw [Measure.map_apply ht hv,prob,weighted,withDensity_apply _ (ht hv),withDensity_apply _ hv,
    ← lintegral_indicator (ht hv),← lintegral_indicator hv]
  change _ = ∫⁻ z in P.T '' X.U, G z
  rw [hd,← lintegral_subtype_comap X.compact.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hh : P.T x ∈ V
  · rw [indicator_of_mem (show x ∈ (P.T ∘ Subtype.val) ⁻¹' V from hh),
      show G (P.T x) = _ from indicator_of_mem hh _,P.injective.leftInvOn_invFunOn x.property,
      ← ENNReal.ofReal_mul (abs_nonneg _),P.densityY x]
    rfl
  rw [indicator_of_notMem (show x ∉ (P.T ∘ Subtype.val) ⁻¹' V from hh),
    show G (P.T x) = 0 from indicator_of_notMem hh _,mul_zero]

theorem target_embedding : MeasurableEmbedding P.target := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  exact (P.target_cont.isClosedEmbedding
    (fun x y he => Subtype.ext (P.injective x.property y.property he))).measurableEmbedding

theorem target_push : X.prob.map P.target = X.law.map P.T := by
  rw [← X.push_val,Measure.map_map P.smooth.continuous.measurable measurable_subtype_coe]
  rfl

theorem layer_integral [IsProbabilityMeasure X.prob] {h : ℝ} (hh : 0 < h) :
    (∫ x in X.U, P.layerDensity h x) = P.layerY h := by
  rw [← integral_subtype X.compact.measurableSet,P.layerY_row hh,prob_int]
  apply integral_congr_ae
  filter_upwards with x
  have hx : project X x = x := Subtype.ext (X.re _ x.property)
  rw [layerDensity,hx,X.ext_eq _ x.property]
  rfl

def biasImage (ε : ℝ) :=
  sinkhorn X.law (X.law.map P.T) id id ε - transport X.law (X.law.map P.T) (sqCost id id)

theorem biasImage_sq [IsProbabilityMeasure X.law] {h : ℝ} (hh : 0 < h) :
    P.biasImage (h^2) = h^2 * (P.model.value h - X.identity.model.value h/2 - P.valueY h/2) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  have := X.prob_instance
  have hx := MeasurableEmbedding.subtype_coe X.compact.measurableSet
  have hy := P.target_embedding
  have he := centered_subtraction (μ := X.prob) (p := Subtype.val)
    continuous_subtype_val P.target_cont (fun x => X.f x) P.gY (pow_pos hh 2)
      ((finrank ℝ E:ℝ)*log (h*√π))
  rw [biasImage,← P.target_push,← X.push_val,sinkhorn_embed _ _ hx hy,transport_embed _ _ hx hy]
  have hg : P.model.g = P.gY := funext fun x => (P.Q_sq x).symm
  unfold Model.value
  rw [P.measure_eq,X.identity.measure_eq,funext P.density_eq,funext X.identity.density_eq,
    funext X.self_density,hg]
  exact he

variable [Nontrivial E]

def secondY := P.bulkY + P.boundaryY
def leadingBias := subtract P.first X.identity.first P.firstY
def secondBias := subtract P.second X.identity.second P.secondY

theorem image_expansion [IsProbabilityMeasure X.prob] :
    Tendsto (fun h => (P.valueY h-h*P.firstY)/h^2) (𝓝[>] 0) (𝓝 P.secondY) := by
  apply (P.valueY_interior.add P.image_layer_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [P.layer_integral hh,← add_div,sub_add_sub_cancel]

/-- Two explicit coefficients in the right-hand expansion of the actual
ambient Sinkhorn divergence, for arbitrary image geometry. -/
theorem general_expansion [IsProbabilityMeasure X.law] {η : Measure E}
    (hp : X.law.map P.T = η) :
    Tendsto (fun ε => (sinkhorn X.law η id id ε - transport X.law η (sqCost id id) -
      P.leadingBias * ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 P.secondBias) := by
  have := X.prob_instance
  rw [← hp]
  exact subtract_limits (D := P.biasImage) (fun _ hh => P.biasImage_sq hh)
    P.expansion X.identity.expansion P.image_expansion

theorem convex_agreement [IsProbabilityMeasure X.law] {Y : Body E} [IsProbabilityMeasure Y.law]
    (ho : P.T '' X.U = Y.U) (hp : X.law.map P.T = Y.law) :
    P.leadingBias = P.surfaceTerm Y ∧ P.secondBias = P.secondTerm Y := by
  have := X.prob_instance
  have he (h : ℝ) (hh : 0 < h) : P.valueY h = Y.identity.model.value h := by
    have ht := P.biasImage_sq hh
    rw [biasImage,hp] at ht
    have hv := mul_left_cancel₀ (pow_pos hh 2).ne' (ht.symm.trans (P.bias_sq ho hp hh))
    linarith
  have hs := P.image_expansion
  have ht : Tendsto (fun h => (P.valueY h-h*Y.identity.first)/h^2) (𝓝[>] 0)
      (𝓝 Y.identity.second) := by
    apply Y.identity.expansion.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [he h hh]
  obtain ⟨h₁,h₂⟩ := unique_coefficients hs ht
  rw [leadingBias,secondBias,surfaceTerm,secondTerm,h₁,h₂]
  exact ⟨rfl,rfl⟩

end NonAffineSinkhorn.Body.Gradient
