module

public import Formalization.NonAffineSinkhorn.Obstruction
public import Formalization.NonAffineSinkhorn.Ambient

/-! Counterexample in ambient Euclidean space, with the probability
densities extended by zero off the closed unit ball. -/
@[expose] public noncomputable section
open MeasureTheory Real Function Set Filter Metric
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem upper {x : E} (hx : x ∈ body E) (v : E) :
    ⟪v,fderiv ℝ T x v⟫ ≤ 9/4 * ‖v‖^2 := by
  have hu : ‖x‖ ≤ 1 := by simpa [body] using hx
  have hv := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs,mul_pow] at hv
  have ht := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu (n := 2)) (sq_nonneg ‖v‖)
  rw [deriv_T,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm v x,factor]
  linarith only [hv,ht]

theorem normal_stretch {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ T x x = (9/4:ℝ) • x := by
  rw [deriv_T,real_inner_self_eq_norm_sq,factor,hx]
  module

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem regular_ball (a : Param) : (data E a).Defining (fun x => 1-‖x‖^2) := by
  have he (x : E) (hx : x ∈ body E) (hi : x ∉ interior (body E)) : ‖x‖ = 1 := by
    simp [body,interior_closedBall _ one_ne_zero] at hi hx
    exact le_antisymm hx hi
  constructor
  · exact contDiff_const.sub (contDiff_norm_sq ℝ)
  · intro x hx
    change x ∈ interior (body E) at hx
    simp [body,interior_closedBall _ one_ne_zero] at hx
    nlinarith [norm_nonneg x]
  · intro x hx hi
    rw [he _ hx hi]
    norm_num
  intro x hx hi hz
  have h := congrArg (fun l : E →L[ℝ] ℝ => l x) hz
  rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv] at h
  norm_num [innerSL_apply_apply,real_inner_self_eq_norm_sq,he _ hx hi] at h

def F (a : Param) (x : E) := 1 * (root E a x)^2
def G (a : Param) (x : E) := 1 * (qY E a x)^2
def law (f : E → ℝ) := weighted volume ((body E).indicator f)

theorem density_regular (a : Param) :
    (∀ x ∈ body E, 0 < F E a x ∧ 0 < G E a x) ∧
      (∃ K, LipschitzOnWith K (F E a) (body E)) ∧
      (∃ L, LipschitzOnWith L (G E a) (body E)) := by
  have h (f : E → ℝ) (hf : Continuous f) (hl : ∃ K, LipschitzOnWith K f (body E)) :
      ∃ K, LipschitzOnWith K (fun x => 1 * (f x)^2) (body E) := by
    simpa only [sq,one_mul] using lip_product hf hf hl hl
  exact ⟨fun x hx => ⟨(data E a).fp ⟨x,hx⟩,(target E a).fp ⟨x,hx⟩⟩,
    h _ (root_lip E a).choose_spec.continuous ⟨_,(root_lip E a).choose_spec.lipschitzOnWith⟩,
    h _ (qY_reg E a).1 (qY_reg E a).2⟩

theorem laws (a : Param) :
    (data E a).μ.map Subtype.val = law E (F E a) ∧
    (target E a).μ.map Subtype.val = law E (G E a) :=
  ⟨extend_density (U := body E) measurableSet_closedBall (F E a),
   extend_density (U := body E) measurableSet_closedBall (G E a)⟩

theorem ambient_push (a : Param) :
    IsProbabilityMeasure (law E (F E a)) ∧ IsProbabilityMeasure (law E (G E a)) ∧
      (law E (F E a)).map T = law E (G E a) := by
  have := probability E a
  have := target_prob E a
  rw [← (laws E a).1,← (laws E a).2]
  refine ⟨by infer_instance,by infer_instance,?_⟩
  rw [Measure.map_map smooth_T.continuous.measurable measurable_subtype_coe,← pushforward E a]
  erw [Measure.map_map measurable_subtype_coe (onBody E).toMeasurableEquiv.measurable]
  rfl

theorem ambient_bias (a : Param) (ε : ℝ) :
    sinkhorn (law E (F E a)) (law E (G E a)) id id ε -
      transport (law E (F E a)) (law E (G E a)) (sqCost id id) = bias E a ε := by
  have := probability E a
  have := target_prob E a
  have hf := MeasurableEmbedding.subtype_coe (data E a).compact.measurableSet
  have hg := MeasurableEmbedding.subtype_coe (target E a).compact.measurableSet
  rw [← (laws E a).1,← (laws E a).2,sinkhorn_embed _ _ hf hg,transport_embed _ _ hf hg]
  rfl

/-- On a round ball with a fixed non-affine polynomial gradient diffeomorphism,
some strictly positive Lipschitz probability pair has no second coefficient.
The constants in the ellipticity bounds are independent of dimension. -/
theorem counterexample [Nontrivial E] :
    (¬ ∃ (L : E →L[ℝ] E) (b : E), ∀ x ∈ body E, T x = L x + b) ∧
    (∀ x : E, HasGradientAt phi (T x) x) ∧
    ContDiff ℝ 2 (T (E := E)) ∧ ContDiff ℝ 2 (diffeo E).symm ∧
    (∀ x : E, T x ∈ body E ↔ x ∈ body E) ∧
    (∀ x ∈ body E, ∀ v, ⟪v,fderiv ℝ T x v⟫ ∈ Icc (3/8 * ‖v‖^2) (9/4 * ‖v‖^2)) ∧
    (∃ K, LipschitzOnWith K (fderiv ℝ (T (E := E))) (body E)) ∧
    ∃ f g : E → ℝ, (∀ x ∈ body E, 0 < f x ∧ 0 < g x) ∧
      (∃ K, LipschitzOnWith K f (body E)) ∧ (∃ L, LipschitzOnWith L g (body E)) ∧
      IsProbabilityMeasure (law E f) ∧ IsProbabilityMeasure (law E g) ∧
      (law E f).map T = law E g ∧
      ∀ A B : ℝ, ¬ Tendsto (fun ε : ℝ =>
        (sinkhorn (law E f) (law E g) id id ε -
          transport (law E f) (law E g) (sqCost id id) - A * ε ^ (3/2:ℝ))/ε^2)
        (𝓝[>] 0) (𝓝 B) := by
  obtain ⟨a,_,ha⟩ := no_universal_second E
  obtain ⟨hp,hf,hg⟩ := density_regular E a
  obtain ⟨hm,hn,ht⟩ := ambient_push E a
  refine ⟨nonaffine,gradient_T E,smooth_T,inverse_smooth E,T_body,
    fun x hx v => ⟨elliptic x v,upper hx v⟩,
    lip_of_smooth (smooth_T.fderiv_right (m := 1) (by norm_num)),
    F E a,G E a,hp,hf,hg,hm,hn,ht,?_⟩
  intro A B
  simp_rw [ambient_bias E a]
  exact ha A B

end NonAffineSinkhorn.Radial
