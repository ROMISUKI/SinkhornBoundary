module

public import Formalization.NonAffineSinkhorn.BallDepth

/-! Subtraction of the two self costs on the ball and passage to the
three interior limits for a fixed, non-affine map. -/
@[expose] public noncomputable section
open MeasureTheory Real Function Set Filter
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def bias (a : Param) (ε : ℝ) :=
  sinkhorn (data E a).μ (target E a).μ (Subtype.val : body E → E) Subtype.val ε -
    transport (data E a).μ (target E a).μ (sqCost (Subtype.val : body E → E) Subtype.val)

theorem self_g (a : Param) : (data E a).g = (data E a).f ∧ (target E a).g = (target E a).f := by
  constructor <;> funext x
  · change (root E a x.val)^2 / 1 = 1 * (root E a x.val)^2
    ring
  · change (qY E a x.val)^2 / 1 = 1 * (qY E a x.val)^2
    ring

theorem bias_eq (a : Param) {h : ℝ} (hh : 0 < h) :
    bias E a (h^2) = h^2 * ((cross E a).value h - (data E a).value h / 2 -
      (target E a).value h / 2) := by
  let _ : CompactSpace (body E) := isCompact_iff_compactSpace.mp
    (show IsCompact (body E) from isCompact_closedBall _ _)
  let μ : Measure (body E) := (data E a).μ
  let ν : Measure (body E) := (target E a).μ
  have : IsProbabilityMeasure μ := probability E a
  have : IsProbabilityMeasure ν := target_prob E a
  have he := centered_pullback_sub (μ := μ) (ν := ν) (onBody E).toMeasurableEquiv
    (pushforward E a) (p := Subtype.val) (q := Subtype.val)
    continuous_subtype_val continuous_subtype_val (data E a).f (target E a).f
    (pow_pos hh 2) ((Module.finrank ℝ E : ℝ)*log (h*√π))
  have hg : (target E a).f ∘ (onBody E).toMeasurableEquiv = (cross E a).g :=
    funext (target_density E a)
  erw [hg] at he
  unfold Model.value
  rw [(self_g E a).1,(self_g E a).2,cross_measure E a,cross_density E a]
  exact he

def layers (a : Param) (h : ℝ) :=
  (crossFrame E a).layer h - (euclidean E a).layer h/2 - (targetFrame E a).layer h/2

def bulk (a : Param) :=
  let b := stdOrthonormalBasis ℝ E
  (∫ x in body E, (crossFrame E a).integrand b x) -
    (∫ x in body E, (euclidean E a).integrand b x)/2 -
    (∫ x in body E, (targetFrame E a).integrand b x)/2

theorem bias_limit [Nontrivial E] (a : Param) :
    Tendsto (fun h : ℝ => (bias E a (h^2)/h^2 - layers E a h)/h^2)
      (𝓝[>] 0) (𝓝 (bulk E a)) := by
  have := probability E a
  have := cross_prob E a
  have := target_prob E a
  let b := stdOrthonormalBasis ℝ E
  have hx := (crossFrame E a).value_interior b (cross_depth E a)
  have hs := (euclidean E a).value_interior b (depth_ok E a)
  have hy := (targetFrame E a).value_interior b (target_depth E a)
  apply ((hx.sub (hs.div_const 2)).sub (hy.div_const 2)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [bias_eq E a hp,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne'),layers]
  ring

def crossErr (h : ℝ) (x : body E) :=
  residual (cross E flat).μ ((crossFrame E flat).chartP h) x
def targetErr (h : ℝ) (x : body E) := err E h (onBody E x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem frame_fields (s : Model E) (A B : E → E ≃L[ℝ] E)
    (ca : Continuous (fun x => (A x).toContinuousLinearMap))
    (ci : Continuous (fun x => (A x).symm.toContinuousLinearMap))
    (cb : Continuous (fun x => (B x).toContinuousLinearMap))
    (pair : ∀ x ∈ s.U, ∀ u v, ⟪A x u,B x v⟫ = ⟪u,v⟫)
    (factor : ∀ x ∈ s.U, ∀ v, B x (s.M x v) = A x v)
    (vol : ∀ x ∈ s.U, Local.jac (A x) * Local.jac (B x) = 1) :
    let p : Frame s := ⟨A,B,ca,ci,cb,pair,factor,vol⟩
    p.A = A ∧ p.B = B := ⟨rfl,rfl⟩

theorem cross_fields (a : Param) :
    (crossFrame E a).A = (cross E flat).frame.A ∧
    (crossFrame E a).B = (cross E flat).frame.B :=
  let p := (cross E flat).frame
  frame_fields E (cross E a) p.A p.B p.ca p.ci p.cb p.pair p.factor p.volume

theorem cross_same (a : Param) {h : ℝ} (hh : 0 < h) (x : body E) :
    residual (cross E a).μ ((crossFrame E a).chartP h) x = crossErr E h x :=
  shared_deficit E (crossFrame E a) (crossFrame E flat) hh x x rfl
    (Eq.refl (body E)) (Eq.refl SinkhornBoundary.profile) (Eq.refl (fun z : E => 3/2 * depth z))
    (Eq.refl T) ((cross_fields E a).1.trans (cross_fields E flat).1.symm)
    ((cross_fields E a).2.trans (cross_fields E flat).2.symm)

theorem target_same (a : Param) {h : ℝ} (hh : 0 < h) (x : body E) :
    residual (target E a).μ ((targetFrame E a).chartP h) (onBody E x) = targetErr E h x :=
  shared_deficit E (targetFrame E a) (euclidean E flat) hh (onBody E x) (onBody E x) rfl
    (Eq.refl (body E)) (Eq.refl SinkhornBoundary.profile) (Eq.refl depth) (Eq.refl id)
    (Eq.refl (fun _ : E => ContinuousLinearEquiv.refl ℝ E))
    (Eq.refl (fun _ : E => ContinuousLinearEquiv.refl ℝ E))

theorem crossErr_cont {h : ℝ} (hh : 0 < h) : Continuous (crossErr E h) := by
  have := cross_prob E flat
  let _ : CompactSpace (cross E flat).U :=
    isCompact_iff_compactSpace.mp (cross E flat).compact
  exact residual_cont (cross E flat).μ ((crossFrame E flat).chartP_cont hh)

variable [Nontrivial E]
theorem cross_compare : Tendsto (fun h : ℝ =>
    (average E wave (crossErr E) h-average E flat (crossErr E) h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  have := cross_prob E flat
  apply compare_limit E _ (fun _ => crossErr_cont E)
  obtain ⟨c,hc,B,hB,hb⟩ := (crossFrame E flat).chart_decay (cross_depth E flat)
  refine ⟨c,hc,B,hB,?_⟩
  intro h hh x
  apply (hb h hh x).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hB
  apply mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right _ hh.le) (neg_nonpos.mpr hc.le)
  change depth x.val ≤ 3/2*depth x.val
  linarith [depth_nonneg x.val]

theorem target_compare : Tendsto (fun h : ℝ =>
    (average E wave (targetErr E) h-average E flat (targetErr E) h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  have := probability E flat
  apply compare_limit E _ (fun _ hh => (err_cont E hh).comp (onBody E).continuous)
  obtain ⟨c,hc,B,hB,hb⟩ := (euclidean E flat).chart_decay (depth_ok E flat)
  refine ⟨c,hc,B,hB,?_⟩
  intro h hh x
  apply (hb h hh (onBody E x)).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hB
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right (T_depth_lower x) hh.le)
    (neg_nonpos.mpr hc.le)

end NonAffineSinkhorn.Radial
