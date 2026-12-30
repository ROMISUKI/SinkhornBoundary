module

public import Formalization.SinkhornBoundary.LocalArea

/-! ## Comparing the areas of two parametrizations with the same differential -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace SinkhornBoundary

variable {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Set X} {p : X} {f g k : X → E} {a b c : ℝ}

/-- Strict first-order equivalence relative to a set, including points at its edge. -/
def FirstOrderEq (S : Set X) (p : X) (f g : X → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ u ∈ 𝓝[S] p, ∀ x ∈ u, ∀ y ∈ u,
    ‖f x-f y-(g x-g y)‖ ≤ ε*dist x y

namespace FirstOrderEq

omit [NormedSpace ℝ E] in
theorem symm (h : FirstOrderEq S p f g) : FirstOrderEq S p g f := by
  intro ε he
  obtain ⟨u,hu,hd⟩ := h ε he
  refine ⟨u,hu,fun x hx y hy => ?_⟩
  rw [norm_sub_rev]
  exact hd x hx y hy

omit [NormedSpace ℝ E] in
theorem trans (h : FirstOrderEq S p f g) (h' : FirstOrderEq S p g k) :
    FirstOrderEq S p f k := by
  intro ε he
  obtain ⟨u,hu,hd⟩ := h (ε/2) (half_pos he)
  obtain ⟨v,hv,hd'⟩ := h' (ε/2) (half_pos he)
  refine ⟨_,inter_mem hu hv,fun x hx y hy => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g x-g y) _).trans
    ((add_le_add (hd _ hx.1 _ hy.1) (hd' _ hx.2 _ hy.2)).trans_eq (by ring))

theorem linear (h : FirstOrderEq S p f g) (A : E →L[ℝ] F) :
    FirstOrderEq S p (A ∘ f) (A ∘ g) := by
  intro ε he
  obtain ⟨u,hu,hd⟩ := h (ε/(‖A‖+1)) (by positivity)
  refine ⟨u,hu,fun x hx y hy => ?_⟩
  simp only [comp_apply,← map_sub]
  apply (A.le_opNorm _).trans
  have hh := mul_le_mul (show ‖A‖ ≤ ‖A‖+1 by linarith) (hd _ hx _ hy)
    (norm_nonneg _) (by positivity)
  exact hh.trans_eq (by field_simp)

theorem of_strict {x : E} {U : Set E} {A : E →L[ℝ] F} {T : E → F}
    (h : HasStrictFDerivAt T A x) : FirstOrderEq U x T A := by
  intro ε he
  obtain ⟨u,hu,hd⟩ := h.approximates_deriv_on_nhds (c := ⟨ε,he.le⟩) (.inr he)
  refine ⟨_,mem_nhdsWithin_of_mem_nhds hu,fun y hy z hz => ?_⟩
  rw [← map_sub,dist_eq_norm]
  exact hd _ hy _ hz

omit [NormedSpace ℝ E] in
theorem distances (h : FirstOrderEq S p f g) (hc : 0 < c)
    (hl : ∀ x ∈ S, ∀ y ∈ S, c*dist x y ≤ dist (f x) (f y)) (ha : 1 < a) :
    ∃ u ∈ 𝓝[S] p, ∀ x ∈ u, ∀ y ∈ u,
      dist (f x) (f y) ≤ a*dist (g x) (g y) ∧ dist (g x) (g y) ≤ a*dist (f x) (f y) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  obtain ⟨u,hu,hd⟩ := h ((a-1)*c/a) (by have := sub_pos.mpr ha; positivity)
  refine ⟨_,inter_mem hu self_mem_nhdsWithin,fun x hx y hy => ?_⟩
  have h₁ := (abs_norm_sub_norm_le (f x-f y) (g x-g y)).trans (hd _ hx.1 _ hy.1)
  rw [← dist_eq_norm,← dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ ha₀] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hl _ hx.2 _ hy.2) (sub_nonneg.mpr ha.le)
  have h₃ := (mul_le_mul_of_nonneg_right (le_abs_self
    (dist (f x) (f y)-dist (g x) (g y))) ha₀.le).trans h₁
  have h₄ := (mul_le_mul_of_nonneg_left ha.le (abs_nonneg
    (dist (f x) (f y)-dist (g x) (g y)))).trans h₁
  constructor
  · linarith only [h₂,h₃]
  linarith only [h₂,h₄,neg_le_abs (dist (f x) (f y)-dist (g x) (g y))]

end FirstOrderEq

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [MetricSpace X] in
theorem area_le_of_dist [Nonempty X] (d : ℕ) (ha : 0 ≤ a)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ a*dist (g x) (g y)) :
    μHE[d] (f '' S) ≤ ENNReal.ofReal (a^d)*μHE[d] (g '' S) := by
  let F := f ∘ invFunOn g S
  have he (x : X) (hx : x ∈ S) : F (g x) = f x := by
    have h := hl _ (invFunOn_apply_mem (f := g) hx) _ hx
    rw [invFunOn_apply_eq (f := g) hx,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have hi : f '' S = F '' (g '' S) := by
    rw [image_image]
    exact EqOn.image_eq (fun x hx => (he x hx).symm)
  let a₀ : ℝ≥0 := ⟨a,ha⟩
  have hF : LipschitzOnWith a₀ F (g '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he _ hx,he _ hy]
    exact hl _ hx _ hy
  have h := hF.hausdorffMeasure_image_le (by positivity : (0:ℝ) ≤ (d:ℝ))
  rw [ENNReal.rpow_natCast] at h
  have hea : ENNReal.ofReal a = (a₀:ℝ≥0∞) :=
    (show ENNReal.ofReal (a₀:ℝ) = (a₀:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)
  rw [hi,Measure.euclideanHausdorffMeasure_def,smul_apply,smul_apply,
    ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm,
    ENNReal.ofReal_pow ha,hea]
  exact mul_le_mul_right h _

omit [NormedSpace ℝ E] in
theorem FirstOrderEq.mass [Nonempty X] (h : FirstOrderEq S p f g) (d : ℕ) (hc : 0 < c)
    (hl : ∀ x ∈ S, ∀ y ∈ S, c*dist x y ≤ dist (f x) (f y)) (hb : 1 < b) :
    ∃ u ∈ 𝓝[S] p, ∀ s ⊆ u, MassRatio b (μHE[d] (f '' s)) (μHE[d] (g '' s)) := by
  obtain ⟨a,ha,he⟩ := choose_distortion hb d
  obtain ⟨u,hu,hd⟩ := h.distances hc hl ha
  have ha₀ := zero_le_one.trans ha.le
  refine ⟨u,hu,fun s hs => MassRatio.mono ?_ he⟩
  exact ⟨area_le_of_dist d ha₀ (fun x hx y hy => (hd _ (hs hx) _ (hs hy)).1),
    area_le_of_dist d ha₀ (fun x hx y hy => (hd _ (hs hx) _ (hs hy)).2)⟩

end SinkhornBoundary
