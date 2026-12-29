module

public import Formalization.SinkhornBoundary.ChordEnergy
public import Formalization.SinkhornBoundary.WindowShift
public import Formalization.SinkhornBoundary.LayerMoments

/-! ## Averaged chord defect under merely Lipschitz regularity -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set E}
  {z x u : E} {F w : E → ℝ} {t R A L N c h r : ℝ}
  {k : ℕ} {K : ℝ≥0} {T : E → E} {M : E → E →L[ℝ] E}

def oppositeIncrement (F : E → ℝ) (z : E) (t : ℝ) (x : E) :=
  (F (x+t • z) - F x) - (F (x+z)-F (x+(1-t) • z))

theorem opposite_cont (hc : ContinuousOn F (convexHull ℝ (closure U))) (z : E) :
    ContinuousOn (fun p : E × ℝ => oppositeIncrement F z p.2 p.1)
      (closure (chordWindow U z) ×ˢ seg 1) := by
  have hm (x) (hx : x ∈ closure (chordWindow U z)) (t) (ht : t ∈ seg 1) :=
    chord_mem_hull (window_closure hx).1 (window_closure hx).2 ht
  have he (t : ℝ) (ht : t ∈ seg 1) : 1-t ∈ seg 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  let S := closure (chordWindow U z) ×ˢ seg 1
  unfold oppositeIncrement
  have h₁ : ContinuousOn (fun p : E × ℝ => F (p.1+p.2 • z)) S :=
    hc.comp (f := fun p : E × ℝ => p.1+p.2 • z) (by fun_prop) (fun p hp => hm _ hp.1 _ hp.2)
  have h₂ : ContinuousOn (fun p : E × ℝ => F p.1) S :=
    hc.comp continuousOn_fst (fun p hp => subset_convexHull ℝ _ (window_closure hp.1).1)
  have h₃ : ContinuousOn (fun p : E × ℝ => F (p.1+z)) S :=
    hc.comp (f := fun p : E × ℝ => p.1+z) (by fun_prop)
      (fun p hp => subset_convexHull ℝ _ (window_closure hp.1).2)
  have h₄ : ContinuousOn (fun p : E × ℝ => F (p.1+(1-p.2) • z)) S :=
    hc.comp (f := fun p : E × ℝ => p.1+(1-p.2) • z)
      (by fun_prop) (fun p hp => hm _ hp.1 _ (he _ hp.2))
  exact (h₁.sub h₂).sub (h₃.sub h₄)

theorem opposite_mean (hc : ContinuousOn F (convexHull ℝ (closure U)))
    (hx : x ∈ closure U) (hy : x+z ∈ closure U) :
    (∫ t, oppositeIncrement F z t x ∂dx 1) =
    2*((∫ t, F (x+t • z) ∂dx 1)-(F x + F (x+z))/2) := by
  have h₁ : Integrable (fun t => F (x+t • z)) (dx 1) :=
    (hc.comp (f := fun t : ℝ => x+t • z) (by fun_prop)
      (fun _ ht => chord_mem_hull hx hy ht)).integrableOn_Icc
  have h₂ : Integrable (fun t => F (x+(1-t) • z)) (dx 1) :=
    (hc.comp (f := fun t : ℝ => x+(1-t) • z) (by fun_prop)
      (fun t (ht : t ∈ seg 1) => chord_mem_hull hx hy
        ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)).integrableOn_Icc
  have ha : Integrable (fun t => F (x+t • z)-F x) (dx 1) := h₁.sub (integrable_const _)
  have hb : Integrable (fun t => F (x+z)-F (x+(1-t) • z)) (dx 1) := (integrable_const _).sub h₂
  unfold oppositeIncrement
  rw [integral_sub ha hb,
    integral_sub h₁ (integrable_const _),integral_sub (integrable_const _) h₂,unit_average,unit_average,
    seg_reflect zero_le_one (fun t => F (x+t • z))]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem opposite_shift (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : ContinuousOn w (closure U)) (hc : ContinuousOn F (convexHull ℝ (closure U)))
    (hn : 0 ≤ N) (hl : ∀ x ∈ convexHull ℝ (closure U), ∀ y ∈ convexHull ℝ (closure U),
      |F y-F x| ≤ N*dist y x) (ht : t ∈ seg 1) (hz : ‖z‖ ≤ R) :
    |∫ x in chordWindow U z, w x * oppositeIncrement F z t x| ≤ N*R *
      ∫ x, |(chordWindow U z).indicator w x - (chordWindow U z).indicator w (x-(1-t) • z)| := by
  let D := fun x => F (x+t • z)-F x
  have he (x : E) : x+(1-t) • z+t • z = x+z := by module
  have hp (x : E) : oppositeIncrement F z t x = D x-D (x+(1-t) • z) := by
    unfold D oppositeIncrement
    rw [he]
  have ht' : 1-t ∈ seg 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hm (x) (hx : x ∈ closure (chordWindow U z)) (a) (ha : a ∈ seg 1) :=
    chord_mem_hull (window_closure hx).1 (window_closure hx).2 ha
  have h₁ : ContinuousOn D (closure (chordWindow U z)) :=
    (hc.comp (f := fun x => x+t • z) (by fun_prop) (fun x hx => hm x hx _ ht)).sub
      (hc.mono (fun x hx => subset_convexHull ℝ _ (window_closure hx).1))
  have h₂ : ContinuousOn (fun x => D (x+(1-t) • z)) (closure (chordWindow U z)) := by
    simp only [D,he]
    exact (hc.comp (f := fun x => x+z) (by fun_prop)
      (fun x hx => subset_convexHull ℝ _ (window_closure hx).2)).sub
      (hc.comp (f := fun x => x+(1-t) • z) (by fun_prop) (fun x hx => hm x hx _ ht'))
  simp_rw [hp]
  apply shift_pair (window_open ho _) (hb.subset inter_subset_left)
    (hw.mono (closure_mono inter_subset_left)) h₁ h₂
  intro x hx
  have hd (a : E) := mul_le_mul_of_nonneg_left ((chord_dist a z ht).trans hz) hn
  have hx' := subset_closure hx
  refine ⟨(hl _ (subset_convexHull ℝ _ (window_closure hx').1) _ (hm x hx' _ ht)).trans (hd _),?_⟩
  have hm' : x+(1-t) • z+t • z ∈ convexHull ℝ (closure U) := by
    rw [he]
    exact subset_convexHull ℝ _ (window_closure hx').2
  exact (hl _ (hm x hx' _ ht') _ hm').trans (hd _)

theorem Tube.chord_cancellation (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ C ≥ 0, ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ ≤ R →
    ∀ (A L N : ℝ), 0 ≤ A → 0 ≤ L → 0 ≤ N → ∀ w F : E → ℝ,
      ContinuousOn w (closure U) → (∀ x ∈ closure U, |w x| ≤ A) →
      (∀ x ∈ closure U, ∀ y ∈ closure U, |w x-w y| ≤ L*dist x y) →
      ContinuousOn F (convexHull ℝ (closure U)) →
      (∀ x ∈ convexHull ℝ (closure U), ∀ y ∈ convexHull ℝ (closure U),
        |F y-F x| ≤ N*dist y x) →
      |∫ x in chordWindow U z, w x * ((∫ t, F (x+t • z) ∂dx 1) - (F x + F (x+z))/2)| ≤
        N*(L*volume.real U + C*A)*R^2/2 := by
  obtain ⟨C,hC,hs⟩ := q.window_shift hb
  refine ⟨C,hC,fun R hr z hz A L N hA hL hn w F hw ha hl hc hf => ?_⟩
  let W := chordWindow U z
  let G := fun (x : E) (t : ℝ) => w x * oppositeIncrement F z t x
  have hi : Integrable (Function.uncurry G) ((volume.restrict W).prod (dx 1)) := by
    rw [dx,Measure.prod_restrict]
    have hw' : ContinuousOn (fun p : E × ℝ => w p.1) (closure W ×ˢ seg 1) :=
      hw.comp continuousOn_fst (fun _ h => (window_closure h.1).1)
    have hg : ContinuousOn (Function.uncurry G) (closure W ×ˢ seg 1) :=
      hw'.mul (opposite_cont hc z)
    exact (hg.integrableOn_compact
      ((hb.subset inter_subset_left).isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Subset.rfl)
  have h₁ (t) (ht : t ∈ seg 1) :
      |∫ x in W, G x t| ≤ N*R*((L*volume.real U + C*A)*R) := by
    have hv : ‖(1-t) • z‖ ≤ R := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans hz
    exact (opposite_shift q.opened hb hw hc hn hf ht hz).trans
      (mul_le_mul_of_nonneg_left (hs R hr _ hz _ hv A hA L hL w ha hl) (by positivity))
  have h₂ : |∫ x in W, ∫ t, G x t ∂dx 1| ≤ N*R*((L*volume.real U + C*A)*R) := by
    rw [integral_integral_swap hi,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (integrable_const _) ?_).trans_eq (unit_average _)
    exact (ae_restrict_mem measurableSet_Icc).mono h₁
  have he : (∫ x in W, ∫ t, G x t ∂dx 1) =
      2 * ∫ x in W, w x * ((∫ t, F (x+t • z) ∂dx 1) - (F x + F (x+z))/2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (window_open q.opened z).measurableSet
    intro x hx
    simp only [G,integral_const_mul,opposite_mean hc (subset_closure hx.1) (subset_closure hx.2)]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  unfold W at h₂
  linarith only [h₂]

end SinkhornBoundary
