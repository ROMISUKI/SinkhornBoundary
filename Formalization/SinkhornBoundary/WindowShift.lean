module

public import Formalization.SinkhornBoundary.CollarBounds

/-! ## Translation of the overlap of a domain with its translate -/

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] {U : Set E} {x y z v : E}
  {A L r R : ℝ} {w : E → ℝ}

def chordWindow (U : Set E) (z : E) := U ∩ (fun x => x+z) ⁻¹' U

theorem window_open (ho : IsOpen U) (z : E) : IsOpen (chordWindow U z) :=
  ho.inter (ho.preimage (continuous_id.add continuous_const))

theorem window_closure (hx : x ∈ closure (chordWindow U z)) :
    x ∈ closure U ∧ x+z ∈ closure U :=
  ⟨closure_mono inter_subset_left hx,
    (show MapsTo (fun t => t+z) (chordWindow U z) U from fun _ h => h.2).closure
      (continuous_id.add continuous_const) hx⟩

variable [InnerProductSpace ℝ E]

theorem window_loss (ho : IsOpen U) (hz : ‖z‖ ≤ R) (hx : x ∈ chordWindow U z)
    (hy : y ∉ chordWindow U z) (hd : dist x y ≤ R) : x ∈ U ∩ collar U (2*R) := by
  refine ⟨hx.1,show depth U x ≤ 2*R from ?_⟩
  by_contra! ht
  have hr := (norm_nonneg _).trans hz
  have hd' : dist x (y+z) ≤ 2*R := by
    apply (dist_triangle _ y _).trans
    rw [dist_comm (y+z) y |>.symm,dist_eq_norm (y+z),add_sub_cancel_left]
    linarith
  exact hy ⟨(depth_ball ho (hd.trans_lt (by linarith))).mp hx.1,
    (depth_ball ho (hd'.trans_lt ht)).mp hx.1⟩

variable [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

theorem window_int (hb : Bornology.IsBounded U) (z : E)
    (hw : ContinuousOn w (closure (chordWindow U z))) : IntegrableOn w (chordWindow U z) :=
  (hw.integrableOn_compact (hb.subset inter_subset_left).isCompact_closure).mono_set subset_closure

theorem Tube.window_shift (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ C ≥ 0, ∀ R : ℝ, 0 < R → ∀ z : E, ‖z‖ ≤ R → ∀ v : E, ‖v‖ ≤ R →
    ∀ A ≥ 0, ∀ L ≥ 0, ∀ w : E → ℝ, (∀ x ∈ closure U, |w x| ≤ A) →
      (∀ x ∈ closure U, ∀ y ∈ closure U, |w x-w y| ≤ L*dist x y) →
      (∫ x, |(chordWindow U z).indicator w x - (chordWindow U z).indicator w (x-v)|) ≤
        (L*volume.real U + C*A)*R := by
  obtain ⟨B,hB,hcol⟩ := q.collar_volume hb
  refine ⟨4*B,by positivity,fun R hr z hz v hv A hA L hL w h₀ h₁ => ?_⟩
  let S := U ∩ collar U (2*R)
  let W := chordWindow U z
  let f := U.indicator (fun _ => L*R)
  let g := S.indicator (fun _ => A)
  have hf : Integrable f := (integrableOn_const
    ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne).integrable_indicator
      q.opened.measurableSet
  have hm : MeasurableSet S := q.opened.measurableSet.inter (collar_closed _ _).measurableSet
  have hg : Integrable g := (integrableOn_const
    ((measure_mono (inter_subset_left.trans subset_closure)).trans_lt
      hb.isCompact_closure.measure_lt_top).ne).integrable_indicator hm
  have hn (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => hA) _
  have hn' (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => mul_nonneg hL hr.le) _
  have hi := hg.comp_sub_right v
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((hf.fun_add hg).fun_add hi) ?_).trans
  · rw [integral_add (hf.fun_add hg) hi,integral_add hf hg,integral_sub_right_eq_self g]
    unfold f g
    rw [integral_indicator q.opened.measurableSet,integral_indicator hm,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
    have he : volume.real S ≤ B*(2*R) := hcol _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right he hA]
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_abs]
  have hd : dist x (x-v) ≤ R := by rwa [dist_eq_norm,sub_sub_cancel]
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx]
    by_cases hy : x-v ∈ W
    · rw [indicator_of_mem hy]
      have he : f x = L*R := indicator_of_mem hx.1 _
      rw [he]
      exact ((h₁ _ (subset_closure hx.1) _ (subset_closure hy.1)).trans
        (mul_le_mul_of_nonneg_left hd hL)).trans (by linarith only [hn x,hn (x-v)])
    rw [indicator_of_notMem hy,sub_zero,show g x = A from
      indicator_of_mem (window_loss q.opened hz hx hy hd) _]
    exact (h₀ _ (subset_closure hx.1)).trans (by linarith only [hn' x,hn (x-v)])
  rw [indicator_of_notMem hx,zero_sub,abs_neg]
  by_cases hy : x-v ∈ W
  · have ht := window_loss q.opened hz hy hx ((dist_comm _ _).trans_le hd)
    rw [indicator_of_mem hy,show g (x-v) = A from indicator_of_mem ht _]
    exact (h₀ _ (subset_closure hy.1)).trans (le_add_of_nonneg_left (add_nonneg (hn' x) (hn x)))
  rw [indicator_of_notMem hy,abs_zero]
  exact add_nonneg (add_nonneg (hn' x) (hn x)) (hn _)

theorem shift_pair {D : E → ℝ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : ContinuousOn w (closure U)) (hD : ContinuousOn D (closure U))
    (hD' : ContinuousOn (fun x => D (x+v)) (closure U))
    (hd : ∀ x ∈ U, |D x| ≤ L ∧ |D (x+v)| ≤ L) :
    |∫ x in U, w x * (D x-D (x+v))| ≤ L * ∫ x, |U.indicator w x - U.indicator w (x-v)| := by
  have hi {f : E → ℝ} (hf : ContinuousOn f (closure U)) : IntegrableOn f U :=
    (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have ha := (hi hw).integrable_indicator ho.measurableSet
  have hi₁ : IntegrableOn (fun x => w x * D x) U := hi (hw.mul hD)
  have hi₂ : IntegrableOn (fun x => w x * D (x+v)) U := hi (hw.mul hD')
  have h₁ := hi₁.integrable_indicator ho.measurableSet
  have h₂ := hi₂.integrable_indicator ho.measurableSet
  let F := U.indicator (fun x => w x * D (x+v))
  simp_rw [mul_sub]
  rw [integral_sub hi₁ hi₂,← integral_indicator ho.measurableSet,
    ← integral_indicator ho.measurableSet,← integral_sub_right_eq_self F v,
    ← integral_sub h₁ (h₂.comp_sub_right v),← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((ha.sub (ha.comp_sub_right v)).abs.const_mul _)
  filter_upwards with x
  have he : F (x-v) = U.indicator w (x-v)*D x := by
    by_cases h : x-v ∈ U <;> simp [F,indicator,h]
  unfold F at he
  rw [Real.norm_eq_abs,he,show U.indicator (fun y => w y*D y) x = U.indicator w x * D x by
    by_cases h : x ∈ U <;> simp [indicator,h],← sub_mul,abs_mul,mul_comm]
  by_cases h : x ∈ U ∨ x-v ∈ U
  · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rcases h with h|h
    · exact (hd _ h).1
    simpa using (hd _ h).2
  push Not at h
  simp [indicator,h]

end SinkhornBoundary
