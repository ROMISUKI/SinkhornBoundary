module
public import Formalization.SinkhornBoundary.Supplement.Rectify
public import Formalization.SinkhornBoundary.Supplement.SurfaceChange

/-! Identification with Euclidean Hausdorff measure in all dimensions.
We compare measures on arbitrary Borel subsets of small boundary patches,
combine the two inequalities by compactness, and send the Lipschitz
constant of the straightening maps to one. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric Module
open scoped ENNReal NNReal
namespace SinkhornBoundary.Collar

private def Ratio (K a b : ℝ≥0∞) := a ≤ K*b ∧ b ≤ K*a
namespace Ratio
variable {K L a b c d : ℝ≥0∞}

private theorem symm (h : Ratio K a b) : Ratio K b a := ⟨h.2,h.1⟩

private theorem join (h : Ratio K a b) (h' : Ratio L b c) : Ratio (K*L) a c := by
  constructor
  · rw [mul_assoc]
    exact h.1.trans (by gcongr; exact h'.1)
  rw [mul_comm K,mul_assoc]
  exact h'.2.trans (by gcongr; exact h.2)

private theorem add (h : Ratio K a b) (h' : Ratio K c d) : Ratio K (a+c) (b+d) := by
  unfold Ratio
  rw [mul_add,mul_add]
  exact ⟨add_le_add h.1 h'.1,add_le_add h.2 h'.2⟩

private theorem cancel (hc : c ≠ 0) (hc' : c ≠ ∞) (h : Ratio K (a*c) (b*c)) :
    Ratio K a b := by
  unfold Ratio at h
  rwa [← mul_assoc,← mul_assoc,ENNReal.mul_le_mul_iff_left hc hc',
    ENNReal.mul_le_mul_iff_left hc hc'] at h

private theorem exact_of_pow (d : ℕ) (h : ∀ K : ℝ≥0, 1 < K → Ratio ((K:ℝ≥0∞)^d) a b) :
    a = b := by
  have ht : Tendsto (fun K : ℝ≥0 ↦ (K:ℝ≥0∞)^d) (𝓝[>] 1) (𝓝 1) := by
    simpa [Function.comp_def] using (((ENNReal.continuous_pow d).comp ENNReal.continuous_coe).tendsto
      (1:ℝ≥0)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have hm (z : ℝ≥0∞) : Tendsto (fun K : ℝ≥0 ↦ (K:ℝ≥0∞)^d*z) (𝓝[>] 1) (𝓝 z) := by
    simpa using ENNReal.Tendsto.mul_const (b := z) ht (Or.inl one_ne_zero)
  apply le_antisymm
  · apply ge_of_tendsto (hm b)
    filter_upwards [self_mem_nhdsWithin] with K hk using (h K hk).1
  apply ge_of_tendsto (hm a)
  filter_upwards [self_mem_nhdsWithin] with K hk using (h K hk).2

private theorem glue {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {S : Set X} (hc : IsCompact S) (μ ν : Measure X)
    (h : ∀ x ∈ S, ∃ W ∈ 𝓝[S] x, MeasurableSet W ∧ ∀ A ⊆ W, MeasurableSet A → Ratio K (μ A) (ν A))
    {A : Set X} (ha : A ⊆ S) (hm : MeasurableSet A) : Ratio K (μ A) (ν A) := by
  let P (T : Set X) := ∃ W, T ⊆ W ∧ MeasurableSet W ∧
    ∀ B ⊆ W, MeasurableSet B → Ratio K (μ B) (ν B)
  suffices P S by
    obtain ⟨W,hw,_,hW⟩ := this
    exact hW A (ha.trans hw) hm
  apply hc.induction_on (p := P)
  · refine ⟨∅,Subset.rfl,MeasurableSet.empty,fun B hb _ ↦ ?_⟩
    simp [Ratio,subset_empty_iff.mp hb]
  · rintro s t hst ⟨W,hw,hm',hW⟩
    exact ⟨W,hst.trans hw,hm',hW⟩
  · rintro s t ⟨V,hv,mv,hV⟩ ⟨W,hw,mw,hW⟩
    refine ⟨V ∪ W,union_subset_union hv hw,mv.union mw,fun B hb mb ↦ ?_⟩
    have hsub : B \ V ⊆ W := fun _ hx ↦ (hb hx.1).resolve_left hx.2
    rw [← measure_inter_add_sdiff B mv,← measure_inter_add_sdiff (μ := ν) B mv]
    exact (hV _ inter_subset_right (mb.inter mv)).add (hW _ hsub (mb.diff mv))
  intro x hx
  obtain ⟨W,hw,hm',hW⟩ := h x hx
  exact ⟨W,hw,W,Subset.rfl,hm',hW⟩
end Ratio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U A : Set E} {p : E} {k : ℕ} {r b : ℝ} {K : ℝ≥0}

private theorem weight_ratio (ha : MeasurableSet A)
    (hw : ∀ x ∈ A, weight U x ≤ K ∧ 1 ≤ (K:ℝ)*weight U x) :
    Ratio K (flatVolume U A) (volume A) := by
  rw [flatVolume,withDensity_apply']
  constructor
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' ha
    intro x hx
    exact (ENNReal.ofReal_le_ofReal (hw x hx).1).trans_eq ENNReal.ofReal_coe_nnreal
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top,← setLIntegral_one A]
  apply setLIntegral_mono' ha
  intro x hx
  simpa only [ENNReal.ofReal_one,ENNReal.ofReal_mul K.coe_nonneg,ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal (hw x hx).2

namespace Tube
variable (u : Tube k U r)
include u

private theorem patch_ratio (hp : p ∈ frontier U) (hK : 1 < K) :
    ∃ W ∈ 𝓝[frontier U] p, MeasurableSet W ∧ ∀ A ⊆ W, MeasurableSet A →
      Ratio ((K:ℝ≥0∞)^(1+finrank ℝ E+surfaceDim E)) (area U A) (μHE[surfaceDim E] A) := by
  obtain ⟨S,hS,hF⟩ := near_identity (u.rectify_deriv hp) hK
  have hk : (1:ℝ) < K := hK
  have he : weight U p = 1 := by simp [weight,foot_eq hp,depth_zero hp]
  have hc := u.weight_cont (u.near hp)
  have hw : ∀ᶠ x in 𝓝 p, weight U x ≤ K ∧ 1 ≤ (K:ℝ)*weight U x := by
    filter_upwards [hc.eventually (gt_mem_nhds (he.trans_lt hk)),
      (continuousAt_const (y := (K:ℝ)) |>.mul hc).eventually
        (lt_mem_nhds (by rwa [he,mul_one] : 1 < (K:ℝ)*weight U p))] with x hx hy
    exact ⟨le_of_lt hx,le_of_lt hy⟩
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hw)
  let I := Ioo (0:ℝ) (min a r / 2)
  have hb := half_pos (lt_min ha u.pos)
  have hr := (half_lt_self (lt_min ha u.pos)).trans_le (min_le_right _ _)
  refine ⟨ball p (a/2) ∩ frontier U,inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds p (half_pos ha))) self_mem_nhdsWithin,
    measurableSet_ball.inter isClosed_frontier.measurableSet,fun A hA hma ↦ ?_⟩
  have h₁ : A ⊆ frontier U := hA.trans inter_subset_right
  have h₂ : A ⊆ S := fun x hx ↦ (hs (ball_subset_ball (half_le_self ha.le) (hA hx).1)).1
  have h₃ : column U A I ⊆ ball p a := by
    intro x hx
    have ht : depth U x ∈ I := hx.2
    have hh : dist x (foot U x) < a/2 := by
      rw [(nearest u.ne x).2,abs_of_pos ht.1]
      exact ht.2.trans_le (by gcongr; exact min_le_left _ _)
    exact mem_ball.mpr ((dist_triangle x (foot U x) p).trans_lt
      ((add_lt_add hh (mem_ball.mp (hA hx.1).1)).trans_eq (add_halves a)))
  have h₄ := weight_ratio (U := U)
    (u.column_meas hma measurableSet_Ioo (inner_subset u.pos hr.le))
    (K := K) (fun _ hx ↦ (hs (h₃ hx)).2)
  have h₅ := hF _ (show column U A I ⊆ S from fun _ hx ↦ (hs (h₃ hx)).1) (finrank ℝ E)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    u.rectify_column p h₁ hr,extrude ((norm_neg _).trans (regular_normal u.opened u.regular hp).unit)
      (u.rectify_plane hp h₁)] at h₅
  rw [u.flat_column hma measurableSet_Ioo (inner_subset u.pos hr.le)] at h₄
  have h₆ : Ratio ((K:ℝ≥0∞)^(finrank ℝ E)) (μHE[surfaceDim E] (rectify U p '' A) * volume I)
      (volume (column U A I)) := h₅
  have h₇ : Ratio ((K:ℝ≥0∞)^(surfaceDim E)) (μHE[surfaceDim E] (rectify U p '' A))
      (μHE[surfaceDim E] A) := hF A h₂ _
  have h₈ := (h₄.join h₆.symm).cancel (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne'
    (by simp)
  rw [pow_add,pow_add,pow_one]
  exact h₈.join h₇

theorem area_eq : area U = surfaceMeasure U := by
  rw [surfaceMeasure_eq,← Measure.restrict_eq_self_of_ae_mem u.area_ae]
  ext A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  apply Ratio.exact_of_pow (1+finrank ℝ E+surfaceDim E)
  intro K hK
  exact Ratio.glue u.compact (area U) μHE[surfaceDim E] (fun _ hp ↦ u.patch_ratio hp hK)
    inter_subset_right (hA.inter isClosed_frontier.measurableSet)

theorem coefficient_eq (f : E → ℝ) (M : E → E →L[ℝ] E) :
    coefficient U f M = surfaceCoefficient U f M := by
  rw [coefficient,surfaceCoefficient,u.area_eq]

theorem surface_minkowski {f : E → ℝ} (hf : ContinuousOn f (closure U)) :
    Tendsto (fun b ↦ (∫ x in {x ∈ U | infDist x Uᶜ < b}, f x)/b) (𝓝[>] 0)
      (𝓝 (∫ p, f p ∂surfaceMeasure U)) := by
  rw [← u.area_eq]
  exact u.minkowski hf

end Tube

theorem target_surface_measure [Nontrivial E] {V : Set E} {f g Φ : E → ℝ}
    {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}
    (m : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hw : RegularBoundary V) (hv : T '' U = V)
    (hp : (law volume U f).map T = law volume V g) :
    (∫ y, g y ∂surfaceMeasure V) =
      ∫ x, f x * ‖(M x).inverse (outwardNormal U x)‖ ∂surfaceMeasure U := by
  obtain ⟨_,u⟩ := regular_tube hf.opened hf.bounded hf.ne hu
  obtain ⟨_,w⟩ := regular_tube hg.opened hg.bounded hg.ne hw
  rw [← u.area_eq,← w.area_eq]
  exact target_surface m hf hg hu hw hv hp

end SinkhornBoundary.Collar
