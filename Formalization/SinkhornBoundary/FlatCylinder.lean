module

public import Formalization.SinkhornBoundary.BoundaryChange
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! ## Volume of a locally projected boundary strip, by its normal slices -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n p : E} {U : Set E} {s : Set (ℝ × E)} {b : ℝ}

def flatCylinder (n : E) (z : ℝ × E) := tangentPart n z.2 - z.1 • n

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flatCylinder_cont (n : E) : Continuous (flatCylinder n) := by
  unfold flatCylinder tangentPart; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem flatCylinder_inj (hn : ‖n‖ = 1) {u : Set E} (h : InjOn (tangentPart n) u)
    (hs : ∀ z ∈ s, z.2 ∈ u) : InjOn (flatCylinder n) s := by
  have he (z : ℝ × E) : ⟪n,flatCylinder n z⟫ = -z.1 := by
    rw [flatCylinder,inner_sub_right,show ⟪n,tangentPart n z.2⟫ = 0 from tangentPart_mem hn _,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    ring
  intro x hx y hy heq
  have ht : x.1 = y.1 :=
    neg_injective ((he x).symm.trans ((congrArg (fun w => ⟪n,w⟫) heq).trans (he y)))
  rw [flatCylinder,flatCylinder,ht] at heq
  exact Prod.ext ht (h (hs _ hx) (hs _ hy) (sub_left_inj.mp heq))

theorem flatCylinder_measure (hn : ‖n‖ = 1) (hs : MeasurableSet s)
    (hi : InjOn (flatCylinder n) s) :
    volume (flatCylinder n '' s) =
      ∫⁻ t : ℝ, μHE[surfaceDim E] (tangentPart n '' (Prod.mk t ⁻¹' s)) ∂volume := by
  have hm : ‖-n‖ = 1 := by rw [norm_neg,hn]
  let P := (ℝ ∙ -n)ᗮ
  let F := fun z : ℝ × P => z.1 • (-n) + (z.2:E)
  let D := F ⁻¹' (flatCylinder n '' s)
  obtain ⟨hf,he⟩ := normal_product hm
  have hd : MeasurableSet D :=
    hf.measurable (hs.image_of_continuousOn_injOn (flatCylinder_cont n).continuousOn hi)
  rw [← hf.measure_preimage_emb he,Measure.prod_apply hd]
  apply lintegral_congr
  intro t
  have h₁ (x : E) : tangentPart n x ∈ P := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_neg_left,
      show ⟪n,tangentPart n x⟫ = 0 from tangentPart_mem hn x,neg_zero]
  have h₂ : (Subtype.val : P → E) '' (Prod.mk t ⁻¹' D) =
      tangentPart n '' (Prod.mk t ⁻¹' s) := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      change F (t,y) ∈ flatCylinder n '' s at hy
      obtain ⟨⟨r,x⟩,hx,heq⟩ := hy
      have hg : insertNormal (-n) (r,tangentPart n x) = insertNormal (-n) (t,(y:E)) := by
        rw [show insertNormal (-n) (r,tangentPart n x) = flatCylinder n (r,x) by
          simp only [insertNormal,flatCylinder,smul_neg]; abel,heq]
        rfl
      have hh := insertNormal_inj hm
        (show (r,tangentPart n x) ∈ univ ×ˢ plane (-n) from
          ⟨trivial,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h₁ x)⟩)
        (show (t,(y:E)) ∈ univ ×ˢ plane (-n) from
          ⟨trivial,Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩) hg
      obtain ⟨rfl,h⟩ := Prod.mk.inj hh
      exact ⟨x,hx,h⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨_,h₁ x⟩,⟨(t,x),hx,?_⟩,rfl⟩
    simp only [flatCylinder,F,smul_neg]; abel
  have hval : Isometry (Subtype.val : P → E) := fun _ _ => rfl
  rw [← h₂,hval.euclideanHausdorffMeasure_image,← plane_dim hm,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

theorem MassRatio.integrate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ≥0∞} (h : ∀ x, MassRatio b (f x) (g x)) :
    MassRatio b (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) := by
  rw [MassRatio,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono fun x => (h x).1,lintegral_mono fun x => (h x).2⟩

theorem boundary_cylinder (ho : IsOpen U) (hd : RegularBoundary U)
    (hb : Bornology.IsBounded U) (hp : p ∈ frontier U) (h : 1 < b) :
    ∃ u ∈ 𝓝[frontier U] p, ∀ s : Set (ℝ × E), (∀ z ∈ s, z.2 ∈ u) → MeasurableSet s →
      MassRatio b (volume (flatCylinder (outwardNormal U p) '' s))
        (volume.prod (surfaceMeasure U) s) := by
  let := surface_finite ho hb hd
  have hn := (regular_normal ho hd hp).unit
  have he := boundary_first_order ho hd hp
  obtain ⟨u,hu,hm⟩ := he.mass (surfaceDim E) zero_lt_one (by simp) h
  obtain ⟨v,hv,hl⟩ := he.distances zero_lt_one (by simp) h
  have hi : InjOn (tangentPart (outwardNormal U p)) v := by
    intro x hx y hy heq
    have h₀ := (hl x hx y hy).1
    rw [heq,dist_self,mul_zero] at h₀
    exact dist_le_zero.mp h₀
  refine ⟨_,inter_mem (inter_mem hu hv) self_mem_nhdsWithin,fun s hs hs' => ?_⟩
  rw [flatCylinder_measure hn hs' (flatCylinder_inj hn hi (fun z hz => (hs _ hz).1.2)),
    Measure.prod_apply hs']
  apply MassRatio.integrate
  intro t
  have h₁ : Prod.mk t ⁻¹' s ⊆ u := fun x hx => (hs (t,x) hx).1.1
  have h₂ : Prod.mk t ⁻¹' s ⊆ frontier U := fun x hx => (hs (t,x) hx).2
  rw [surfaceMeasure_eq,Measure.restrict_apply' isClosed_frontier.measurableSet,
    inter_eq_left.mpr h₂]
  have h₃ := (hm _ h₁).symm
  rwa [image_id] at h₃

end SinkhornBoundary
