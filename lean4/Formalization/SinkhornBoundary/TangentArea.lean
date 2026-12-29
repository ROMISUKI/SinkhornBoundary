module

public import Formalization.SinkhornBoundary.SurfaceCoefficient
public import Mathlib.LinearAlgebra.Transvection.Basic

/-! ## Tangential Jacobian by extrusion through a unit distance

An orthogonal cylinder realizes Euclidean hypersurface measure as volume.
Extend the restriction of `A` to the tangent plane by sending the unit
normal to the new unit normal. One rank-one update gives its determinant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module Set Real
open scoped RealInnerProductSpace ENNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n m : E} {A : E →L[ℝ] E}

def insertNormal (n : E) (z : ℝ × E) := z.1 • n + z.2

def plane (n : E) := {x : E | ⟪n,x⟫ = 0}

theorem insertNormal_inj (hn : ‖n‖ = 1) :
    InjOn (insertNormal n) (univ ×ˢ plane n) := by
  have he (z : ℝ × E) (hz : z.2 ∈ plane n) : ⟪n,insertNormal n z⟫ = z.1 := by
    change ⟪n,z.2⟫ = 0 at hz
    rw [insertNormal,inner_add_right,real_inner_smul_right,hz,real_inner_self_eq_norm_sq,hn]
    ring
  intro z hz w hw h
  have ht := (he z hz.2).symm.trans ((congrArg (fun v => ⟪n,v⟫) h).trans (he w hw.2))
  rw [insertNormal,insertNormal,ht] at h
  exact Prod.ext ht (add_left_cancel h)

variable [FiniteDimensional ℝ E]

theorem plane_dim (hn : ‖n‖ = 1) : finrank ℝ (ℝ ∙ n)ᗮ = surfaceDim E := by
  have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))] at h
  unfold surfaceDim
  omega

theorem PositiveMap.normal_extension (p : PositiveMap A) (hn : ‖n‖ = 1)
    (hm : m = ‖A.inverse n‖⁻¹ • A.inverse n) :
    ‖m‖ = 1 ∧ MapsTo A (plane n) (plane m) ∧
      ∃ L : E →ₗ[ℝ] E, L.det = A.det * ‖A.inverse n‖ ∧
        ∀ t : ℝ, ∀ x ∈ plane n, L (t • n+x) = t • m+A x := by
  have hb : 0 < ‖A.inverse n‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact (norm_ne_zero_iff.mp (hn ▸ one_ne_zero)) (by
      rw [← p.invertible.self_apply_inverse n,h,map_zero])
  have h₁ : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  have h₂ : ⟪n,A.inverse m⟫ = ‖A.inverse n‖ := by
    rw [← p.inverse.inner,hm,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  let R := LinearMap.transvection (innerSL ℝ n).toLinearMap (A.inverse m-n)
  refine ⟨?_,?_,A.toLinearMap.comp R,?_,?_⟩
  · rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne']
  · intro x hx
    change ⟪m,A x⟫ = 0
    rw [hm,real_inner_smul_left,← p.inner,p.invertible.self_apply_inverse,
      show ⟪n,x⟫ = 0 from hx,mul_zero]
  · rw [LinearMap.det_comp,LinearMap.transvection.det]
    change A.det * (1 + ⟪n,A.inverse m-n⟫) = _
    rw [inner_sub_right,h₂,h₁]; ring
  intro t x hx
  change A (t • n+x+⟪n,t • n+x⟫ • (A.inverse m-n)) = _
  rw [inner_add_right,real_inner_smul_right,h₁,show ⟪n,x⟫ = 0 from hx,mul_one,add_zero,
    show t • n+x+t • (A.inverse m-n) = t • A.inverse m+x by module,
    map_add,map_smul,p.invertible.self_apply_inverse]

variable [MeasurableSpace E] [BorelSpace E]

theorem normal_product (hn : ‖n‖ = 1) :
    MeasurePreserving (fun z : ℝ × (ℝ ∙ n)ᗮ => z.1 • n + (z.2:E))
      (volume.prod volume) volume ∧
    MeasurableEmbedding (fun z : ℝ × (ℝ ∙ n)ᗮ => z.1 • n + (z.2:E)) := by
  let K := ℝ ∙ n
  let e : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton n hn
  let g := Prod.map e (id : Kᗮ → Kᗮ)
  have hg : MeasurePreserving g (volume.prod volume) (volume.prod volume) :=
    e.measurePreserving.prod (MeasurePreserving.id _)
  have hge : MeasurableEmbedding g :=
    e.toMeasurableEquiv.measurableEmbedding.prodMap MeasurableEmbedding.id
  let a := K.orthogonalDecomposition.symm
  exact ⟨a.measurePreserving.comp ((WithLp.volume_preserving_toLp K Kᗮ).comp hg),
    a.toMeasurableEquiv.measurableEmbedding.comp
      ((MeasurableEquiv.toLp 2 (K × Kᗮ)).measurableEmbedding.comp hge)⟩

theorem cylinder_volume (hn : ‖n‖ = 1) {S : Set E} (hs : S ⊆ plane n) :
    volume (insertNormal n '' (Icc 0 1 ×ˢ S)) = μHE[surfaceDim E] S := by
  let P := (ℝ ∙ n)ᗮ
  let D := (Subtype.val : P → E) ⁻¹' S
  have he : (Subtype.val : P → E) '' D = S := by
    apply Subset.antisymm (image_preimage_subset _ _)
    exact fun x hx => ⟨⟨x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hs hx)⟩,hx,rfl⟩
  have hi : Isometry (Subtype.val : P → E) := fun _ _ => rfl
  have ha : μHE[surfaceDim E] S = volume D := by
    conv_lhs => rw [← he,hi.euclideanHausdorffMeasure_image,← plane_dim hn,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  let F := fun z : ℝ × P => z.1 • n + (z.2:E)
  have hf : insertNormal n '' (Icc 0 1 ×ˢ S) = F '' (Icc 0 1 ×ˢ D) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      obtain ⟨y,hy,rfl⟩ : x ∈ (Subtype.val : P → E) '' D := by rw [he]; exact hx
      exact ⟨(t,y),⟨ht,hy⟩,rfl⟩
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨(t,x),⟨ht,hx⟩,rfl⟩
  obtain ⟨hp,hi'⟩ := normal_product hn
  rw [ha,hf,← hp.measure_preimage_emb hi',Set.preimage_image_eq _ hi'.injective,
    Measure.prod_prod,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul]

theorem PositiveMap.tangent_area (p : PositiveMap A) (hn : ‖n‖ = 1)
    {S : Set E} (hs : S ⊆ plane n) :
    μHE[surfaceDim E] (A '' S) =
      ENNReal.ofReal (A.det * ‖A.inverse n‖) * μHE[surfaceDim E] S := by
  let m := ‖A.inverse n‖⁻¹ • A.inverse n
  obtain ⟨hm,ha,L,hd,hl⟩ := p.normal_extension hn (m := m) rfl
  have he : insertNormal m '' (Icc 0 1 ×ˢ (A '' S)) =
      L '' (insertNormal n '' (Icc 0 1 ×ˢ S)) := by
    rw [image_image]
    apply Subset.antisymm
    · rintro _ ⟨⟨t,y⟩,⟨ht,x,hx,rfl⟩,rfl⟩
      exact ⟨(t,x),⟨ht,hx⟩,hl _ _ (hs hx)⟩
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨(t,A x),⟨ht,mem_image_of_mem A hx⟩,(hl _ _ (hs hx)).symm⟩
  rw [← cylinder_volume hm ((ha.mono_left hs).image_subset),he,
    Measure.addHaar_image_linearMap,hd,abs_of_nonneg (mul_nonneg p.det_pos.le (norm_nonneg _)),
    cylinder_volume hn hs]

end SinkhornBoundary
