module
public import Formalization.SinkhornBoundary.Supplement.CollarTaylor
public import Formalization.SinkhornBoundary.TangentArea

/-! A local change of variables which straightens whole normal columns.
Its strict derivative at the centre is the identity. The same map acts on
the base of each column, so its two Lipschitz estimates control both the
ambient volume and the Hausdorff measure of the base. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric Module
open scoped RealInnerProductSpace ENNReal NNReal
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U A : Set E} {p n : E} {k : ℕ} {r b : ℝ} {K : ℝ≥0}

def rectify (U : Set E) (p x : E) :=
  let n := outwardNormal U p
  x - p + depth U x • (direction U x - n) - ⟪n,foot U x-p⟫ • n

variable [FiniteDimensional ℝ E]

theorem rectify_front (p : E) {q : E} (hq : q ∈ frontier U) :
    rectify U p q = q - p - ⟪outwardNormal U p,q-p⟫ • outwardNormal U p := by
  simp [rectify,depth_zero hq,foot_eq hq]

namespace Tube
variable (u : Tube k U r)
include u

theorem rectify_deriv (hp : p ∈ frontier U) :
    HasStrictFDerivAt (rectify U p) (ContinuousLinearMap.id ℝ E) p := by
  let n := outwardNormal U p
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt u.order
  have hf := (u.proj p (u.near hp)).hasStrictFDerivAt_fderiv hk
  have hg := (u.normal p (u.near hp)).hasStrictFDerivAt_fderiv hk
  have hd := (u.smooth p (u.near hp)).hasStrictFDerivAt_fderiv (by simp)
  have hh := (innerSL ℝ n).hasStrictFDerivAt.comp p (hf.sub_const p)
  have he := (((hasStrictFDerivAt_id (𝕜 := ℝ) p).sub_const p).add
    (hd.smul (hg.sub_const n))).sub (hh.smul_const n)
  convert he using 1
  · rfl
  ext v
  have hv := foot_perp u.opened u.regular u.ne hf.hasFDerivAt.differentiableAt v
  rw [direction_frontier hp] at hv
  simp [depth_zero hp,direction_frontier hp,n,hv]

theorem rectify_plane (hp : p ∈ frontier U) (ha : A ⊆ frontier U) :
    rectify U p '' A ⊆ plane (-outwardNormal U p) := by
  rintro _ ⟨q,hq,rfl⟩
  change ⟪-outwardNormal U p,rectify U p q⟫ = 0
  rw [rectify_front p (ha hq),inner_neg_left,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,(regular_normal u.opened u.regular hp).unit,one_pow,
    mul_one,sub_self,neg_zero]

theorem rectify_column (p : E) (ha : A ⊆ frontier U) (hb : b < r) :
    rectify U p '' column U A (Ioo 0 b) =
    insertNormal (-outwardNormal U p) '' (Ioo 0 b ×ˢ (rectify U p '' A)) := by
  have he (x : E) :
      rectify U p x = insertNormal (-outwardNormal U p) (depth U x,rectify U p (foot U x)) := by
    have h : foot U x - depth U x • outwardNormal U (foot U x) = x :=
      recover u.opened u.regular u.ne x
    rw [rectify_front p (nearest u.ne x).1]
    simp only [rectify,insertNormal,direction,Function.comp_apply,smul_sub,smul_neg]
    conv_lhs => lhs; lhs; lhs; rw [← h]
    abel
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,ht⟩,rfl⟩
    exact ⟨(depth U x,rectify U p (foot U x)),⟨ht,mem_image_of_mem _ hx⟩, (he x).symm⟩
  rintro _ ⟨⟨t,_⟩,⟨ht,q,hq,rfl⟩,rfl⟩
  obtain ⟨hf,hd⟩ := u.inverse _ (ha hq) t (by rw [abs_of_pos ht.1]; exact ht.2.trans hb)
  exact ⟨along U q t,⟨show foot U (along U q t) ∈ A by rwa [hf],
    show depth U (along U q t) ∈ Ioo 0 b by rwa [hd]⟩,by rw [he,hf,hd]⟩

end Tube

variable [MeasurableSpace E] [BorelSpace E]

theorem extrude (hn : ‖n‖ = 1) (ha : A ⊆ plane n) (I : Set ℝ) :
    volume (insertNormal n '' (I ×ˢ A)) = μHE[surfaceDim E] A * volume I := by
  let P := (ℝ ∙ n)ᗮ
  let D := (Subtype.val : P → E) ⁻¹' A
  have he : (Subtype.val : P → E) '' D = A := by
    apply Subset.antisymm (image_preimage_subset _ _)
    exact fun x hx ↦ ⟨⟨x,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ha hx)⟩,hx,rfl⟩
  have hi : Isometry (Subtype.val : P → E) := fun _ _ ↦ rfl
  have hv : μHE[surfaceDim E] A = volume D := by
    conv_lhs => rw [← he,hi.euclideanHausdorffMeasure_image,← plane_dim hn,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  let F := fun z : ℝ × P ↦ z.1 • n + (z.2:E)
  have hf : insertNormal n '' (I ×ˢ A) = F '' (I ×ˢ D) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      obtain ⟨y,hy,rfl⟩ : x ∈ (Subtype.val : P → E) '' D := by rw [he]; exact hx
      exact ⟨(t,y),⟨ht,hy⟩,rfl⟩
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨(t,x),⟨ht,hx⟩,rfl⟩
  obtain ⟨hp,hi'⟩ := normal_product hn
  rw [hv,hf,← hp.measure_preimage_emb hi',Set.preimage_image_eq _ hi'.injective,
    Measure.prod_prod,mul_comm]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem hausdorff_lip {F : E → E} (h : LipschitzOnWith K F A) (d : ℕ) :
    μHE[d] (F '' A) ≤ (K:ℝ≥0∞)^d * μHE[d] A := by
  have he := h.hausdorffMeasure_image_le (by positivity : 0 ≤ (d:ℝ))
  rw [ENNReal.rpow_natCast] at he
  rw [Measure.euclideanHausdorffMeasure_def,smul_apply,smul_apply,
    ENNReal.smul_def,ENNReal.smul_def,smul_eq_mul,smul_eq_mul,mul_left_comm ((K:ℝ≥0∞)^d)]
  gcongr

theorem near_identity {F : E → E} (hf : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ E) p)
    (hK : 1 < K) :
    ∃ S ∈ 𝓝 p, ∀ A ⊆ S, ∀ d : ℕ,
      μHE[d] (F '' A) ≤ (K:ℝ≥0∞)^d * μHE[d] A ∧
      μHE[d] A ≤ (K:ℝ≥0∞)^d * μHE[d] (F '' A) := by
  have he : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) p := hf
  let G := he.localInverse F (ContinuousLinearEquiv.refl ℝ E) p
  have hg : HasStrictFDerivAt G (ContinuousLinearMap.id ℝ E) (F p) := he.to_localInverse
  have hk : ‖ContinuousLinearMap.id ℝ E‖₊ < K :=
    lt_of_le_of_lt (show ‖ContinuousLinearMap.id ℝ E‖₊ ≤ 1 from ContinuousLinearMap.norm_id_le) hK
  obtain ⟨S,hS,h₁⟩ := hf.exists_lipschitzOnWith_of_nnNorm_lt K hk
  obtain ⟨T,hT,h₂⟩ := hg.exists_lipschitzOnWith_of_nnNorm_lt K hk
  have hi : ∀ᶠ x in 𝓝 p, G (F x) = x := he.eventually_left_inverse
  refine ⟨S ∩ F ⁻¹' T ∩ {x | G (F x) = x},
    inter_mem (inter_mem hS (hf.continuousAt.preimage_mem_nhds hT)) hi,fun A ha d ↦
    ⟨hausdorff_lip (h₁.mono (fun _ hx ↦ (ha hx).1.1)) _,?_⟩⟩
  have ht : F '' A ⊆ T := image_subset_iff.mpr fun _ hx ↦ (ha hx).1.2
  have hl : LeftInvOn G F A := fun _ hx ↦ (ha hx).2
  exact (congrArg (μHE[d] : Measure E) hl.image_image.symm).trans_le
    (hausdorff_lip (h₂.mono ht) d)

end SinkhornBoundary.Collar
