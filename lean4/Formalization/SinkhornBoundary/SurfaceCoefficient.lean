module

public import Formalization.SinkhornBoundary.Normal
public import Formalization.SinkhornBoundary.FlatWall
public import Formalization.SinkhornBoundary.Moments
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! ## Nonnegativity and exact cancellation of the surface coefficient -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E →L[ℝ] E} {n : E} {U : Set E} {f Φ : E → ℝ}
  {M : E → E →L[ℝ] E} {T : E → E} {c L B : ℝ}

def normalDefect (A : E →L[ℝ] E) (n : E) := 1 + ‖A.inverse n‖ - 2*normalScale A n

variable [FiniteDimensional ℝ E]

theorem PositiveMap.normal_defect (ha : PositiveMap A) (hn : ‖n‖ = 1) :
    normalDefect A n = (1-normalScale A n)^2 + (‖A.inverse n‖ - ⟪n,A.inverse n⟫) ∧
    0 ≤ normalDefect A n ∧ (normalDefect A n = 0 ↔ A n = n) := by
  have h₀ : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have hq : 0 < ⟪n,A.inverse n⟫ := by rw [real_inner_comm]; exact ha.inverse.pos n h₀
  have hs : normalScale A n ^ 2 = ⟪n,A.inverse n⟫ := sq_sqrt hq.le
  have hb := real_inner_le_norm n (A.inverse n)
  rw [hn,one_mul] at hb
  have he : normalDefect A n = (1-normalScale A n)^2 + (‖A.inverse n‖ - ⟪n,A.inverse n⟫) := by
    unfold normalDefect
    linarith only [hs]
  refine ⟨he,he.symm ▸ add_nonneg (sq_nonneg _) (sub_nonneg.mpr hb),?_⟩
  constructor
  · intro hz
    have h₁ : (1-normalScale A n)^2 = 0 := by
      linarith only [hz,he,hb,sq_nonneg (1-normalScale A n)]
    have h₂ := (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)).symm
    rw [h₂] at he hs
    have h₃ : ‖A.inverse n‖ = 1 := by linarith only [hz,he,hs]
    have hi : n = A.inverse n := by
      by_contra h
      exact (inner_lt_one_iff_real_of_norm_eq_one hn h₃).mpr h |>.not_ge (by linarith only [hs])
    exact (congrArg A hi).trans (ha.invertible.self_apply_inverse _)
  · intro h
    have hi : A.inverse n = n := by
      exact (congrArg A.inverse h.symm).trans (ha.invertible.inverse_apply_self n)
    rw [normalDefect,normalScale,hi,hn,real_inner_self_eq_norm_sq,hn,one_pow,sqrt_one]
    norm_num

theorem inverse_continuousOn (hm : ContinuousOn M U) (hp : ∀ x ∈ U, PositiveMap (M x)) :
    ContinuousOn (fun x => (M x).inverse) U := by
  intro x hx
  have h := (hp x hx).invertible.contDiffAt_map_inverse (n := 1)
  exact h.continuousAt.comp_continuousWithinAt (hm x hx)

variable [MeasurableSpace E] [BorelSpace E]

theorem surface_integrable (hf : DomainDensity U f) (hd : RegularBoundary U)
    {g : E → ℝ} (hg : ContinuousOn g (frontier U)) : Integrable g (surfaceMeasure U) := by
  let := surface_finite hf.opened hf.bounded hd
  have hk := hf.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hi : IntegrableOn g (frontier U) (surfaceMeasure U) := hg.integrableOn_compact hk
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (surface_ae U)] at hi

theorem surface_zero_iff (hf : DomainDensity U f) (hd : RegularBoundary U)
    {g : E → ℝ} (hg : ContinuousOn g (frontier U)) (hn : ∀ x ∈ frontier U, 0 ≤ g x) :
    (∫ x, g x ∂surfaceMeasure U) = 0 ↔ ∀ x ∈ frontier U, g x = 0 := by
  have hae : 0 ≤ᵐ[surfaceMeasure U] g := (surface_ae U).mono hn
  rw [integral_eq_zero_iff_of_nonneg_ae hae (surface_integrable hf hd hg)]
  refine ⟨fun he x hx => ?_,fun he => (surface_ae U).mono he⟩
  by_contra hne
  have hu : g ⁻¹' {z | z ≠ 0} ∈ 𝓝[frontier U] x :=
    (hg x hx).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne)
  obtain ⟨s,hs,hx',hsub⟩ := mem_nhdsWithin.mp hu
  have hz : ∀ᵐ y ∂surfaceMeasure U, y ∉ s := by
    filter_upwards [he,surface_ae U] with y hy hy'
    exact fun hys => (hsub ⟨hys,hy'⟩ : g y ≠ 0) hy
  exact (surface_open_pos hf.opened hd hx hs hx').ne' (by simpa [ae_iff] using hz)

def surfaceCoefficient (U : Set E) (f : E → ℝ) (M : E → E →L[ℝ] E) :=
  -C * ∫ x, f x * normalDefect (M x) (outwardNormal U x) ∂surfaceMeasure U

theorem surface_cancellation (hf : DomainDensity U f) (hd : RegularBoundary U)
    (hm : ContinuousOn M (closure U)) (hp : ∀ x ∈ closure U, PositiveMap (M x)) :
    (∀ x ∈ frontier U, 0 ≤ f x * normalDefect (M x) (outwardNormal U x)) ∧
    surfaceCoefficient U f M ≤ 0 ∧
    (surfaceCoefficient U f M = 0 ↔ ∀ x ∈ frontier U, M x (outwardNormal U x) = outwardNormal U x) := by
  let d := fun x => f x * normalDefect (M x) (outwardNormal U x)
  have h₁ := (normal_smooth hf.opened hd).continuousOn
  have h₂ := ((inverse_continuousOn hm hp).mono frontier_subset_closure).clm_apply h₁
  have hc : ContinuousOn d (frontier U) :=
    (hf.cont.mono frontier_subset_closure).mul ((continuousOn_const.add h₂.norm).sub
      (continuousOn_const.mul (h₁.inner h₂).sqrt))
  have he (x) (hx : x ∈ frontier U) := (hp x hx.1).normal_defect (regular_normal hf.opened hd hx).unit
  have hn : ∀ x ∈ frontier U, 0 ≤ d x :=
    fun x hx => mul_nonneg (hf.pos _ hx.1).le (he x hx).2.1
  have hC : 0 < C := lt_trans (by positivity) strict_constants.1
  refine ⟨hn,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
    (integral_nonneg_of_ae ((surface_ae U).mono hn)),?_⟩
  change -C * (∫ x, d x ∂surfaceMeasure U) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (neg_ne_zero.mpr hC.ne'),surface_zero_iff hf hd hc hn]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  unfold d
  rw [mul_eq_zero,or_iff_right (hf.pos _ hx.1).ne',(he x hx).2.2]

theorem GradientMap.surface_cancellation (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hd : RegularBoundary U) :
    (∀ x ∈ frontier U, 0 ≤ f x * normalDefect (M x) (outwardNormal U x)) ∧
    surfaceCoefficient U f M ≤ 0 ∧
    (surfaceCoefficient U f M = 0 ↔ ∀ x ∈ frontier U, M x (outwardNormal U x) = outwardNormal U x) :=
  SinkhornBoundary.surface_cancellation hf hd p.jac_cont (p.positive hf.opened hf.ne)

end SinkhornBoundary
