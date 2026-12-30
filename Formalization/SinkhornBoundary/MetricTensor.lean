module

public import Formalization.SinkhornBoundary.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! ## The boundary metric and its positive square root -/

@[expose] public section
noncomputable section

open Set Real Module InnerProductSpace
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}
  {A R : E →L[ℝ] E}

structure PositiveMap (A : E →L[ℝ] E) : Prop where
  symm : A.toLinearMap.IsSymmetric
  pos : ∀ v ≠ 0, 0 < ⟪A v,v⟫

theorem GradientMap.positive (p : GradientMap U Φ T M c L B) (ho : IsOpen U)
    (hn : U.Nonempty) (x : E) (hx : x ∈ closure U) : PositiveMap (M x) := by
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hne : (interior (closure U)).Nonempty :=
    hn.mono (interior_maximal subset_closure ho)
  have h₁ (y : E) (hy : y ∈ interior (closure U)) : HasFDerivAt Φ ((J ∘ T) y) y :=
    (p.grad y (interior_subset hy)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hy)
  have h₂ : HasFDerivWithinAt (J ∘ T) (J.comp (M x)) (interior (closure U)) x :=
    J.hasFDerivAt.comp_hasFDerivWithinAt x ((p.jac _ hx).mono interior_subset)
  refine ⟨fun v w => ?_,fun v hv => (mul_pos p.cpos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    (p.ell x hx v).1⟩
  have hs := p.convex.closure.second_derivative_within_at_symmetric hne h₁ hx h₂ v w
  exact hs.trans (real_inner_comm _ _)

namespace PositiveMap

variable (p : PositiveMap A)
include p

theorem injective : Function.Injective A := by
  intro x y h
  by_contra hne
  have := p.pos (x-y) (sub_ne_zero.mpr hne)
  simp [map_sub,h] at this

theorem inner (v w : E) : ⟪A v,w⟫ = ⟪v,A w⟫ := p.symm _ _

variable [FiniteDimensional ℝ E]

theorem invertible : A.IsInvertible := by
  have h : Function.Bijective A.toLinearMap :=
    ⟨p.injective,LinearMap.injective_iff_surjective.mp p.injective⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap h).toContinuousLinearEquiv,rfl⟩

theorem det_pos : 0 < A.det := elliptic_det p.pos

theorem inverse : PositiveMap A.inverse := by
  have hi := p.invertible
  constructor
  · intro x y
    have h := p.inner (A.inverse x) (A.inverse y)
    rw [hi.self_apply_inverse,hi.self_apply_inverse] at h
    exact h.symm
  · intro x hx
    have he : A.inverse x ≠ 0 := by
      intro h
      exact hx (by rw [← hi.self_apply_inverse x,h,map_zero])
    have h := p.pos _ he
    rwa [hi.self_apply_inverse,real_inner_comm] at h

theorem root : ∃ R : E →L[ℝ] E, PositiveMap R ∧ R.comp R = A := by
  let b := p.symm.eigenvectorBasis rfl
  let d := p.symm.eigenvalues rfl
  have he (i) : A (b i) = d i • b i := p.symm.apply_eigenvectorBasis rfl i
  have hd (i) : 0 < d i := by
    have hv := p.pos (b i) (b.orthonormal.ne_zero i)
    rwa [he,real_inner_smul_left,b.inner_eq_one,mul_one] at hv
  let R : E →L[ℝ] E := ∑ i, √(d i) • rankOne ℝ (b i) (b i)
  have hr (v : E) : R v = ∑ i, (√(d i) * ⟪b i,v⟫) • b i := by
    simp only [R,sum_apply,smul_apply,rankOne_apply,smul_smul]
  have hrb (i) : R (b i) = √(d i) • b i := by
    rw [hr,Finset.sum_eq_single i]
    · rw [b.inner_eq_one,mul_one]
    · intro j _ hj
      rw [b.inner_eq_zero hj,mul_zero,zero_smul]
    · simp
  have hs : R.comp R = A := by
    suffices (R.comp R).toLinearMap = A.toLinearMap from
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun this v
    apply b.toBasis.ext
    intro i
    change R (R (b i)) = A (b i)
    rw [hrb,map_smul,hrb,smul_smul,mul_self_sqrt (hd i).le,he]
  refine ⟨R,⟨?_,?_⟩,hs⟩
  · intro x y
    change ⟪R x,y⟫ = ⟪x,R y⟫
    rw [hr,hr,sum_inner,inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (b i)]
    ring
  · intro x hx
    have hn : ∃ i, ⟪b i,x⟫ ≠ 0 := by
      by_contra! h
      apply hx
      simpa only [OrthonormalBasis.repr_apply_apply,h,zero_smul,Finset.sum_const_zero] using
        (b.sum_repr x).symm
    obtain ⟨i,hi⟩ := hn
    rw [hr,sum_inner]
    simp only [real_inner_smul_left,mul_assoc,← sq]
    exact Finset.sum_pos' (fun _ _ => mul_nonneg (sqrt_nonneg _) (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (sqrt_pos.mpr (hd i)) (sq_pos_of_ne_zero hi)⟩

omit [FiniteDimensional ℝ E] in
theorem square_form (v : E) : ⟪(A.comp A) v,v⟫ = ‖A v‖^2 := by
  rw [ContinuousLinearMap.comp_apply,p.inner,real_inner_self_eq_norm_sq]

theorem inverse_length (v : E) : ⟪v,(A.comp A).inverse v⟫ = ‖A.inverse v‖^2 := by
  rw [p.invertible.inverse_comp_apply_of_left,← p.inverse.inner,real_inner_self_eq_norm_sq]

theorem square_det : √((A.comp A).det) = A.det := by
  change √(LinearMap.det (A.toLinearMap.comp A.toLinearMap)) = _
  rw [LinearMap.det_comp,← sq,sqrt_sq p.det_pos.le]

end PositiveMap

end SinkhornBoundary
