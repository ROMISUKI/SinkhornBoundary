module

public import Formalization.NonAffineSinkhorn.Symmetry
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Construct a continuous positive square root in a real Euclidean space.
The nearest-point retraction extends the frame outside the compact convex support. -/
@[expose] public noncomputable section
open Module Set Function
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem retract_convex {K : Set E} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) : ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ K) ∧ ∀ x ∈ K, r x = x := by
  choose r hr hd using exists_norm_eq_iInf_of_complete_convex hne hc hv
  have hp (x : E) := (norm_eq_iInf_iff_real_inner_le_zero hv (hr x)).mp (hd x)
  refine ⟨r, ?_, hr, ?_⟩
  · apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]
    have h₁ := hp x _ (hr y)
    have h₂ := hp y _ (hr x)
    have he : ‖r x - r y‖^2 ≤ ⟪x-y,r x-r y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      rw [← neg_sub (r x) (r y), inner_neg_right] at h₁
      simp only [inner_sub_left] at h₁ h₂ ⊢
      linarith
    nlinarith [he.trans (real_inner_le_norm _ _), norm_nonneg (x-y)]
  · intro x hx
    have h := hp x x hx
    rw [real_inner_self_eq_norm_sq] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))).symm

variable [FiniteDimensional ℝ E]

namespace Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

def repr : (E →L[ℝ] E) ≃ₗ[ℝ] Matrix ι ι ℝ :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).symm.trans
    (LinearMap.toMatrix b.toBasis b.toBasis)

theorem repr_nonneg (D : E →L[ℝ] E) :
    0 ≤ repr b D ↔ D.IsPositive :=
  Matrix.nonneg_iff_posSemidef.trans (LinearMap.posSemidef_toMatrix_iff b)

theorem repr_mul (D F : E →L[ℝ] E) : repr b (D * F) = repr b D * repr b F :=
  LinearMap.toMatrix_mul _ _ _

def root (D : E →L[ℝ] E) := (repr b).symm (CFC.sqrt (repr b D))

theorem root_pos (D : E →L[ℝ] E) : (root b D).IsPositive := by
  rw [← repr_nonneg b, root, LinearEquiv.apply_symm_apply]
  exact CFC.sqrt_nonneg _

theorem root_square {D : E →L[ℝ] E} (h : D.IsPositive) :
    root b D * root b D = D := by
  apply (repr b).injective
  rw [repr_mul, root, LinearEquiv.apply_symm_apply]
  exact CFC.sqrt_mul_sqrt_self _ ((repr_nonneg b D).mpr h)

theorem root_cont {F : E → E →L[ℝ] E} (hc : Continuous F) (hp : ∀ x, (F x).IsPositive) :
    Continuous (fun x => root b (F x)) :=
  (repr b).symm.toContinuousLinearEquiv.continuous.comp
    (CFC.continuousOn_sqrt.comp_continuous ((repr b).toContinuousLinearEquiv.continuous.comp hc)
      fun x => (repr_nonneg b _).mpr (hp x))

theorem inv_cont {A : E → E ≃L[ℝ] E}
    (hc : Continuous (fun x => (A x).toContinuousLinearMap)) :
    Continuous (fun x => (A x).symm.toContinuousLinearMap) := by
  let u (x : E) : (E →L[ℝ] E)ˣ :=
    ⟨(A x).toContinuousLinearMap, (A x).symm.toContinuousLinearMap,
      by ext y; exact (A x).apply_symm_apply y, by ext y; exact (A x).symm_apply_apply y⟩
  have he (x : E) : (A x).symm.toContinuousLinearMap = Ring.inverse (u x).val :=
    (Ring.inverse_unit (u x)).symm
  simp_rw [he]
  exact continuous_iff_continuousAt.mpr fun x =>
    (NormedRing.inverse_continuousAt (u x)).tendsto.comp (hc.tendsto x)

end Root

namespace Model
open Root Local
variable (s : Model E)

theorem positive_M {x : E} (hx : x ∈ s.U) : (s.M x).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro u v
    have he := s.symmetric x u v
    rw [(s.deriv x hx).fderiv, real_inner_comm u] at he
    exact he
  · intro v
    rw [real_inner_comm]
    exact (mul_nonneg s.cpos.le (sq_nonneg _)).trans (s.elliptic x hx v)

theorem has_frame : Nonempty (Frame s) := by
  rcases s.U.eq_empty_or_nonempty with h|hne
  · exact ⟨⟨fun _ => .refl ℝ E, fun _ => .refl ℝ E, continuous_const, continuous_const,
      continuous_const, by simp [h], by simp [h], by simp [h]⟩⟩
  obtain ⟨r,hc,hr,hi⟩ := retract_convex hne s.compact.isComplete s.convex
  let b := stdOrthonormalBasis ℝ E
  let D (x : E) := root b (s.M (r x))
  have hd : Continuous D := root_cont b
    (s.lipM.continuousOn.comp_continuous hc hr) (fun x => s.positive_M (hr x))
  have hs (x : E) : D x * D x = s.M (r x) := root_square b (s.positive_M (hr x))
  have hn (x : E) : (D x).det ≠ 0 := by
    intro hz
    have hp := s.dp _ (hr x)
    have e : (s.M (r x)).det = (D x).det * (D x).det := by
      rw [← hs x]
      exact LinearMap.det_comp _ _
    rw [s.det _ (hr x), e, hz, zero_mul, abs_zero, Real.sqrt_zero] at hp
    exact lt_irrefl _ hp
  let A (x : E) := (D x).toContinuousLinearEquivOfDetNeZero (hn x)
  have ha : Continuous (fun x => (A x).toContinuousLinearMap) := by simpa [A] using hd
  have hb := inv_cont ha
  refine ⟨⟨A,fun x => (A x).symm,ha,hb,hb,?_,?_,?_⟩⟩
  · intro x _ u v
    have hp : (A x).toContinuousLinearMap.IsPositive := root_pos b _
    exact (hp.inner_left_eq_inner_right u ((A x).symm v)).trans
      (congrArg (inner ℝ u) ((A x).apply_symm_apply v))
  · intro x hx v
    have e : A x (A x v) = s.M x v := by
      change (D x * D x) v = _
      rw [hs, hi _ hx]
    rw [← e, ContinuousLinearEquiv.symm_apply_apply]
  · intro x _
    unfold jac
    rw [← abs_mul]
    exact (congrArg abs (A x).toLinearEquiv.det_mul_det_symm).trans abs_one

def frame : Frame s := s.has_frame.some
end Model
end NonAffineSinkhorn
