module

public import Formalization.NonAffineSinkhorn.Tensor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Full symmetry of the cubic follows from the gradient hypothesis.
The determinant derivative and the quadratic displacement therefore
contract the same symmetric trilinear form. -/
@[expose] public noncomputable section
open Real Module Set Function Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E}

theorem Model.symmetric (s : Model E) (x u v : E) :
    ⟪fderiv ℝ s.T x u,v⟫ = ⟪fderiv ℝ s.T x v,u⟫ := by
  have e : fderiv ℝ s.φ = (InnerProductSpace.toDual ℝ E) ∘ s.T :=
    funext fun z => (s.gradient z).hasFDerivAt.fderiv
  have hd := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
    x (s.smooth.differentiable (by norm_num) x).hasFDerivAt
  have h : IsSymmSndFDerivAt ℝ s.φ x :=
    s.potential.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have h' := h u v
  rw [e] at h'
  erw [hd.fderiv] at h'
  exact h'

theorem Model.second_line (s : Model E) (x r v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ s.T (x+t • r) v)
      (fderiv ℝ (fderiv ℝ s.T) x r v) 0 := by
  have hT := s.smooth.fderiv_right (m := 1) (by norm_num)
  have h : HasDerivAt (fun t : ℝ => fderiv ℝ s.T (x+t • r))
      (fderiv ℝ (fderiv ℝ s.T) x r) 0 :=
    (hT.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt r
  simpa using h.clm_apply (hasDerivAt_const (0:ℝ) v)

theorem Model.second_symmetric (s : Model E) (x r u v : E) :
    ⟪fderiv ℝ (fderiv ℝ s.T) x r u,v⟫ = ⟪fderiv ℝ (fderiv ℝ s.T) x r v,u⟫ := by
  have h (a b : E) : HasDerivAt (fun t : ℝ => ⟪fderiv ℝ s.T (x+t • r) a,b⟫)
      ⟪fderiv ℝ (fderiv ℝ s.T) x r a,b⟫ 0 := by
    simpa using (s.second_line x r a).inner ℝ (hasDerivAt_const (0:ℝ) b)
  have he := h u v
  simp_rw [s.symmetric _ u v] at he
  exact he.unique (h v u)

namespace Frame
variable (p : Frame s)

def multilinear (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  (p.A x).toLinearEquiv.conj.toLinearMap.comp
    ((ContinuousLinearMap.coeLM ℝ).comp
      ((fderiv ℝ (p.L x) x).toLinearMap.comp (p.A x).symm.toLinearEquiv.toLinearMap))

theorem multilinear_apply (x v : E) : p.multilinear x v = p.tensor x v := rfl

theorem action (x r v : E) :
    p.tensor x (p.A x r) (p.A x v) = p.B x (fderiv ℝ (fderiv ℝ s.T) x r v) := by
  have hL : ContDiff ℝ 1 (p.L x) :=
    contDiff_const.clm_comp (s.smooth.fderiv_right (m := 1) (by norm_num))
  have hd : HasDerivAt (fun t : ℝ => p.L x (x+t • r)) (p.lin x r) 0 :=
    (hL.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt r
  have ha := hd.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [map_zero, add_zero] at ha
  have h := (p.A x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ ha
  have hb := (p.B x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (s.second_line x r v)
  have he : (fun t : ℝ => p.A x (p.L x (x+t • r) v)) =
      fun t => p.B x (fderiv ℝ s.T (x+t • r) v) :=
    funext fun _ => (p.A x).apply_symm_apply _
  rw [p.tensor_eval]
  exact h.unique (he.symm ▸ hb : HasDerivAt (fun t : ℝ => p.A x (p.L x (x+t • r) v))
    (p.B x (fderiv ℝ (fderiv ℝ s.T) x r v)) 0)

theorem swap (x u v : E) : p.tensor x u v = p.tensor x v u := by
  obtain ⟨a,rfl⟩ := (p.A x).surjective u
  obtain ⟨b,rfl⟩ := (p.A x).surjective v
  have h : IsSymmSndFDerivAt ℝ s.T x :=
    s.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [p.action, p.action, h a b]

theorem selfadjoint {x : E} (hx : x ∈ s.U) (r u v : E) :
    ⟪p.tensor x r u,v⟫ = ⟪p.tensor x r v,u⟫ := by
  obtain ⟨a,rfl⟩ := (p.A x).surjective u
  obtain ⟨b,rfl⟩ := (p.A x).surjective v
  obtain ⟨c,rfl⟩ := (p.A x).surjective r
  rw [p.action, p.action, real_inner_comm, p.pair _ hx,
    real_inner_comm (p.A x a), p.pair _ hx, real_inner_comm _ b, real_inner_comm _ a]
  exact s.second_symmetric x c a b

end Frame
end NonAffineSinkhorn
