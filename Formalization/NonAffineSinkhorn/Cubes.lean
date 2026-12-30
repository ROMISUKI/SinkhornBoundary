module

public import Formalization.NonAffineSinkhorn.Wick
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! An explicit finite system of cubes for every symmetric cubic tensor.
The directions depend only on the orthonormal basis. -/
@[expose] public noncomputable section
open Real Module InnerProductSpace
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Cubes

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Tri (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E
abbrev Idx (ι : Type*) := ι × ι × ι × Fin 7

def direction (u v w : E) : Fin 7 → E := ![u+v+w, u+v, v+w, u+w, u, v, w]
def signs : Fin 7 → ℝ := ![1,-1,-1,-1,1,1,1]

theorem seven (u v w x : E) (a : ℝ) :
    (∑ i : Fin 7, (a * signs i / 6) * ⟪direction u v w i,x⟫^3) =
      ⟪u,x⟫ * (⟪v,x⟫ * (⟪w,x⟫ * a)) := by
  simp [Fin.sum_univ_succ, direction, signs, inner_add_left]
  ring

def diag (D : Tri E) (v : E) := ⟪D v v,v⟫
def symmetric (D : Tri E) := (∀ u v, D u v = D v u) ∧
  ∀ u v w, ⟪D u v,w⟫ = ⟪D u w,v⟫

theorem polar {D : Tri E} (h : symmetric D) (u v w : E) :
    6*⟪D u v,w⟫ =
      diag D (u+v+w) - diag D (u+v) - diag D (v+w) - diag D (u+w) +
        diag D u + diag D v + diag D w := by
  simp only [diag, map_add, LinearMap.add_apply, inner_add_left, inner_add_right]
  linear_combination
    2 * (h.2 u v w) + 2 * (h.2 v u w) +
    3 * (congrArg (fun a => inner ℝ a w) (h.1 u v)) +
    (congrArg (fun a => inner ℝ a v) (h.1 u w)) +
    (congrArg (fun a => inner ℝ a u) (h.1 v w))

variable [Fintype ι]

def dirs (b : OrthonormalBasis ι ℝ E) (i : Idx ι) :=
  direction (b i.1) (b i.2.1) (b i.2.2.1) i.2.2.2

def weights (b : OrthonormalBasis ι ℝ E) (D : Tri E) (i : Idx ι) :=
  ⟪D (b i.1) (b i.2.1), b i.2.2.1⟫ * signs i.2.2.2 / 6

theorem diagonal (b : OrthonormalBasis ι ℝ E) (D : Tri E) (x : E) :
    diag D x = ∑ i, weights b D i * ⟪dirs b i,x⟫^3 := by
  unfold diag
  simp only [Idx, Fintype.sum_prod_type, weights, dirs, seven]
  have e (u v w : E) : ⟪D u v,w⟫ = ∑ i, ⟪b i,u⟫ * ⟪D (b i) v,w⟫ := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_inner, real_inner_smul_left]
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  have f (u v : E) : ⟪D (b i) u,v⟫ = ∑ j, ⟪b j,u⟫ * ⟪D (b i) (b j),v⟫ := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have g (w : E) : ⟪w,x⟫ = ∑ k, ⟪b k,x⟫ * ⟪w,b k⟫ := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [inner_sum, real_inner_smul_right]
  rw [← Finset.mul_sum, ← Finset.mul_sum, g (D (b i) (b j))]

def op (a : ι → ℝ) (u : ι → E) (r : E) : E →ₗ[ℝ] E :=
  ∑ i, (a i * ⟪u i,r⟫) • (rankOne ℝ (u i) (u i)).toLinearMap

theorem op_eval (a : ι → ℝ) (u : ι → E) (r v : E) :
    op a u r v = ∑ i, (a i * ⟪u i,r⟫ * ⟪u i,v⟫) • u i := by
  simp only [op, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    rankOne_apply, smul_smul]

theorem expansion (b : OrthonormalBasis ι ℝ E) {D : Tri E} (hd : symmetric D) (r : E) :
    D r = op (weights b D) (dirs b) r := by
  ext v
  apply ext_inner_right ℝ
  intro w
  apply mul_left_cancel₀ (by norm_num : (6:ℝ) ≠ 0)
  rw [polar hd, op_eval]
  simp only [diagonal b, sum_inner, real_inner_smul_left, inner_add_right,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [FiniteDimensional ℝ E]

theorem op_trace (a : ι → ℝ) (u : ι → E) (r : E) :
    LinearMap.trace ℝ E (op a u r) = ∑ i, a i * ⟪u i,r⟫ * ⟪u i,u i⟫ := by
  simp only [op, map_sum, map_smul, trace_rankOne, smul_eq_mul]

theorem op_square (a : ι → ℝ) (u : ι → E) (r : E) :
    LinearMap.trace ℝ E (op a u r * op a u r) =
      ∑ i, ∑ j, (a i * a j) * (⟪u i,u j⟫^2 * ⟪u i,r⟫ * ⟪u j,r⟫) := by
  have e (x y : E) : (rankOne ℝ x x).toLinearMap * (rankOne ℝ y y).toLinearMap =
      ⟪x,y⟫ • (rankOne ℝ x y).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (rankOne_comp_rankOne (𝕜 := ℝ) x x y y)
  simp only [op, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e,
    map_sum, map_smul, smul_eq_mul, trace_rankOne]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u i) (u j)]
  ring

theorem projected (a : ι → ℝ) (u : ι → E) (r : E) :
    ⟪r,op a u r r⟫/6 - LinearMap.trace ℝ E (op a u r)/4 = Gaussian.projected a u r := by
  rw [op_trace, op_eval, real_inner_comm]
  simp only [Gaussian.projected, Gaussian.H, Stream.wick, sum_inner, real_inner_smul_left,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pure (a : ι → ℝ) (u : ι → E) (r : E) :
    (LinearMap.trace ℝ E (op a u r * op a u r) / 8 - ‖op a u r r‖^2 / 16) * exp (-‖r‖^2) =
      ∑ i, ∑ j, (a i*a j) * (⟪u i,u j⟫^2 / 8 * Gaussian.mon (u i) (u j) 1 1 r -
        ⟪u i,u j⟫ / 16 * Gaussian.mon (u i) (u j) 2 2 r) := by
  rw [op_square, op_eval, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_div,
    ← Finset.sum_sub_distrib, Finset.sum_mul, Gaussian.mon, pow_one]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (u i) (u j)]
  ring

end NonAffineSinkhorn.Cubes
