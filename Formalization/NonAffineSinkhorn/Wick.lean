module

public import Formalization.NonAffineSinkhorn.Gaussian

/-! Pairwise and finite-sum contraction of the full second interior jet. -/
@[expose] public noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def H (u x : E) : ℝ := Stream.wick ⟪u,u⟫ ⟪u,x⟫

/-- Polarization on the actual Gaussian directions. In particular a mixed
third chaos does not require a new type of stream. -/
theorem polarization (u v w x : E) :
    6 * (⟪u,x⟫ * ⟪v,x⟫ * ⟪w,x⟫ -
      (⟪u,v⟫ * ⟪w,x⟫ + ⟪v,w⟫ * ⟪u,x⟫ + ⟪u,w⟫ * ⟪v,x⟫) / 2) =
    H (u+v+w) x - H (u+v) x - H (v+w) x - H (u+w) x +
    H u x + H v x + H w x := by
  simp only [H, Stream.wick, inner_add_left, inner_add_right,
    real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]
  ring

def wickPair (u v x : E) := H u x * H v x * exp (-‖x‖^2)

/-- Contributions from `-J₂`, `-|k₂|²` in the midpoint chart, and the
projected skew gain `-W²/2`, before the Gaussian integration. -/
def pairJet (u v x : E) : ℝ :=
  ⟪u,v⟫^2 / 8 * mon u v 1 1 x - ⟪u,v⟫ / 16 * mon u v 2 2 x - wickPair u v x / 72

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projected_orthogonal (u v : E) :
    (∫ x, H u x * ⟪v,x⟫ * exp (-‖x‖^2)) = 0 := by
  have e : (fun x => H u x * ⟪v,x⟫ * exp (-‖x‖^2)) =
      fun x => mon u v 3 1 x - (3 * ⟪u,u⟫/2) * mon u v 1 1 x := by
    funext x
    unfold H Stream.wick mon
    ring
  rw [e, integral_sub (mon_int _ _ _ _) ((mon_int _ _ _ _).const_mul _), integral_const_mul]
  change moment u v 3 1 - _ * moment u v 1 1 = 0
  rw [m31, m11]
  ring

theorem wick_pair (u v : E) : Integrable (wickPair u v) ∧
    (∫ x, wickPair u v x) = (3/4) * ⟪u,v⟫^3 * mass E := by
  have e : wickPair u v = fun x =>
      mon u v 3 3 x - (3 * ⟪u,u⟫/2) * mon u v 1 3 x -
      (3 * ⟪v,v⟫/2) * mon u v 3 1 x + (9 * ⟪u,u⟫ * ⟪v,v⟫/4) * mon u v 1 1 x := by
    funext x
    unfold wickPair H Stream.wick mon
    ring
  have i := mon_int u v 3 3
  have j := (mon_int u v 1 3).const_mul (3 * ⟪u,u⟫ / 2)
  have k := (mon_int u v 3 1).const_mul (3 * ⟪v,v⟫ / 2)
  have l := (mon_int u v 1 1).const_mul (9 * ⟪u,u⟫ * ⟪v,v⟫ / 4)
  rw [e]
  refine ⟨((i.sub j).sub k).add l, ?_⟩
  erw [integral_add ((i.sub j).sub k) l, integral_sub (i.sub j) k, integral_sub i j,
    integral_const_mul, integral_const_mul, integral_const_mul]
  change moment u v 3 3 - _ * moment u v 1 3 - _ * moment u v 3 1 +
    _ * moment u v 1 1 = _
  rw [m33, m13, m31, m11]
  ring

theorem pair_jet (u v : E) : Integrable (pairJet u v) ∧
    (∫ x, pairJet u v x) =
      (⟪u,v⟫^3/48 - ⟪u,u⟫ * ⟪v,v⟫ * ⟪u,v⟫/64) * mass E := by
  have i := (mon_int u v 1 1).const_mul (⟪u,v⟫^2/8)
  have j := (mon_int u v 2 2).const_mul (⟪u,v⟫/16)
  have k := (wick_pair u v).1.div_const 72
  refine ⟨(i.sub j).sub k, ?_⟩
  unfold pairJet
  erw [integral_sub (i.sub j) k, integral_sub i j, integral_const_mul, integral_const_mul,
    integral_div, (wick_pair u v).2]
  change _ * moment u v 1 1 - _ * moment u v 2 2 - _ = _
  rw [m11, m22]
  ring

variable {ι : Type*} [Fintype ι]

/-- In a decomposition `A = ∑ cᵢ uᵢ^⊗3`, the squared Hilbert-Schmidt norm
and the squared norm of its single trace are these Gram sums. -/
def cubicSq (c : ι → ℝ) (u : ι → E) :=
  ∑ i, ∑ j, (c i * c j) * ⟪u i,u j⟫^3

def traceSq (c : ι → ℝ) (u : ι → E) :=
  ∑ i, ∑ j, (c i * c j) * (⟪u i,u i⟫ * ⟪u j,u j⟫ * ⟪u i,u j⟫)

def tensorJet (c : ι → ℝ) (u : ι → E) (x : E) :=
  ∑ i, ∑ j, (c i * c j) * pairJet (u i) (u j) x

def projected (c : ι → ℝ) (u : ι → E) (x : E) :=
  (∑ i, c i * H (u i) x)/6

theorem projected_integral (c : ι → ℝ) (u : ι → E) :
    (∫ x, (projected c u x)^2 * exp (-‖x‖^2)) = cubicSq c u / 48 * mass E := by
  have e (x : E) : projected c u x ^2 * exp (-‖x‖^2) =
      ∑ i, ∑ j, (c i * c j/36) * wickPair (u i) (u j) x := by
    unfold projected
    rw [div_pow, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold wickPair
    ring
  have hi (i j : ι) := (wick_pair (u i) (u j)).1.const_mul (c i * c j/36)
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [cubicSq, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (wick_pair _ _).2]
  ring

theorem tensor_integral (c : ι → ℝ) (u : ι → E) :
    (∫ x, tensorJet c u x) = (cubicSq c u / 48 - traceSq c u / 64) * mass E := by
  have hi (i j : ι) := (pair_jet (u i) (u j)).1.const_mul (c i * c j)
  unfold tensorJet cubicSq traceSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (pair_jet _ _).2]
  ring

theorem tensor_average (c : ι → ℝ) (u : ι → E) :
    (∫ x, tensorJet c u x) / mass E = cubicSq c u / 48 - traceSq c u / 64 := by
  rw [tensor_integral, mul_div_cancel_right₀]
  unfold mass
  positivity

end NonAffineSinkhorn.Gaussian
