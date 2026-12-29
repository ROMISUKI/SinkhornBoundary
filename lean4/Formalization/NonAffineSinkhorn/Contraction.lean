module

public import Formalization.NonAffineSinkhorn.Cubes

/-! Contract a general symmetric trilinear form against the true Gaussian
measure. Both squared contractions are sums of squares in any orthonormal basis. -/
@[expose] public noncomputable section
open Real Module Set Function Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Cubes
open Gaussian
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ]

def normSq (b : OrthonormalBasis ι ℝ E) (D : Tri E) :=
  ∑ i, ∑ j, ‖D (b i) (b j)‖^2
def traceNormSq (b : OrthonormalBasis ι ℝ E) (D : Tri E) :=
  ∑ i, (LinearMap.trace ℝ E (D (b i)))^2

theorem swap_sum (f : ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contract (b : OrthonormalBasis ι ℝ E) (x y : E) (c : ℝ) :
    (∑ i, c * (⟪x,b i⟫ * ⟪y,b i⟫)) = c * ⟪x,y⟫ := by
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) y]

variable [FiniteDimensional ℝ E]

theorem norm_eq (b : OrthonormalBasis ι ℝ E) {D : Tri E} (hd : symmetric D) :
    normSq b D = cubicSq (weights b D) (dirs b) := by
  have eq (r : E) : (∑ j, ‖D r (b j)‖^2) = LinearMap.trace ℝ E (D r * D r) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_apply_eq_comp, real_inner_comm, hd.2, real_inner_self_eq_norm_sq]
  unfold normSq
  simp_rw [eq, expansion b hd, op_square]
  rw [swap_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let u := dirs b
  let a := weights b D
  refine Eq.trans ?_ ((contract b (u i) (u j) (a i * a j * ⟪u i,u j⟫^2)).trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    unfold u a
    ring
  · unfold u a
    ring

theorem trace_eq (b : OrthonormalBasis ι ℝ E) {D : Tri E} (hd : symmetric D) :
    traceNormSq b D = traceSq (weights b D) (dirs b) := by
  unfold traceNormSq
  simp_rw [expansion b hd, op_trace, sq, Finset.sum_mul, Finset.mul_sum]
  rw [swap_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let u := dirs b
  let a := weights b D
  refine Eq.trans ?_ ((contract b (u i) (u j) (a i * a j * (⟪u i,u i⟫*⟪u j,u j⟫))).trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    unfold u a
    ring
  · unfold u a
    ring

def evenPart (D : Tri E) (r : E) :=
  (LinearMap.trace ℝ E (D r * D r) / 8 - ‖D r r‖^2 / 16) * exp (-‖r‖^2)
def oddPart (D : Tri E) (r : E) :=
  (⟪r,D r r⟫/6 - LinearMap.trace ℝ E (D r)/4)^2 * exp (-‖r‖^2)

variable [MeasurableSpace E] [BorelSpace E]

theorem odd_integral (b : OrthonormalBasis ι ℝ E) {D : Tri E} (hd : symmetric D) :
    (∫ r, oddPart D r) = normSq b D / 48 * mass E := by
  unfold oddPart
  simp_rw [expansion b hd, projected, norm_eq b hd]
  exact projected_integral _ _

theorem even_integral (b : OrthonormalBasis ι ℝ E) {D : Tri E} (hd : symmetric D) :
    (∫ r, evenPart D r) = (normSq b D / 32 - traceNormSq b D / 64) * mass E := by
  let c := weights b D
  let u := dirs b
  let F (i j : Idx ι) (r : E) := ⟪u i,u j⟫^2 / 8 * mon (u i) (u j) 1 1 r -
    ⟪u i,u j⟫ / 16 * mon (u i) (u j) 2 2 r
  have hi (i j : Idx ι) : Integrable (F i j) :=
    ((mon_int _ _ _ _).const_mul _).sub ((mon_int _ _ _ _).const_mul _)
  have he (i j : Idx ι) : (∫ r, F i j r) =
      (⟪u i,u j⟫^3/32 - ⟪u i,u i⟫ * ⟪u j,u j⟫ * ⟪u i,u j⟫/64) * mass E := by
    unfold F
    erw [integral_sub ((mon_int _ _ _ _).const_mul _) ((mon_int _ _ _ _).const_mul _),
      integral_const_mul, integral_const_mul]
    change _ * moment (u i) (u j) 1 1 - _ * moment (u i) (u j) 2 2 = _
    rw [m11, m22]
    ring
  have h (r : E) : evenPart D r = ∑ i, ∑ j, c i * c j * F i j r := by
    unfold evenPart
    rw [expansion b hd]
    exact pure _ _ _
  simp_rw [h, norm_eq b hd, trace_eq b hd]
  have hj (i j : Idx ι) := (hi i j).const_mul (c i*c j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hj i j))]
  simp_rw [cubicSq, traceSq, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hj i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, he]
  unfold c u
  ring

end NonAffineSinkhorn.Cubes
