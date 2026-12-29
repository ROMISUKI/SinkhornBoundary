module

public import Formalization.NonAffineSinkhorn.RowMoments

/-! Integration of a general quadratic height over a Gaussian plane.
We trace on the ambient basis after orthogonal projection; this also
works when the tangent space is zero-dimensional. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Slice
open Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Quad (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def tangent (n : E) : E →ₗ[ℝ] E where
  toFun x := x - ⟪n,x⟫ • n
  map_add' := by intro x y; rw [inner_add_right,add_smul]; abel
  map_smul' := by intro c x; rw [real_inner_smul_right,mul_smul,RingHom.id_apply,smul_sub]

def projectedForm (n : E) (D : Quad E) : Quad E :=
  LinearMap.mk₂ ℝ (fun x y => D (tangent n x) (tangent n y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def polynomial (n : E) (D : Quad E) (L : E →ₗ[ℝ] ℝ) (s : ℝ) (x : E) :=
  D x x + L x * (s-⟪n,x⟫)

variable [FiniteDimensional ℝ E]

def tangentTrace (n : E) (D : Quad E) :=
  ∑ i, projectedForm n D (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)

variable [MeasurableSpace E] [BorelSpace E]

theorem quadratic_average {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (D : Quad E) :
    Integrable (fun x => D x x * weight x) ∧
    (∫ x, D x x * weight x) = (∑ i, D (b i) (b i))/2 * mass E := by
  classical
  have he (x : E) : D x x * weight x =
      ∑ i, ∑ j, D (b i) (b j) * mon (b i) (b j) 1 1 x := by
    have ht : D x x = ∑ i, ∑ j, ⟪b i,x⟫ * (⟪b j,x⟫ * D (b i) (b j)) := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    rw [ht]
    simp only [Finset.sum_mul,mon,pow_one,weight]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi (i j : ι) := (mon_int (b i) (b j) 1 1).const_mul (D (b i) (b j))
  simp_rw [he]
  have hj (i : ι) := integrable_finsetSum Finset.univ fun j _ => hi i j
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i),Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  have hm (j : ι) : (∫ x, mon (b i) (b j) 1 1 x) = ⟪b i,b j⟫/2 * mass E := m11 _ _
  simp_rw [integral_const_mul,hm,b.inner_eq_ite]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]; ring
  · intro j _ h
    simp [h.symm]
  simp

theorem linear_average (L : E →ₗ[ℝ] ℝ) :
    Integrable (fun x => L x * weight x) ∧ (∫ x, L x * weight x) = 0 := by
  let v := (InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap
  have hv (x : E) : ⟪v,x⟫ = L x := InnerProductSpace.toDual_symm_apply
  constructor
  · apply (mon_int v v 1 0).congr
    filter_upwards with x
    simp only [mon,pow_one,pow_zero,mul_one,hv,weight]
  have h := integral_neg_eq_self (μ := volume) (fun x => L x * weight x)
  simp only [map_neg,weight,norm_neg,neg_mul,integral_neg] at h
  exact eq_zero_of_neg_eq h

theorem polynomial_int (n : E) (D : Quad E) (L : E →ₗ[ℝ] ℝ) (s : ℝ) :
    Integrable (fun x => polynomial n D L s x * weight x) := by
  let Q : Quad E := LinearMap.mk₂ ℝ (fun x y => D x y - L x * ⟪n,y⟫)
    (by intros; simp [add_mul]; ring) (by intros; simp [mul_sub,mul_assoc])
    (by intros; simp [inner_add_right,mul_add]; ring)
    (by intros; simp [real_inner_smul_right]; ring)
  apply ((quadratic_average (stdOrthonormalBasis ℝ E) Q).1.add
    ((linear_average L).1.const_mul s)).congr
  filter_upwards with x
  change (D x x - L x * ⟪n,x⟫) * weight x + s * (L x * weight x) = _
  unfold polynomial
  ring

theorem plane_average {n : E} (hn : ‖n‖ = 1) (D : Quad E) (L : E →ₗ[ℝ] ℝ)
    (hl : L n = 2*D n n) (s z : ℝ) :
    (∫ x, polynomial n D L s (point n x z) * weight x) =
      mass E * (tangentTrace n D / 2 + D n n * (s^2-(s-z)^2)) := by
  let J : E →ₗ[ℝ] ℝ :=
    (z • (D n + D.flip n) + (s-z) • L).comp (tangent n)
  let Q := projectedForm n D
  let a := D n n * (s^2-(s-z)^2)
  have he (x : E) : polynomial n D L s (point n x z) * weight x =
      Q x x * weight x + J x * weight x + a * weight x := by
    rw [polynomial,projection hn,show point n x z = tangent n x + z • n by
      change x + (z-⟪n,x⟫) • n = (x-⟪n,x⟫ • n) + z • n
      module]
    change _ = D (tangent n x) (tangent n x)*weight x +
      (z*(D n (tangent n x)+D (tangent n x) n) + (s-z)*L (tangent n x))*weight x + a*weight x
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hl,a]
    ring
  obtain ⟨hi,hq⟩ := quadratic_average (stdOrthonormalBasis ℝ E) Q
  obtain ⟨hj,hj'⟩ := linear_average J
  simp_rw [he]
  erw [integral_add (hi.add hj) (weight_int.const_mul a),integral_add hi hj,hq,hj',
    integral_const_mul,weight_mass]
  unfold tangentTrace Q a
  ring

end NonAffineSinkhorn.Slice
