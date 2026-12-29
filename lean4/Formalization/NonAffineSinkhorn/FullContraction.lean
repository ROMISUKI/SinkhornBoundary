module

public import Formalization.NonAffineSinkhorn.MetricBulk

/-! Eliminate even the choice of the metric square root. Each raised
index contributes one factor of the inverse of the transport derivative. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Local Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {x : E}

theorem raise_index (p : Frame P.model) (hx : x ∈ X.U) (l m : E →L[ℝ] ℝ) :
    let e := stdOrthonormalBasis ℝ E
    let V := (p.A x).symm
    (∑ i, l (V (e i)) * m (V (e i))) = ∑ i, l (e i) * m (P.inv x (e i)) := by
  intro e V
  let w := (InnerProductSpace.toDual ℝ E).symm l
  let z := covector (p.A x) l
  have he : V z = P.inv x w := by
    unfold z V
    rw [← P.dual_vector p hx,ContinuousLinearEquiv.symm_apply_apply]
  have hm := congrArg m he
  conv_lhs at hm => rw [← e.sum_repr' z]
  conv_rhs at hm => rw [← e.sum_repr' w]
  simp only [map_sum,map_smul,smul_eq_mul,real_inner_comm z,real_inner_comm w] at hm
  simp only [z,w,covector,InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply] at hm
  exact hm

def cubic (x u v w : E) := ⟪w,Hess P.T x u v⟫

def normCubic (x : E) :=
  let e := stdOrthonormalBasis ℝ E
  let v := fun i => P.inv x (e i)
  ∑ i, ∑ j, ∑ k, P.cubic x (e i) (e j) (e k) * P.cubic x (v i) (v j) (v k)

theorem contract_cubic (p : Frame P.model) (hx : x ∈ X.U) :
    P.cubicSq x (p.A x).symm.toContinuousLinearMap = P.normCubic x := by
  let b := stdOrthonormalBasis ℝ E
  let u := fun i => (p.A x).symm (b i)
  let v := fun i => P.inv x (b i)
  let A := P.cubic x
  have hi (r s a c : E) :
      (∑ i, A (u i) r s * A (u i) a c) = ∑ i, A (b i) r s * A (v i) a c :=
    P.raise_index p hx ((innerSL ℝ s).comp ((Hess P.T x).flip r))
      ((innerSL ℝ c).comp ((Hess P.T x).flip a))
  have hj (r s a c : E) :
      (∑ i, A r (u i) s * A a (u i) c) = ∑ i, A r (b i) s * A a (v i) c :=
    P.raise_index p hx ((innerSL ℝ s).comp (Hess P.T x r))
      ((innerSL ℝ c).comp (Hess P.T x a))
  have hk (r s a c : E) :
      (∑ i, A r s (u i) * A a c (u i)) = ∑ i, A r s (b i) * A a c (v i) := by
    have h := P.raise_index p hx (innerSL ℝ (Hess P.T x r s)) (innerSL ℝ (Hess P.T x a c))
    simp only [innerSL_apply_apply,real_inner_comm _ (Hess P.T x r s),
      real_inner_comm _ (Hess P.T x a c)] at h
    exact h
  change (∑ i, ∑ j, ∑ k, A (u i) (u j) (u k)^2) =
    ∑ i, ∑ j, ∑ k, A (b i) (b j) (b k) * A (v i) (v j) (v k)
  simp_rw [sq,hk]
  rw [Cubes.swap_sum]
  simp_rw [hi]
  rw [Cubes.swap_sum]
  simp_rw [hj]
  rw [Cubes.swap_sum]

variable [MeasurableSpace E] [BorelSpace E]

def hessianBulk :=
  ∫ x in X.U, X.f x * (P.dualSq x (P.logSlope (1/2) x)/16 +
    P.normCubic x / 48 - P.dualSq x (fderiv ℝ P.logdet x)/64)

theorem bulk_contraction : P.interiorTerm = P.hessianBulk := by
  rw [P.cross_bulk]
  apply setIntegral_congr_fun X.compact.measurableSet
  intro x hx
  dsimp only
  rw [P.contract_cubic _ hx]

end NonAffineSinkhorn.Body.Gradient
