module

public import Formalization.NonAffineSinkhorn.Model
public import Formalization.NonAffineSinkhorn.Chart

/-! Bounds for the even part of the kernel. Compare the actual volume
density with the pullback of Lebesgue measure under the midpoint map.
This avoids differentiating any family of inverse charts. -/
@[expose] public noncomputable section
open Real Module Set Metric Function Filter
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def entries (b : Basis ι ℝ E) : (E →L[ℝ] E) →ₗ[ℝ] Jacobian.Mat ι :=
  (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)

theorem det_smooth : ContDiff ℝ 1 (fun D : E →L[ℝ] E => D.det) := by
  let b := finBasis ℝ E
  have he (D : E →L[ℝ] E) : D.det = (entries b D).det := (LinearMap.det_toMatrix b _).symm
  simp_rw [he, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  let L : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun D => entries b D (σ i) i
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  exact L.toContinuousLinearMap.contDiff

def halfMap (D : E →L[ℝ] E) := (1 : E →L[ℝ] E) + (1/2:ℝ) • (D-1)

omit [FiniteDimensional ℝ E] in
theorem half_error (D : E →L[ℝ] E) :
    halfMap D * halfMap D - D = (1/4:ℝ) • ((D-1)*(D-1)) := by
  ext x
  simp only [halfMap, mul_apply_eq_comp, add_apply, one_apply_eq_self,
    smul_apply, sub_apply, map_add, map_sub, map_smul]
  module

theorem det_estimate {S : Set (E →L[ℝ] E)} (hs : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ S,
      |(halfMap D).det ^ 2 - D.det| ≤ C * ‖D-1‖^2 := by
  have h : Continuous (fun D : E →L[ℝ] E => halfMap D * halfMap D) := by
    unfold halfMap
    fun_prop
  obtain ⟨R,hR⟩ := (hs.union (hs.image h)).isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := (det_smooth (E := E)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall _ _)
  refine ⟨K*(1/4:ℝ), by positivity, fun D hD => ?_⟩
  have a := hK.dist_le_mul _ (hR (.inr ⟨D,hD,rfl⟩)) _ (hR (.inl hD))
  rw [Real.dist_eq, dist_eq_norm, half_error, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at a
  have hd : (halfMap D * halfMap D).det = (halfMap D).det ^ 2 :=
    (LinearMap.det_comp _ _).trans (sq _).symm
  rw [hd, ← mul_assoc] at a
  rw [sq ‖_‖]
  exact a.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity))

omit [FiniteDimensional ℝ E] in
theorem second_bound {T : E → E} {M : E → E →L[ℝ] E} {U : Set E} {K : ℝ≥0}
    (hc : Convex ℝ U) (hd : ∀ z ∈ U, HasFDerivAt T (M z) z) (hl : LipschitzOnWith K M U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖T y - T x - M x (y-x)‖ ≤ K * ‖y-x‖^2 := by
  let S := U ∩ closedBall x ‖y-x‖
  have hs : Convex ℝ S := hc.inter (convex_closedBall _ _)
  have h (z : E) (hz : z ∈ S) : ‖M z - M x‖ ≤ K * ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact (hl.dist_le_mul _ hz.1 _ hx).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall.mp hz.2) K.coe_nonneg)
  rw [sq, ← mul_assoc]
  exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' (s := S) (f' := M)
    (fun z hz => (hd z hz.1).hasFDerivWithinAt) h
    ⟨hx, mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, mem_closedBall_iff_norm.mpr le_rfl⟩

end Chart
open Chart Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Arbitrary pointwise linear frames, not necessarily symmetric square roots. -/
structure Frame (s : Model E) where
  A : E → E ≃L[ℝ] E
  B : E → E ≃L[ℝ] E
  ca : Continuous (fun x => (A x).toContinuousLinearMap)
  ci : Continuous (fun x => (A x).symm.toContinuousLinearMap)
  cb : Continuous (fun x => (B x).toContinuousLinearMap)
  pair : ∀ x ∈ s.U, ∀ u v, ⟪A x u,B x v⟫ = ⟪u,v⟫
  factor : ∀ x ∈ s.U, ∀ v, B x (s.M x v) = A x v
  volume : ∀ x ∈ s.U, jac (A x) * jac (B x) = 1

namespace Frame
variable {s : Model E} (p : Frame s)

def N (x : E) := (p.A x).symm.toContinuousLinearMap.comp (p.B x).toContinuousLinearMap
def L (x y : E) := (p.N x).comp (fderiv ℝ s.T y)
def J (x y : E) := |(slope (p.A x) (p.B x) (fderiv ℝ s.T y)).det|
def k (x y : E) := delta (p.A x) (p.B x) s.T x y

theorem metric (x : E) (hx : x ∈ s.U) (r : E) : ⟪r,s.M x r⟫ = ‖p.A x r‖^2 := by
  rw [← p.pair x hx, p.factor x hx, real_inner_self_eq_norm_sq]

theorem cN : Continuous p.N := p.ci.clm_comp p.cb
theorem cL : Continuous (uncurry p.L) := (p.cN.comp continuous_fst).clm_comp
  ((s.smooth.continuous_fderiv (by norm_num)).comp continuous_snd)
theorem cJ : Continuous (uncurry p.J) := by
  have h := (p.cb.comp continuous_fst).clm_comp
    ((s.smooth.continuous_fderiv (by norm_num)).comp continuous_snd)
  exact (ContinuousLinearMap.continuous_det.comp
    (((p.ca.comp continuous_fst).add h).const_smul (1/2:ℝ))).abs
theorem ck : Continuous (uncurry p.k) := by
  have ht := s.smooth.continuous
  exact (((p.cb.comp continuous_fst).clm_apply
    ((ht.comp continuous_snd).sub (ht.comp continuous_fst))).sub
      ((p.ca.comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst))).const_smul
    (1/2:ℝ)

theorem diag {x : E} (hx : x ∈ s.U) : p.L x x = 1 := by
  unfold L
  rw [(s.deriv x hx).fderiv]
  ext v
  change (p.A x).symm (p.B x (s.M x v)) = v
  rw [p.factor x hx, ContinuousLinearEquiv.symm_apply_apply]

theorem volume_rel {x y : E} (hx : x ∈ s.U) (hy : y ∈ s.U) :
    (s.d y)^2 = jac (p.A x)^2 * |(p.L x y).det| := by
  have hB := jac_pos (p.B x)
  have he : jac (p.A x) / jac (p.B x) = jac (p.A x)^2 := by
    rw [div_eq_iff hB.ne', sq, mul_assoc, p.volume x hx, mul_one]
  rw [s.det y hy, Real.sq_sqrt (abs_nonneg _), det_factor (p.A x) (p.B x),
    he, L, (s.deriv y hy).fderiv]
  rfl

theorem jacobian {x : E} (hx : x ∈ s.U) : s.d x = jac (p.A x) := by
  have he := p.volume_rel hx hx
  rw [p.diag hx, show (1 : E →L[ℝ] E).det = 1 from LinearMap.det_id, abs_one, mul_one] at he
  nlinarith [s.dp x hx, jac_pos (p.A x)]

theorem volume_mid {x : E} (hx : x ∈ s.U) (y : E) :
    p.J x y = s.d x * |(halfMap (p.L x y)).det| := by
  rw [J, slope_factor, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, abs_mul, p.jacobian hx]
  rfl

theorem J_diag {x : E} (hx : x ∈ s.U) : p.J x x = s.d x := by
  rw [p.volume_mid hx, p.diag hx, halfMap, sub_self, smul_zero, add_zero,
    show (1 : E →L[ℝ] E).det = 1 from LinearMap.det_id, abs_one, mul_one]

theorem delta_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s.U, ∀ y ∈ s.U, ‖p.k x y‖ ≤ C*‖y-x‖^2 := by
  obtain ⟨B,hB⟩ := s.compact.exists_bound_of_continuousOn p.cb.continuousOn
  refine ⟨(1/2:ℝ) * |B| * s.K, by positivity, fun x hx y hy => ?_⟩
  have eq : p.k x y = (1/2:ℝ) • p.B x (s.T y - s.T x - s.M x (y-x)) := by
    rw [map_sub, p.factor x hx]
    rfl
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((p.B x).toContinuousLinearMap.le_opNorm _).trans
  exact mul_le_mul ((hB x hx).trans (le_abs_self _))
    (second_bound s.convex s.deriv s.lipM hx hy) (norm_nonneg _) (abs_nonneg _)

theorem L_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s.U, ∀ y ∈ s.U, ‖p.L x y-1‖ ≤ C*‖y-x‖ := by
  obtain ⟨B,hB⟩ := s.compact.exists_bound_of_continuousOn p.cN.continuousOn
  refine ⟨|B| * s.K, by positivity, fun x hx y hy => ?_⟩
  rw [← p.diag hx, L, L, (s.deriv y hy).fderiv, (s.deriv x hx).fderiv,
    ← ContinuousLinearMap.comp_sub, mul_assoc]
  apply ((p.N x).opNorm_comp_le _).trans
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact mul_le_mul ((hB x hx).trans (le_abs_self _)) (s.lipM.dist_le_mul _ hy _ hx)
    dist_nonneg (abs_nonneg _)

theorem J_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s.U, ∀ y ∈ s.U, |p.J x y-s.d y| ≤ C*‖y-x‖^2 := by
  obtain ⟨B,hB⟩ := s.compact.exists_bound_of_continuousOn s.cd.continuousOn
  obtain ⟨A,hA⟩ := s.compact.exists_bound_of_continuousOn
    (s.cd.continuousOn.inv₀ (fun x hx => (s.dp x hx).ne'))
  obtain ⟨C,hC,hl⟩ := p.L_bound
  obtain ⟨D,hD,hd⟩ := det_estimate ((s.compact.prod s.compact).image p.cL)
  refine ⟨|A| * (B^2 * D * C^2), by positivity, fun x hx y hy => ?_⟩
  have ht := hd (p.L x y) ⟨(x,y),⟨hx,hy⟩,rfl⟩
  have hs : |p.J x y ^2 - s.d y ^2| ≤ B^2 * D * C^2 * ‖y-x‖^2 := by
    rw [p.volume_mid hx, mul_pow, p.volume_rel hx hy, ← p.jacobian hx, sq_abs, ← mul_sub,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    have he : |(halfMap (p.L x y)).det ^ 2 - abs (p.L x y).det| ≤ D*‖p.L x y-1‖^2 := by
      have ha := abs_abs_sub_abs_le_abs_sub ((halfMap (p.L x y)).det ^ 2) (p.L x y).det
      rw [abs_of_nonneg (sq_nonneg (halfMap (p.L x y)).det)] at ha
      exact ha.trans ht
    have hb := hB x hx
    rw [Real.norm_eq_abs, abs_of_pos (s.dp x hx)] at hb
    apply (mul_le_mul (pow_le_pow_left₀ (s.dp x hx).le hb 2)
      (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl x hx y hy) 2)
        hD)) (abs_nonneg _) (sq_nonneg _)).trans_eq
    ring
  have hj : 0 ≤ p.J x y := abs_nonneg _
  have hy' := s.dp y hy
  have hi : (s.d y)⁻¹ ≤ |A| := (le_abs_self _).trans ((hA y hy).trans (le_abs_self _))
  rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hj hy')] at hs
  have hv := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hj) (abs_nonneg _)).trans hs
  rw [mul_assoc]
  exact ((le_inv_mul_iff₀ hy').mpr hv).trans
    (mul_le_mul_of_nonneg_right hi (by positivity))

end Frame
end NonAffineSinkhorn
