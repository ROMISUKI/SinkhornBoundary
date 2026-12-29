module

public import Formalization.NonAffineSinkhorn.Dirichlet
public import Formalization.NonAffineSinkhorn.Jacobian
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The midpoint chart as a map of the actual integration domain.
`A` is an orthonormalizing factor of the Hessian at the base point.
`B` is its inverse transpose, so the pairing is unchanged. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Function
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {c : ℝ}
    {A B : E ≃L[ℝ] E}

def coord (A B : E ≃L[ℝ] E) (T : E → E) (x y : E) :=
  (1/2:ℝ) • (A (y-x) + B (T y-T x))

def delta (A B : E ≃L[ℝ] E) (T : E → E) (x y : E) :=
  (1/2:ℝ) • (B (T y-T x) - A (y-x))

def slope (A B : E ≃L[ℝ] E) (D : E →L[ℝ] E) :=
  (1/2:ℝ) • (A.toContinuousLinearMap + B.toContinuousLinearMap.comp D)

def relative (A B : E ≃L[ℝ] E) (D : E →L[ℝ] E) :=
  A.symm.toContinuousLinearMap.comp (B.toContinuousLinearMap.comp D)

def correction (A B : E ≃L[ℝ] E) (D : E →L[ℝ] E) :=
  √|D.det| / |(slope A B D).det|

theorem chord_identity (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫) (T : E → E) (x y : E) :
    symCost id T (x,y) = ‖coord A B T x y‖^2 - ‖delta A B T x y‖^2 := by
  rw [coord, delta, ← midpoint_chord, hp]
  simp only [symCost, id_eq, inner_sub_left, inner_sub_right]
  ring

theorem coord_gap (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫) (T : E → E) (x y z : E) :
    ‖coord A B T x y - coord A B T x z‖^2 =
      symCost id T (y,z) + ‖delta A B T z y‖^2 := by
  rw [chord_identity hp]
  have e : coord A B T x y - coord A B T x z = -coord A B T y z := by
    simp only [coord, map_sub]
    module
  have e' : delta A B T z y = -delta A B T y z := by
    simp only [delta, map_sub]
    module
  rw [e, e', norm_neg, norm_neg, sub_add_cancel]

theorem injective (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫)
    (hc : 0 < c) (ht : ∀ y ∈ U, ∀ z ∈ U, c * ‖z-y‖^2 ≤ symCost id T (y,z)) (x : E) :
    InjOn (coord A B T x) U := by
  intro y hy z hz he
  by_contra hn
  have h := coord_gap hp T x y z
  rw [he, sub_self, norm_zero] at h
  have a := mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))))
  linarith only [h, a, ht y hy z hz, sq_nonneg ‖delta A B T z y‖]

theorem coord_derivative {y : E} {D : E →L[ℝ] E} (hd : HasFDerivAt T D y)
    (A B : E ≃L[ℝ] E) (x : E) :
    HasFDerivAt (coord A B T x) (slope A B D) y := by
  have h₁ := A.toContinuousLinearMap.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
  have h₂ := B.toContinuousLinearMap.hasFDerivAt.comp y (hd.sub_const (T x))
  exact (h₁.add h₂).const_smul (1/2:ℝ)

theorem slope_nondegenerate (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫)
    {D : E →L[ℝ] E} (hd : ∀ v, 0 ≤ ⟪v,D v⟫) : (slope A B D).det ≠ 0 := by
  intro hz
  have h := LinearMap.bot_lt_ker_of_det_eq_zero (f := (slope A B D).toLinearMap) hz
  obtain ⟨u,hu,hne⟩ := (LinearMap.ker _).ne_bot_iff.mp h.ne'
  change (1/2:ℝ) • (A u + B (D u)) = 0 at hu
  have he := (smul_eq_zero.mp hu).resolve_left (by norm_num)
  have ha := hp u (D u)
  rw [eq_neg_of_add_eq_zero_right he, inner_neg_right, real_inner_self_eq_norm_sq] at ha
  have hn : ‖A u‖ ≠ 0 := norm_ne_zero_iff.mpr (A.map_ne_zero_iff.mpr hne)
  linarith [sq_pos_of_ne_zero hn, hd u]

theorem det_factor (A B : E ≃L[ℝ] E) (D : E →L[ℝ] E) :
    |D.det| = Local.jac A / Local.jac B * |(relative A B D).det| := by
  have e : A.toContinuousLinearMap.comp (relative A B D) = B.toContinuousLinearMap.comp D := by
    ext v
    change A (A.symm (B (D v))) = _
    rw [A.apply_symm_apply]
    rfl
  have d := congrArg (fun L : E →L[ℝ] E => |L.det|) e
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    abs_mul] at d
  change Local.jac A * |(relative A B D).det| = Local.jac B * |D.det| at d
  have h := Local.jac_pos B
  rw [div_mul_eq_mul_div, eq_div_iff h.ne']
  exact (mul_comm _ _).trans d.symm

theorem slope_factor (A B : E ≃L[ℝ] E) (D : E →L[ℝ] E) :
    slope A B D = A.toContinuousLinearMap.comp
      (ContinuousLinearMap.id ℝ E + (1/2:ℝ) • (relative A B D - ContinuousLinearMap.id ℝ E)) := by
  ext v
  change (1/2:ℝ) • (A v + B (D v)) = A (v + (1/2:ℝ) • (A.symm (B (D v)) - v))
  rw [map_add, map_smul, map_sub, A.apply_symm_apply]
  module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem correction_formula (b : Basis ι ℝ E) (D : E →L[ℝ] E)
    (hAB : Local.jac A * Local.jac B = 1) :
    let L := LinearMap.toMatrix b b (relative A B D).toLinearMap
    correction A B D = √|L.det| / |(Jacobian.mid L).det| := by
  intro L
  have hA := Local.jac_pos A
  have hB := Local.jac_pos B
  have e : Local.jac A / Local.jac B = Local.jac A ^2 := by
    rw [div_eq_iff hB.ne', sq, mul_assoc, hAB, mul_one]
  have h₁ : |D.det| = Local.jac A ^ 2 * |L.det| := by
    rw [det_factor A B, e, show L.det = (relative A B D).det from LinearMap.det_toMatrix _ _]
  have h₂ : |(slope A B D).det| = Local.jac A * |(Jacobian.mid L).det| := by
    rw [slope_factor, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    congr 1
    rw [← LinearMap.det_toMatrix b]
    change |(LinearMap.toMatrix b b (LinearMap.id + (1/2:ℝ) •
      ((relative A B D).toLinearMap - LinearMap.id))).det| = _
    rw [map_add, map_smul, map_sub, LinearMap.toMatrix_id]
    rfl
  rw [correction, h₁, h₂, sqrt_mul (sq_nonneg _), sqrt_sq hA.le, mul_div_mul_left _ _ hA.ne']

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem chart_area (hm : MeasurableSet U) (hp : ∀ u v, ⟪A u,B v⟫ = ⟪u,v⟫)
    (hc : 0 < c) (ht : ∀ y ∈ U, ∀ z ∈ U, c * ‖z-y‖^2 ≤ symCost id T (y,z))
    (hd : ∀ y ∈ U, HasFDerivAt T (M y) y) (he : ∀ y ∈ U, ∀ v, 0 ≤ ⟪v,M y v⟫)
    (x : E) (F : E → ℝ) :
    let w := coord A B T x
    let y := invFunOn w U
    (∫ z in w '' U, correction A B (M (y z)) * F (y z)) =
      ∫ y in U, √|(M y).det| * F y := by
  intro w y
  have hi : InjOn w U := injective hp hc ht x
  have df : ∀ y ∈ U, HasFDerivWithinAt w (slope A B (M y)) U y :=
    fun y hy => (coord_derivative (hd y hy) A B x).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm df hi]
  apply setIntegral_congr_fun hm
  intro z hz
  have h : y (w z) = z := hi.leftInvOn_invFunOn hz
  have h₀ := abs_ne_zero.mpr (slope_nondegenerate hp (he z hz))
  dsimp only
  rw [h, correction, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ h₀]

end NonAffineSinkhorn.Chart
