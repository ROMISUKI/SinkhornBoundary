module

public import Formalization.SinkhornBoundary.DomainCost
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Topology

/-! ## The directed quadratic transport gap along source chords -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace

namespace SinkhornBoundary

private theorem chord_compare {g a : ℝ → ℝ} {m M : ℝ}
    (hg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt g (2*t*a t) (Icc 0 1) t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, m ≤ a t ∧ a t ≤ M) :
    m ≤ g 1 - g 0 ∧ g 1 - g 0 ≤ M := by
  have aux {f v : ℝ → ℝ}
      (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
      (hv : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t) : f 0 ≤ f 1 := by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
      (show ContinuousOn f (Icc 0 1) from fun t ht => (hf t ht).continuousWithinAt)
      (f' := v) (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
      (fun t ht => hv t (interior_subset ht))
    exact hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hp (C t : ℝ) : HasDerivWithinAt (fun u => u^2*C) (2*t*C) (Icc 0 1) t := by
    simpa using ((hasDerivAt_pow 2 t).mul_const C).hasDerivWithinAt (s := Icc 0 1)
  have h₁ := aux (f := fun t => g t-t^2*m) (v := fun t => 2*t*a t-2*t*m)
    (fun t ht => (hg t ht).sub (hp m t)) (fun t ht => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (h t ht).1 (mul_nonneg (by norm_num) ht.1)))
  have h₂ := aux (f := fun t => t^2*M-g t) (v := fun t => 2*t*M-2*t*a t)
    (fun t ht => (hp M t).sub (hg t ht)) (fun t ht => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (h t ht).2 (mul_nonneg (by norm_num) ht.1)))
  norm_num at h₁ h₂
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

def gap (Φ : E → ℝ) (T : E → E) (x y : E) : ℝ :=
  2*(Φ x - Φ y - ⟪T y,x-y⟫)

def directed (U : Set E) (Φ : E → ℝ) (T : E → E) (z : closure U × closure U) : ℝ :=
  gap Φ T z.1 z.2

theorem symmetrize_directed (U : Set E) (Φ : E → ℝ) (T : E → E) (x y : closure U) :
    symmetrize (directed U Φ T) (x,y) = ⟪T x-T y,(x:E)-y⟫ := by
  simp only [symmetrize,directed,Prod.swap_prod_mk,gap,inner_sub_left,inner_sub_right]
  ring

structure GradientMap (U : Set E) (Φ : E → ℝ) (T : E → E) (M : E → E →L[ℝ] E)
    (c L B : ℝ) : Prop where
  convex : Convex ℝ U
  grad : ∀ x ∈ closure U, HasFDerivWithinAt Φ (innerSL ℝ (T x)) (closure U) x
  jac : ∀ x ∈ closure U, HasFDerivWithinAt T (M x) (closure U) x
  cpos : 0 < c
  lpos : 0 < L
  bnn : 0 ≤ B
  ell : ∀ x ∈ closure U, ∀ v, c*‖v‖^2 ≤ ⟪M x v,v⟫ ∧ ⟪M x v,v⟫ ≤ L*‖v‖^2
  lip : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖M x-M y‖ ≤ B*dist x y

namespace GradientMap

variable (p : GradientMap U Φ T M c L B)
include p

theorem potential_cont : ContinuousOn Φ (closure U) :=
  fun x hx => (p.grad x hx).continuousWithinAt

theorem map_cont : ContinuousOn T (closure U) :=
  fun x hx => (p.jac x hx).continuousWithinAt

theorem jac_cont : ContinuousOn M (closure U) := by
  have h : LipschitzOnWith ⟨B,p.bnn⟩ M (closure U) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]; exact p.lip _ hx _ hy
  exact h.continuousOn

theorem chord {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u : ℝ => gap Φ T x (x + u • (y-x)))
      (2*t*⟪M (x+t • (y-x)) (y-x),y-x⟫) (Icc 0 1) t := by
  let v := y-x
  let w := fun u : ℝ => x + u • v
  have hm : MapsTo w (Icc 0 1) (closure U) :=
    fun _ h => p.convex.closure.add_smul_sub_mem hx hy h
  have hw : HasDerivWithinAt w v (Icc 0 1) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x).hasDerivWithinAt
      (s := Icc 0 1)
  have h₁ := (p.grad _ (hm ht)).comp_hasDerivWithinAt t hw hm
  have h₂ := (p.jac _ (hm ht)).comp_hasDerivWithinAt t hw hm
  have h₃ := h₂.inner ℝ ((hasDerivWithinAt_const t (Icc 0 1) x).sub hw)
  have h₄ := (((hasDerivWithinAt_const t (Icc 0 1) (Φ x)).sub h₁).sub h₃).const_mul 2
  change HasDerivWithinAt _ (2*t*⟪M (w t) v,v⟫) _ _
  convert h₄ using 1
  · rfl
  simp only [Function.comp_apply,Pi.sub_apply,innerSL_apply_apply,zero_sub,inner_neg_right,
    show x-w t = -(t • v) by unfold w; abel,real_inner_smul_right]
  ring

theorem chord_bounds {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) {a b : ℝ}
    (hab : ∀ t ∈ Icc (0:ℝ) 1, a ≤ ⟪M (x+t • (y-x)) (y-x),y-x⟫ ∧
      ⟪M (x+t • (y-x)) (y-x),y-x⟫ ≤ b) : a ≤ gap Φ T x y ∧ gap Φ T x y ≤ b := by
  have h := chord_compare (fun _ ht => p.chord hx hy ht) hab
  simpa only [one_smul,zero_smul,add_zero,add_sub_cancel,add_sub_cancel_left,
    show x + (y-x) = y by abel,show gap Φ T x x = 0 by simp [gap],sub_zero] using h

theorem elliptic (x y : closure U) :
    c*dist x y^2 ≤ directed U Φ T (x,y) ∧ directed U Φ T (x,y) ≤ L*dist x y^2 := by
  rw [dist_comm,show dist y x = ‖(y:E)-x‖ from dist_eq_norm _ _]
  exact p.chord_bounds x.property y.property fun t ht => p.ell _
    (p.convex.closure.add_smul_sub_mem x.property y.property ht) _

theorem freeze_endpoint (x y z : closure U) (hz : z = x ∨ z = y) :
    |directed U Φ T (x,y) - ⟪M z ((y:E)-x),(y:E)-x⟫| ≤ B*dist x y^3 := by
  let v := (y:E)-x
  have hv : ‖v‖ = dist x y := by rw [dist_comm]; exact (dist_eq_norm (y:E) x).symm
  have he : ∀ t ∈ Icc (0:ℝ) 1, |⟪M ((x:E)+t • v) v,v⟫-⟪M z v,v⟫| ≤ B*dist x y^3 := by
    intro t ht
    let w := (x:E)+t • v
    have hw : w ∈ closure U := p.convex.closure.add_smul_sub_mem x.property y.property ht
    have hd : dist w (z:E) ≤ dist x y := by
      rcases hz with rfl | rfl
      · rw [dist_eq_norm,show w-(z:E) = t • v by unfold w; abel,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hv]
        exact mul_le_of_le_one_left dist_nonneg ht.2
      · rw [dist_eq_norm,show w-(z:E) = (t-1) • v by unfold w v; module,
          norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2),hv]
        exact mul_le_of_le_one_left dist_nonneg (by linarith [ht.1])
    have hM := (p.lip w hw z z.property).trans (mul_le_mul_of_nonneg_left hd p.bnn)
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hb := ((M w-M z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v))
    apply (mul_le_mul_of_nonneg_right hb (norm_nonneg v)).trans_eq
    rw [hv]
    ring
  have h := p.chord_bounds x.property y.property (a := ⟪M z v,v⟫ - B*dist x y^3)
    (b := ⟪M z v,v⟫ + B*dist x y^3) (fun t ht => by
      obtain ⟨hl,hu⟩ := abs_le.mp (he t ht)
      change _ ≤ ⟪M ((x:E)+t • v) v,v⟫ ∧ ⟪M ((x:E)+t • v) v,v⟫ ≤ _
      constructor <;> linarith)
  change |gap Φ T x y-⟪M z v,v⟫| ≤ _
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

theorem cubic : CubicCost (directed U Φ T) c L B := by
  refine ⟨?_,p.cpos,p.lpos,p.bnn,fun x y => (p.elliptic x y).1,
    fun x y => (p.elliptic x y).2,fun x y => ?_⟩
  · have ht := continuousOn_iff_continuous_domRestrict.mp p.map_cont
    have hφ := continuousOn_iff_continuous_domRestrict.mp p.potential_cont
    exact continuous_const.mul (((hφ.comp continuous_fst).sub (hφ.comp continuous_snd)).sub
      ((ht.comp continuous_snd).inner ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd))))
  · have h₁ := abs_le.mp (p.freeze_endpoint x y x (.inl rfl))
    have h₂ := abs_le.mp (p.freeze_endpoint y x x (.inr rfl))
    rw [dist_comm,show (x:E)-y = -((y:E)-x) by abel,map_neg,inner_neg_left,inner_neg_right,
      neg_neg] at h₂
    simp only [symmetrize,Prod.swap_prod_mk,abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem inj : InjOn T (closure U) := by
  intro x hx y hy he
  have h := (p.cubic.sym_bounds ⟨x,hx⟩ ⟨y,hy⟩).1
  rw [symmetrize_directed] at h
  simp only [he,sub_self,inner_zero_left] at h
  by_contra hne
  exact (mul_pos p.cpos (sq_pos_of_pos (dist_pos.mpr
    (show (⟨x,hx⟩ : closure U) ≠ ⟨y,hy⟩ from fun h => hne (congrArg Subtype.val h))))).not_ge h

end GradientMap
end SinkhornBoundary
