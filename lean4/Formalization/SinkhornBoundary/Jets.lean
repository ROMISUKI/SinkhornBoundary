module

public import Formalization.SinkhornBoundary.Triangle
public import Formalization.SinkhornBoundary.JetBounds
public import Formalization.SinkhornBoundary.Hermite

/-! ## Fourth and third order jets of the symmetric and skew costs -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped Interval

namespace SinkhornBoundary

variable {z w L A h : ℝ} {p x y : ℝ → ℝ}

namespace Aligned

variable (e : Aligned L p x y) (q : SmoothBounds L p A)
include e q

theorem symmetric_jet (hz : z ∈ seg L) (hw : w ∈ seg L) :
    |symCost (oriented p) (z,w) - ((z-w)^2 + (slope L p z)^2*(z-w)^4/12)| ≤
      (A^3*exp (2*A)+2*A^2)*|z-w|^5 := by
  let s := slope L p z
  let F := fun a b => exp (p a-p b)
  let G := fun a b => exp (-p a - -p b)
  let T := fun a b : ℝ => (a-b)^2
  have hf : TriInt z w F := TriInt.angle e.cont hz hw
  have hg : TriInt z w G := TriInt.angle e.reverse.cont hz hw
  have ht : TriInt z w T := TriInt.power z w 2
  have he := (hf.sub (hg.scale (-1))).error
    ((TriInt.const z w 2).sub (ht.scale (-(s^2))))
    (A := (2*A^3*exp (2*A)+4*A^2)*|z-w|^3) (by
      intro a ha b hb
      obtain ⟨hv,hu,hb',ht'⟩ := q.chord hz hw ha hb
      have hh := jet_symmetric_point q.pos.le (abs_nonneg _) hv hu hb' ht'
      dsimp only [F,G,T,s]
      rw [show -p a - -p b = -(p a-p b) by ring, neg_one_mul, sub_neg_eq_add,
        neg_mul, sub_neg_eq_add, ← mul_pow]
      exact hh)
  have hswap : triangle G z w = oriented p (w,z) := (e.transpose hz hw).symm
  rw [hf.integral_sub (hg.scale _), (TriInt.const _ _ _).integral_sub (ht.scale _),
    TriInt.integral_scale, TriInt.integral_scale, hswap, triangle_const] at he
  have hpow : triangle T z w = (z-w)^4/6 := by
    unfold T
    rw [triangle_pow]
    norm_num
    ring
  rw [hpow, show triangle F z w = oriented p (z,w) from rfl, ← sq_abs (z-w)] at he
  rw [symCost, Prod.swap_prod_mk]
  unfold s at he
  rw [← sq_abs (z-w)]
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem skew_jet (hz : z ∈ seg L) (hw : w ∈ seg L) :
    |skewCost (oriented p) (z,w) - slope L p z*(z-w)^3/3| ≤
      (A^2*exp (2*A)+2*A)*|z-w|^4 := by
  let s := slope L p z
  let F := fun a b => exp (p a-p b)
  let G := fun a b => exp (-p a - -p b)
  let T := fun a b : ℝ => (a-b)^1
  have hf : TriInt z w F := TriInt.angle e.cont hz hw
  have hg : TriInt z w G := TriInt.angle e.reverse.cont hz hw
  have ht : TriInt z w T := TriInt.power z w 1
  have he := (hf.sub hg).error (ht.scale (2*s))
    (A := (2*A^2*exp (2*A)+4*A)*|z-w|^2) (by
      intro a ha b hb
      obtain ⟨hv,_,hb',ht'⟩ := q.chord hz hw ha hb
      have hh := jet_skew_point hv hb' ht'
      dsimp only [F,G,T,s]
      rw [show -p a - -p b = -(p a-p b) by ring, pow_one, mul_assoc 2]
      exact hh)
  have hswap : triangle G z w = oriented p (w,z) := (e.transpose hz hw).symm
  rw [hf.integral_sub hg, TriInt.integral_scale, hswap] at he
  have hpow : triangle T z w = (z-w)^3/3 := by
    unfold T
    rw [triangle_pow]
    norm_num
    ring
  rw [hpow, show triangle F z w = oriented p (z,w) from rfl, ← sq_abs (z-w)] at he
  rw [skewCost, Prod.swap_prod_mk]
  unfold s at he
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem scaled_jets (hz : z ∈ seg L) (hw : w ∈ seg L) (hh : 0 < h) :
    let r := (z-w)/h
    |U (oriented p) h (z,w) - h^2*(slope L p z)^2*r^4/12| ≤
      (A^3*exp (2*A)+2*A^2)*h^3*|r|^5 ∧
    |V (oriented p) p h (z,w) - h*slope L p z*H r| ≤
      h^2 * ((A^2*exp (2*A)+2*A)*|r|^4 + A/2*r^2) := by
  let r := (z-w)/h
  have hr : z-w = h*r := (mul_div_cancel₀ _ hh.ne').symm
  have h₁ := e.symmetric_jet q hz hw
  have h₂ := e.skew_jet q hz hw
  have h₃ := q.taylor z hz w hw
  rw [hr, abs_mul, abs_of_pos hh] at h₁ h₂
  rw [show w-z = -(h*r) by rw [← hr]; ring] at h₃
  constructor
  · change |(symCost (oriented p) (z,w) - (z-w)^2)/h^2 -
      h^2*(slope L p z)^2*r^4/12| ≤ (A^3*exp (2*A)+2*A^2)*h^3*|r|^5
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    rw [← abs_of_pos (sq_pos_of_pos hh), ← abs_mul, abs_of_pos (sq_pos_of_pos hh),
      mul_sub, mul_div_cancel₀ _ (sq_pos_of_pos hh).ne', hr]
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith
  · change |skewCost (oriented p) (z,w)/h^2 - (p z-p w)/2 - h*slope L p z*H r| ≤
      h^2*((A^2*exp (2*A)+2*A)*|r|^4 + A/2*r^2)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
    rw [← abs_of_pos (sq_pos_of_pos hh), ← abs_mul, abs_of_pos (sq_pos_of_pos hh),
      mul_sub, mul_sub, mul_div_cancel₀ _ (sq_pos_of_pos hh).ne', H]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg h)
    rw [← abs_of_pos (sq_pos_of_pos hh), ← abs_mul, abs_of_pos (sq_pos_of_pos hh)] at h₄
    rw [abs_le] at h₂ h₄ ⊢
    constructor <;> linarith

end Aligned

theorem cost_jets (e : Aligned L p x y) (hp : ContDiffOn ℝ 2 p (seg L)) :
    ∃ B > 0, ∀ z ∈ seg L, ∀ w ∈ seg L,
      |symCost (oriented p) (z,w) - ((z-w)^2 + (slope L p z)^2*(z-w)^4/12)| ≤ B*|z-w|^5 ∧
      |skewCost (oriented p) (z,w) - slope L p z*(z-w)^3/3| ≤ B*|z-w|^4 := by
  obtain ⟨A, q⟩ := smooth_bounds e.length hp
  have ha := q.pos
  refine ⟨max (A^3*exp (2*A)+2*A^2) (A^2*exp (2*A)+2*A), by positivity, fun z hz w hw => ?_⟩
  exact ⟨(e.symmetric_jet q hz hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity)), (e.skew_jet q hz hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (by positivity))⟩

end SinkhornBoundary
