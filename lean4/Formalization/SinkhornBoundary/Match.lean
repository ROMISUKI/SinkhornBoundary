module

public import Formalization.SinkhornBoundary.Admissible

/-! ## Positivity and matching of the relative variation -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

def strength (A B : ℝ) := 320 * B * A^2
def correction (L h A B : ℝ) (ρ p : ℝ → ℝ) :=
  flow L h (strength A B) (current L ρ p)
def ξ (L h A B : ℝ) (ρ p a : ℝ → ℝ) := variation h a (correction L h A B ρ p)
def xiBound (A B r : ℝ) := 160*B*A^2*poly3 r
def matchBound (A B D r : ℝ) :=
  A^2 * (2*B*flowError (strength A B) r + freezeBound A r * D * poly3 r)

variable {A B D L h : ℝ} {ρ p a : ℝ → ℝ}

theorem strength_nn (hb : 0 ≤ B) (A : ℝ) : 0 ≤ strength A B := by unfold strength; positivity

theorem xi_weight (hb : 0 ≤ B) (A : ℝ) : Weight (xiBound A B) :=
  (Weight.const (by positivity : 0 ≤ 160*B*A^2)).mul poly_weight

theorem match_weight (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) : Weight (matchBound A B D) :=
  (Weight.const (sq_nonneg A)).mul
    (((Weight.const (by positivity : 0 ≤ 2*B)).mul (flow_weight (strength_nn hb A))).add
      (((freezeWeight ha).mul (Weight.const hd)).mul poly_weight))

namespace Localized

variable (u : Localized L A h ρ a) (v : CurrentBounds L B (current L ρ p))
include u

theorem divide_bound {x y : ℝ} {z : ℝ × ℝ} (hz : z ∈ seg L ×ˢ seg L)
    (he : |x| * (a z.1*a z.2) * G (disp h z) ≤ y * G (disp h z)) :
    |x| ≤ A^2 * y := by
  have h₁ := le_of_mul_le_mul_right he (G_pos _)
  have h₂ := mul_le_mul_of_nonneg_left (u.mul_lower _ hz) (abs_nonneg x)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg A)]

theorem variation_density (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    variation h a F z * (a z.1 * a z.2) * G (disp h z) = h*F z := by
  have hh := u.pos
  have hg := G_pos (disp h z)
  have hx := u.scale.pos _ hz.1
  have hy := u.scale.pos _ hz.2
  rw [variation, plan_formula]
  field_simp

include v

theorem correction_balanced : Balanced L (correction L h A B ρ p) :=
  v.balanced u.length u.pos (strength_nn v.pos.le A)

theorem xi_size (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    |ξ L h A B ρ p a z| ≤ 1/2 ∧ |ξ L h A B ρ p a z| ≤ h * xiBound A B (disp h z) := by
  let r := disp h z
  let d := damp (strength A B*h) r
  let s := ξ L h A B ρ p a z
  have hd : 1 ≤ d := damp_one (mul_nonneg (strength_nn v.pos.le A) u.pos.le) _
  have hd' := zero_lt_one.trans_le hd
  have hf : |correction L h A B ρ p z| * d ≤ 160*B*poly3 r*G r :=
    (v.flow_estimate u.pos u.small (strength_nn v.pos.le A) z hz).1
  have hj : |s*d| ≤ A^2 * (h*(160*B*poly3 r)) := by
    apply u.divide_bound hz
    have he := congrArg abs (u.variation_density (correction L h A B ρ p) z hz)
    rw [abs_mul, abs_mul, abs_of_pos (u.mul_pos z hz), abs_of_pos (G_pos _), abs_mul,
      abs_of_pos u.pos] at he
    rw [abs_mul,abs_of_pos hd', show |s| * d * (a z.1*a z.2) * G (disp h z) =
      |s| * (a z.1*a z.2) * G (disp h z)*d by ring]
    change |s| * (a z.1*a z.2) * G (disp h z) = _ at he
    rw [he, mul_assoc h, mul_assoc h]
    exact mul_le_mul_of_nonneg_left hf u.pos.le
  rw [abs_mul,abs_of_pos hd'] at hj
  constructor
  · apply le_of_mul_le_mul_right _ hd'
    apply hj.trans
    unfold d damp strength
    linarith only
  · exact (le_mul_of_one_le_right (abs_nonneg s) hd).trans (hj.trans_eq (by
      unfold xiBound r; ring))

theorem xi_pos (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) : 0 < 1+ξ L h A B ρ p a z := by
  linarith only [(abs_le.mp (u.xi_size v z hz).1).1]

theorem xi_cont : ContinuousOn (ξ L h A B ρ p a) (seg L ×ˢ seg L) :=
  u.scale.variation_cont u.pos (u.correction_balanced v)

theorem xi_match (q : SmoothBounds L p D) (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    let r := disp h z
    |ξ L h A B ρ p a z + h * slope L p z.1 * H r| ≤
      h * losses L h ρ a z * matchBound A B D r := by
  let r := disp h z
  let s := ξ L h A B ρ p a z
  let T := losses L h ρ a z
  let b := slope L p z.1
  let m := a z.1*a z.2
  have hm : 0 < m := u.mul_pos _ hz
  have hg := G_pos r
  have hh := u.pos
  have hv := v.pos
  have hw := (flow_weight (strength_nn v.pos.le A)).nn r
  obtain ⟨h₀,h₁,_⟩ := losses_parts hh ρ a L z
  have ht : edgeLoss L h z ≤ 2*T := by unfold edgeLoss T; linarith only [h₀,h₁]
  have ht' : 0 < T := hh.trans_le h₀
  have h₂ : |correction L h A B ρ p z + ρ z.1*b*(H r*G r)| ≤
      B*edgeLoss L h z * flowError (strength A B) r * G r :=
    (v.flow_estimate u.pos u.small (strength_nn v.pos.le A) z hz).2
  have h₃ : |(m-ρ z.1)*b*(H r*G r)| ≤ T*freezeBound A r * D * (poly3 r * G r) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (u.freeze z hz) (q.slope_size _ hz.1) (abs_nonneg _)
      (mul_nonneg ht'.le ((freezeWeight u.Apos.le).nn r))) (primitive_bound r).2.2 (abs_nonneg _)
      (mul_nonneg (mul_nonneg ht'.le ((freezeWeight u.Apos.le).nn r)) q.pos.le)
  have h₄ : s*m*G r = h*correction L h A B ρ p z := u.variation_density _ z hz
  dsimp only
  unfold matchBound
  rw [mul_left_comm (h * losses _ _ _ _ _)]
  apply u.divide_bound hz
  change |s+h*b*H r| * m * G r ≤ _
  rw [← abs_of_pos hm, ← abs_mul, ← abs_of_pos hg, ← abs_mul, abs_of_pos hg,
    show (s+h*b*H r)*m*G r = h*((correction L h A B ρ p z + ρ z.1*b*(H r*G r)) +
      (m-ρ z.1)*b*(H r*G r)) by linarith only [h₄], abs_mul, abs_of_pos hh]
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₂ h₃)) hh.le)
  have h₅ := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ h*B*flowError (strength A B) r*G r by positivity)
  unfold T r at *
  linarith only [h₅]

end Localized
end SinkhornBoundary
