module

public import Formalization.SinkhornBoundary.Damped
public import Formalization.SinkhornBoundary.Cutoff

/-! ## Construction and pointwise estimates for the mixed derivative -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

def block (L h M : ℝ) (k : ℝ → ℝ) :=
  mixedBlock h (amplitude L h k) (amplitude₁ L h k) (edge L h) (edge₁ L h)
    (φ (M*h)) (φ₁ (M*h)) (φ₂ (M*h))

def flow (L h M : ℝ) (k : ℝ → ℝ) :=
  stream h (amplitude L h k) (amplitude₁ L h k) (edge L h) (edge₁ L h)
    (φ (M*h)) (φ₁ (M*h)) (φ₂ (M*h))

def blockError (M r : ℝ) := 229*M*poly3 r^2 + 10*poly3 r
def flowError (M r : ℝ) := blockError M r + |r| * poly3 r

variable {L h M B : ℝ} {k : ℝ → ℝ}

theorem flow_weight (hm : 0 ≤ M) : Weight (flowError M) :=
  (((Weight.const (by positivity : 0 ≤ 229*M)).mul (poly_weight.pow 2)).add
    ((Weight.const (by norm_num : (0:ℝ) ≤ 10)).mul poly_weight)).add
      (Weight.linear.mul poly_weight)

theorem block_bounds {a b c d t r : ℝ} (hm : 0 ≤ M) (hh : 0 < h)
    (hl : h ≤ t) (ht : t ≤ 5) (hp : 0 < B)
    (ha : |a| ≤ B) (hd : |a-d| ≤ B*t) (hb : |b| ≤ B*t) (hc : |c| ≤ 2*B*t) :
    let f := -a*φ₂ (M*h) r + b*φ₁ (M*h) r + c*φ (M*h) r
    |f| * damp (M*h) r ≤ 160*B*poly3 r*G r ∧
    |f + d * (H r * G r)| ≤ B*t*blockError M r*G r := by
  have ht₀ := hh.trans_le hl
  have hj := mul_nonneg hm hh.le
  have hx := poly_pos r
  have hg := G_pos r
  have hu := damp_pos hj r
  have hv := damp_one hj r
  obtain ⟨h₀,h₁,h₂,he⟩ := damped_bounds hj r
  have bound (x y : ℝ) (e : |x| * damp (M*h) r ≤ y) : |x| ≤ y :=
    (le_mul_of_one_le_right (abs_nonneg _) hv).trans e
  have h₃ := mul_le_mul hb (bound _ _ h₁) (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul hc (bound _ _ h₀) (abs_nonneg _) (by positivity)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) hu.le)
    simp only [abs_mul, abs_neg]
    have h₅ := mul_le_mul ha h₂ (by positivity) hp.le
    have h₆ := mul_le_mul hb h₁ (by positivity) (by positivity)
    have h₇ := mul_le_mul hc h₀ (by positivity) (by positivity)
    have h₈ := mul_le_mul_of_nonneg_right ht (show 0 ≤ B*poly3 r*G r by positivity)
    linarith only [h₅,h₆,h₇,h₈]
  · rw [show -a*φ₂ (M*h) r + b*φ₁ (M*h) r + c*φ (M*h) r + d*(H r*G r) =
        (-a*(φ₂ (M*h) r-H r*G r) - (a-d)*(H r*G r)) +
          (b*φ₁ (M*h) r+c*φ (M*h) r) by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans
    rw [abs_mul, abs_neg, abs_mul (a-d), abs_mul b, abs_mul c]
    have h₅ := mul_le_mul ha he (abs_nonneg _) hp.le
    have h₆ := mul_le_mul hd (primitive_bound r).2.2 (abs_nonneg _) (by positivity)
    have h₇ := mul_le_mul_of_nonneg_right hl (show 0 ≤ B*M*poly3 r^2*G r by positivity)
    unfold blockError
    linarith only [h₃,h₄,h₅,h₆,h₇]

namespace CurrentBounds

variable (u : CurrentBounds L B k)
include u

theorem balanced (hL : 0 < L) (hh : 0 < h) (hm : 0 ≤ M) : Balanced L (flow L h M k) :=
  (u.factor h).balanced (edge_factor L h) (damped_primitive (mul_nonneg hm hh.le)) hL hh

theorem block_estimate (hh : 0 < h) (hs : h ≤ 1) (hm : 0 ≤ M)
    (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    let r := disp h z
    |block L h M k z| * damp (M*h) r ≤ 160*B*poly3 r*G r ∧
    |block L h M k z + k z.1 * (H r * G r)| ≤ B*edgeLoss L h z*blockError M r*G r := by
  obtain ⟨ha,hd,hb,hc⟩ := u.coefficients hh z hz
  obtain ⟨hl,ht⟩ := edgeLoss_bounds hh hs z hz
  have e := block_bounds (r := disp h z) hm hh hl ht u.pos ha hd hb hc
  dsimp only at e ⊢
  have he : block L h M k z =
      -(amplitude L h k z.1 * edge L h z.2) * φ₂ (M*h) (disp h z) +
      (amplitude L h k z.1 * (h * edge₁ L h z.2) - h * amplitude₁ L h k z.1 * edge L h z.2) *
        φ₁ (M*h) (disp h z) +
      (h * amplitude₁ L h k z.1 * (h * edge₁ L h z.2)) * φ (M*h) (disp h z) := by
    dsimp only [block, mixedBlock, disp]
    ring
  rw [he]
  exact e

theorem flow_estimate (hh : 0 < h) (hs : h ≤ 1) (hm : 0 ≤ M)
    (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    let r := disp h z
    |flow L h M k z| * damp (M*h) r ≤ 160*B*poly3 r*G r ∧
    |flow L h M k z + k z.1 * (H r * G r)| ≤ B*edgeLoss L h z*flowError M r*G r := by
  let r := disp h z
  obtain ⟨h₀,h₁⟩ := u.block_estimate hh hs hm z hz
  obtain ⟨h₂,h₃⟩ := u.block_estimate hh hs hm z.swap ⟨hz.2,hz.1⟩
  have e₁ : edgeLoss L h z.swap = edgeLoss L h z := by
    simp only [edgeLoss, Prod.fst_swap, Prod.snd_swap]; ring
  have e₂ : H (-r) = -H r := by unfold H; ring
  have e₃ := poly_weight.even r
  have e₄ : damp (M*h) (-r) = damp (M*h) r := by rw [damp,damp,e₃]
  have e₅ : blockError M (-r) = blockError M r := by rw [blockError,blockError,e₃]
  rw [disp_swap, e₄, e₃, G_even] at h₂
  rw [disp_swap, e₂, G_even, e₁, e₅, Prod.fst_swap] at h₃
  have he : flow L h M k z = (block L h M k z - block L h M k z.swap)/2 := rfl
  dsimp only
  rw [he]
  have hj := u.pos
  have hg := G_pos r
  have hp := poly_pos r
  constructor
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₄ := mul_le_mul_of_nonneg_right (abs_sub (block L h M k z) (block L h M k z.swap))
      (damp_pos (mul_nonneg hm hh.le) r).le
    unfold r at *
    linarith only [h₀,h₂,h₄]
  have ht := (edgeLoss_bounds hh hs z hz).1
  have hl : |k z.2 - k z.1| ≤ B*(edgeLoss L h z*|r|) := by
    apply (u.lip z hz).trans
    rw [disp_dist hh]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (abs_nonneg _)) hj.le
  have h₄ := mul_le_mul hl (primitive_bound r).2.2 (abs_nonneg _)
    (mul_nonneg hj.le (mul_nonneg (hh.le.trans ht) (abs_nonneg _)))
  rw [← abs_mul, abs_le] at h₄
  rw [abs_le] at h₁ h₃ ⊢
  unfold flowError
  unfold r at *
  constructor <;> linarith only [h₁,h₃,h₄]

end CurrentBounds
end SinkhornBoundary
