module

public import Formalization.SinkhornBoundary.ProfileFreeze
public import Formalization.SinkhornBoundary.StripGaussian

/-! ## Gaussian row comparison, including both indicator functions -/

@[expose] public section
noncomputable section

open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {c d s R : ℝ}

theorem polynomial_exp (hd : 0 < d) (hs : 0 ≤ s) (j : ℕ) :
    s^j * exp (-d*s) ≤ (j.factorial:ℝ)/d^j := by
  have h := Real.pow_div_factorial_le_exp (d*s) (by positivity) j
  rw [mul_pow,div_le_iff₀ (by positivity)] at h
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem wallEnvelope_gaussian (hc : 0 < c) (hd : 0 < d) :
    ∃ K > 0, ∀ s R : ℝ, 0 ≤ s → 0 ≤ R →
      exp (-c*R^2)*wallEnvelope d s R ≤ K*exp (-(d/2)*s)*exp (-(c/2)*R^2) := by
  let A := ((2:ℕ).factorial : ℝ) / (d/2)^2
  refine ⟨A*exp (d/2)*exp ((d+2)^2/(2*c)),by unfold A; positivity,fun s R hs hR => ?_⟩
  have h₁ : (1+s)^2 * exp (-(d/2)*s) ≤ A*exp (d/2) := by
    have he := mul_le_mul_of_nonneg_right (polynomial_exp (half_pos hd)
      (show 0 ≤ 1+s by positivity) 2) (exp_pos (d/2)).le
    rwa [mul_assoc,← exp_add,show -(d/2)*(1+s)+d/2 = -(d/2)*s by ring] at he
  have h₂ : (1+R)^2 * exp (d*R) * exp (-c*R^2) ≤
      exp ((d+2)^2/(2*c))*exp (-(c/2)*R^2) := by
    apply le_trans _ (exp_linear_gaussian hc (d+2) R)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [show (d+2)*R = R+R+d*R by ring,exp_add,exp_add,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact add_one_le_exp _) 2) (exp_pos _).le
  have hw : (1+s+R)^2 ≤ (1+s)^2*(1+R)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [wallEnvelope,show -d*(s-R) = -(d/2)*s + (-(d/2)*s + d*R) by ring,exp_add,exp_add]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (by positivity))
    (exp_pos _).le).trans
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by unfold A; positivity)) (exp_pos (-(d/2)*s)).le
  linarith only [he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {M : E → E →L[ℝ] E} {v : ℝ → E → ℝ}
  {k : ℕ} {r h : ℝ} {x : E}

def actualPair (U : Set E) (v : ℝ → E → ℝ) (h : ℝ) (x u : E) :=
  v h x * U.indicator (v h) (x+h • u)

def tangentPair (U : Set E) (M : E → E →L[ℝ] E) (h : ℝ) (x u : E) :=
  let a := flatRate U M x
  profile (depth U x/h*a) * ray.indicator (fun w => profile (w*a)) (wallHeight U h x u)

theorem product_distance {a b c d A B : ℝ} (ha : |a| ≤ A) (hd : |d| ≤ B) :
    |a*b-c*d| ≤ A*|b-d| + |a-c| * B := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

namespace NormalLayer

variable (l : NormalLayer U (wallLength U M) r v)
  (m : WallMetric U M c) (q : Tube U k r) (hb : Bornology.IsBounded U)
include l m q hb

theorem pair_comparison :
    ∃ d > 0, ∃ A ≥ 0, ∃ B ≥ 0, ∃ a > 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
      let s := depth U x/h
      let e := |actualPair U v h x u-tangentPair U M h x u|
      e ≤ A*h*wallEnvelope d s ‖u‖ ∨
      (e ≤ B ∧ s ≤ ‖u‖ ∧ |wallHeight U h x u| ≤ a*h*‖u‖^2) := by
  obtain ⟨d,hd,A,hA,he⟩ := l.profile_comparison m q hb
  obtain ⟨B,hB,hv⟩ := l.bound
  obtain ⟨C,hp⟩ := isProfile_profile.abs_bound
  have hC := (abs_nonneg _).trans (hp 0 le_rfl)
  have hB' := zero_le_one.trans hB
  obtain ⟨a,ha,hm⟩ := q.mismatch
  refine ⟨d,hd,B*A+A*C,by positivity,B^2+C^2,by positivity,a,ha,fun h hh x hx u => ?_⟩
  dsimp only
  have hs := div_nonneg (depth_nonneg U x) hh.le
  have hf : 0 < flatRate U M x := m.rate_pos q hx x
  have hu := wallEnvelope_pos d hs (norm_nonneg u)
  by_cases hy : x+h • u ∈ U ↔ 0 ≤ wallHeight U h x u
  · left
    by_cases hw : 0 ≤ wallHeight U h x u
    · have h₁ := he h hh x hx 0 (by simpa) (by simpa [wallHeight])
      simp only [smul_zero,add_zero,norm_zero,wallHeight,inner_zero_right,sub_zero] at h₁
      have h₂ := he h hh x hx u (subset_closure (hy.mpr hw)) hw
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (wallEnvelope_mono hd hs (norm_nonneg u))
        (mul_nonneg hA hh.le))
      simp only [actualPair,tangentPair,indicator_of_mem (hy.mpr hw),
        indicator_of_mem (show wallHeight U h x u ∈ ray from hw)]
      apply (product_distance (hv h hh x) (hp _ (mul_nonneg hw hf.le))).trans
      exact (add_le_add (mul_le_mul_of_nonneg_left h₂ hB')
        (mul_le_mul_of_nonneg_right h₃ hC)).trans_eq (by ring)
    simp only [actualPair,tangentPair,indicator_of_notMem (mt hy.mp hw),
      indicator_of_notMem (show wallHeight U h x u ∉ ray from hw),mul_zero,sub_zero,abs_zero]
    positivity
  right
  refine ⟨?_,hm _ hh _ hx u hy⟩
  apply (abs_sub _ _).trans
  simp only [actualPair,tangentPair,abs_mul,sq]
  apply add_le_add
  · apply mul_le_mul (hv _ hh x) _ (abs_nonneg _) hB'
    by_cases H : x+h • u ∈ U
    · rw [indicator_of_mem H]; exact hv _ hh _
    rw [indicator_of_notMem H,abs_zero]; exact hB'
  apply mul_le_mul (hp _ (mul_nonneg hs hf.le)) _ (abs_nonneg _) hC
  by_cases H : wallHeight U h x u ∈ ray
  · rw [indicator_of_mem H]; exact hp _ (mul_nonneg H hf.le)
  rw [indicator_of_notMem H,abs_zero]; exact hC

theorem dominated_comparison :
    ∃ d > 0, ∃ k > 0, ∃ A ≥ 0, ∃ B ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
      let s := depth U x/h
      exp (-c*‖u‖^2)*|actualPair U v h x u-tangentPair U M h x u| ≤
        exp (-d*s)*(A*h*exp (-(c/2)*‖u‖^2) +
          B*stripGaussian (c/4) k h s (extendedNormal U x) u) := by
  obtain ⟨d,hd,A,hA,B,hB,a,ha,he⟩ := l.pair_comparison m q hb
  have hc := m.cpos
  obtain ⟨K,hK,h⟩ := wallEnvelope_gaussian hc hd
  refine ⟨d/2,half_pos hd,c/(4*a),by positivity,A*K,by positivity,
    B*exp ((d/2)^2/(2*c)),by positivity,fun t ht x hx u => ?_⟩
  dsimp only
  rw [mul_add]
  rcases he _ ht _ hx u with hu|⟨hu,hs,hw⟩
  · apply le_add_of_le_of_nonneg _ (by unfold stripGaussian; positivity)
    apply (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h _ _ (div_nonneg (depth_nonneg U x) ht.le) (norm_nonneg u))
      (mul_nonneg hA ht.le)).trans_eq (by ring)
  apply le_add_of_nonneg_of_le (by positivity)
  apply (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans
  exact (mul_le_mul_of_nonneg_right (strip_gaussian_le hc ha ht (half_pos hd)
    (extendedNormal_unit q.opened q.regular q.ne x) hs hw) hB).trans_eq (by ring)

end NormalLayer
end SinkhornBoundary
