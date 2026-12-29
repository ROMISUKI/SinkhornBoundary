module

public import Formalization.NonAffineSinkhorn.Split
public import Formalization.NonAffineSinkhorn.Skew

/-! Two envelopes for a perturbed half-space. The continuous part of the
zero-extended profile is estimated by the decaying derivative. For the
jump at zero we rescale the normal variable a second time, so that the
majorant is integrable even after division by the strip width. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module SinkhornBoundary
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn.Slice

variable {m : ℝ → ℝ} {K L s h : ℝ}

theorem decay_lip (hm : IsProfile m) :
    ∃ c > 0, ∃ D > 0, ∀ x y a : ℝ, 0 ≤ x → 0 ≤ y → a ≤ x → a ≤ y →
      |m x - m y| ≤ D * exp (-c*a) * |x-y| := by
  obtain ⟨c,hc,D,hD,hd⟩ := hm.derivative_decay
  refine ⟨c,hc,D,hD,?_⟩
  intro x y a hx hy hax hay
  let S := Ici (max 0 a)
  have hS : S ⊆ ray := Ici_subset_Ici.mpr (le_max_left _ _)
  have h₁ (z : ℝ) (hz : z ∈ S) : ‖-flux m z * m z‖ ≤ D * exp (-c*a) := by
    have he := hd z (hS hz)
    rw [(hm.hasDeriv z (hS hz)).derivWithin (uniqueDiffOn_Ici _ z (hS hz))] at he
    rw [Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ((le_max_right _ _).trans (mem_Ici.mp hz))
        (neg_nonpos.mpr hc.le))) hD.le)
    linarith only [he, abs_nonneg (m z-1), abs_nonneg (flux m z)]
  exact (convex_Ici (max 0 a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => -flux m z * m z) (fun z hz => (hm.hasDeriv z (hS hz)).mono hS)
    h₁ (max_le hy hay) (max_le hx hax)

theorem quadratic_exp {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t^2 ≤ (2/a^2)*exp (a*t) := by
  have h := pow_div_factorial_le_exp (a*t) (mul_nonneg ha.le ht) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a^2)]
  linarith only [h]

theorem regular_bound (hm : IsProfile m) (hK : 0 ≤ K) (L : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ s r h u v : ℝ, 0 ≤ s → 0 ≤ r → 0 < h → 0 ≤ u → 0 ≤ v →
      s-L*r ≤ u → s-L*r ≤ v → |u-v| ≤ K*h*(s+r)^2 →
      |(m u-m v)/h| * exp (-r^2) ≤ C * exp (-c*s) * exp (-(1/2)*r^2) := by
  obtain ⟨a,ha,D,hD,hd⟩ := decay_lip hm
  let c := a/2
  have hc : 0 < c := half_pos ha
  let b := a*L+c
  refine ⟨c,hc,D*(K+1)*(2/c^2)*exp (b^2/2),by positivity,?_⟩
  intro t r h u v ht hr hh hu hv hu' hv' he
  have he' : |u-v| ≤ (K+1)*h*((2/c^2)*exp (c*(t+r))) :=
    he.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hh.le)
      (quadratic_exp hc (add_nonneg ht hr)) (sq_nonneg _) (by positivity))
  rw [abs_div, abs_of_pos hh]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    ((hd u v _ hu hv hu' hv').trans (mul_le_mul_of_nonneg_left he' (by positivity))) hh.le)
      (exp_pos _).le).trans
  calc
    _ = D*(K+1)*(2/c^2) * exp (-c*t + (b*r-r^2)) := by
      rw [show -c*t + (b*r-r^2) = -a*(t-L*r)+c*(t+r)+ -r^2 by unfold b c; ring,
        exp_add, exp_add]
      field_simp
    _ ≤ _ := by
      rw [mul_assoc _ (exp (b^2/2)), mul_assoc _ _ (exp (-(1/2)*r^2)), ← exp_add, ← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
      linarith only [Local.linear_gauss r b zero_lt_one]

theorem jump_bound (hK : 0 ≤ K) (L : ℝ) :
    ∃ C > 0, ∀ s r R q : ℝ, 0 ≤ s → 0 ≤ r → r^2 ≤ R → s ≤ L*r → |q| ≤ K*(s+r)^2 →
      exp (-R) ≤ C * exp (-s) * exp (-(1/2)*R) * (1+q^2)⁻¹ := by
  let b := 2+3*L
  let D := 1+(K*2)^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*exp (b^2/2),by positivity,?_⟩
  intro t r R q ht hr hR hu hv
  have he : |q| ≤ K*2 * exp (t+r) := by
    rw [mul_assoc]
    simpa using hv.trans (mul_le_mul_of_nonneg_left (quadratic_exp one_pos (add_nonneg ht hr)) hK)
  have hf := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow, sq (exp _), ← exp_add, ← two_mul] at hf
  have hg : 1+q^2 ≤ D * exp (2*(t+r)) := by
    unfold D
    rw [add_mul, one_mul]
    exact add_le_add (one_le_exp (by positivity)) hf
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1+q^2)]
  apply (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans
  rw [mul_left_comm, mul_assoc D, mul_assoc D, ← exp_add, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hD.le
  have hl := Local.linear_gauss r b zero_lt_one
  unfold b at hl ⊢
  linarith only [hl,hu,hR]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def flag (U : Set E) := U.indicator (fun _ => (1:ℝ))
def face (n : E) (s : ℝ) := {r | ⟪n,r⟫ ≤ s}
def jump (n : E) (s : ℝ) (U : Set E) (r : E) := flag (face n s) r - flag U r
def regular (m : ℝ → ℝ) (n : E) (s : ℝ) (t : E → ℝ) (r : E) :=
  m (max 0 (s-⟪n,r⟫)) - m (t r)

structure Control (n : E) (U : Set E) (t : E → ℝ) (s h K L : ℝ) : Prop where
  unit : ‖n‖ = 1
  pos : ∀ r, 0 ≤ t r
  off : ∀ r ∉ U, t r = 0
  lower : ∀ r, s-L*‖r‖ ≤ t r
  near : ∀ r, |max 0 (s-⟪n,r⟫) - t r| ≤ K*h*(s+‖r‖)^2
  strip : ∀ r, jump n s U r ≠ 0 → s ≤ L*‖r‖ ∧ |s-⟪n,r⟫| ≤ K*h*(s+‖r‖)^2

variable {n : E} {U : Set E} {t : E → ℝ}

theorem separate (hoff : ∀ r ∉ U, t r = 0) (m : ℝ → ℝ) (s : ℝ) (n r : E) :
    raised m (s-⟪n,r⟫) - U.indicator (fun y => m (t y)) r =
      regular m n s t r + m 0 * jump n s U r := by
  have he : raised m (s-⟪n,r⟫) = m (max 0 (s-⟪n,r⟫)) + m 0 * (flag (face n s) r - 1) := by
    unfold raised flag
    by_cases h : ⟪n,r⟫ ≤ s
    · rw [indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr h)),
        indicator_of_mem (show r ∈ face n s from h), max_eq_right (sub_nonneg.mpr h)]
      ring
    rw [indicator_of_notMem (show s-⟪n,r⟫ ∉ Ici 0 from fun a => h (sub_nonneg.mp a)),
      indicator_of_notMem (show r ∉ face n s from h), max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]
    ring
  rw [he, regular, jump]
  unfold flag
  by_cases h : r ∈ U
  · rw [indicator_of_mem h, indicator_of_mem h]
    ring
  rw [indicator_of_notMem h, indicator_of_notMem h, hoff _ h]
  ring

theorem jump_le (s : ℝ) (n r : E) (U : Set E) : |jump n s U r| ≤ 1 := by
  simp only [jump, flag, indicator]
  split_ifs <;> norm_num

theorem regular_dom (hm : IsProfile m) (hK : 0 ≤ K) (hL : 1 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {n : E} {U t s h}, 0 ≤ s → 0 < h → Control n U t s h K L →
      ∀ r, ‖regular m n s t r / h * weight r‖ ≤ C * exp (-c*s) * exp (-(1/2)*‖r‖^2) := by
  obtain ⟨c,hc,C,hC,h⟩ := regular_bound hm hK L
  refine ⟨c,hc,C,hC,?_⟩
  intro n U t s h' hs hh H r
  have hu : ⟪n,r⟫ ≤ L*‖r‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (H.unit.le.trans hL) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, weight, abs_of_pos (exp_pos _)]
  exact h s ‖r‖ h' _ _ hs (norm_nonneg _) hh (le_max_left _ _) (H.pos _)
    ((sub_le_sub_left hu _).trans (le_max_right _ _)) (H.lower _) (H.near _)

def stripKernel (n : E) (U : Set E) (s h : ℝ) (x : E) (q : ℝ) :=
  jump n s U (point n x (s+h*q)) * weight x * exp (-(s+h*q)^2)

theorem strip_dom (hK : 0 ≤ K) (L : ℝ) :
    ∃ C > 0, ∀ {n : E} {U t s h}, 0 ≤ s → 0 < h → Control n U t s h K L →
      ∀ x q, ‖stripKernel n U s h x q‖ ≤ C * exp (-s) * exp (-(1/2)*‖x‖^2) * (1+q^2)⁻¹ := by
  obtain ⟨C,hC,hb⟩ := jump_bound hK L
  refine ⟨C,hC,?_⟩
  intro n U t s h hs hh H x q
  let z := s+h*q
  let r := point n x z
  have he : ⟪n,r⟫ = z := projection H.unit _ _
  change ‖jump n s U r * weight x * exp (-z^2)‖ ≤ _
  by_cases h₀ : jump n s U r = 0
  · rw [h₀, zero_mul, zero_mul, norm_zero]
    positivity
  obtain ⟨hs',hq⟩ := H.strip r h₀
  rw [he, show s-z = -(h*q) by unfold z; ring, abs_neg, abs_mul, abs_of_pos hh,
    mul_comm K, mul_assoc] at hq
  have hr : ‖r‖^2 ≤ ‖x‖^2 + z^2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (energy H.unit _ _)
  have hd := hb _ _ _ q hs (norm_nonneg _) hr hs' (le_of_mul_le_mul_left hq hh)
  rw [Real.norm_eq_abs, weight, mul_assoc, ← exp_add, ← neg_add, abs_mul, abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_left (exp_pos _).le (jump_le _ _ _ _)).trans
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [sq_nonneg z])) (by positivity)) (by positivity))

end NonAffineSinkhorn.Slice
