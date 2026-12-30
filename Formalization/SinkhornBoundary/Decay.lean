module

public import Formalization.SinkhornBoundary.Profile

/-! ## Exponential localization of the half-line fixed point

The nth pair of iterations starting at zero has a weighted bound growing
at most geometrically in n. The ordinary sup error decreases geometrically.
Choosing n proportional to the distance from the boundary gives exponential
decay, without any initial integrability assumption on the solution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped NNReal BoundedContinuousFunction

namespace SinkhornBoundary

theorem exp_error {x u : ℝ} (hu : 0 ≤ u) (hx : x ≤ u) :
    |exp x - 1| ≤ exp u * |x| := by
  have he : 1 ≤ exp u := one_le_exp_iff.mpr hu
  have h := add_one_le_exp x
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h₁
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right he (abs_nonneg x), neg_le_abs x]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self x) (exp_pos x).le,
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (abs_nonneg x)]

theorem log_error_bound {z d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hz : d ≤ z) :
    |log z| ≤ |z-1| / d := by
  have hp := hd.trans_le hz
  have hneg := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hneg
  rw [abs_le, neg_le]
  constructor
  · apply hneg.trans
    rw [show z⁻¹ - 1 = (1-z)/z by field_simp]
    apply le_trans (div_le_div_of_nonneg_right (show 1-z ≤ |z-1| by
      linarith [neg_le_abs (z-1)]) hp.le)
    gcongr
  · exact (Real.log_le_sub_one_of_pos hp).trans
      ((le_abs_self _).trans (le_div_self (abs_nonneg _) hd hd'))

theorem gaussian_weight (x y c : ℝ) :
    G (x-y) * exp (-c*y) = exp (c^2/4) * exp (-c*x) * G (x-c/2-y) := by
  unfold G
  rw [div_mul_eq_mul_div, ← Real.exp_add, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem G_shift_int (x : ℝ) : Integrable (fun y => G (x-y)) :=
  (integrable_comp_sub_left _ x (μ := volume)).mpr G_int

theorem G_shift_mass (x : ℝ) : ∫ y, G (x-y) = 1 :=
  (integral_sub_left_eq_self G volume x).trans G_mass

theorem row_weight_bound {φ : ℝ → ℝ} {x c A : ℝ} (hc : 0 ≤ c) (hA : 1 ≤ A)
    (hi : IntegrableOn (fun y => G (x-y) * φ y) (Ici 0))
    (hb : ∀ y, 0 ≤ y → |φ y-1| ≤ A * exp (-c*y)) :
    |(∫ y in Ici (0:ℝ), G (x-y) * φ y) - 1| ≤ A * exp (c^2/4) * exp (-c*x) := by
  let F := (Ici (0:ℝ)).indicator (fun y => G (x-y) * φ y)
  let C := A * exp (c^2/4) * exp (-c*x)
  have hF : Integrable F := hi.integrable_indicator measurableSet_Ici
  have hg := (G_shift_int (x-c/2)).const_mul C
  have hp (y : ℝ) : |F y - G (x-y)| ≤ C * G (x-c/2-y) := by
    have h : C * G (x-c/2-y) = G (x-y) * (A * exp (-c*y)) := by
      unfold C
      rw [mul_left_comm (G _) A, gaussian_weight]
      ring
    rw [h]
    by_cases hy : 0 ≤ y
    · rw [show F y = G (x-y) * φ y from indicator_of_mem hy _, ← mul_sub_one,
        abs_mul, abs_of_pos (G_pos _)]
      exact mul_le_mul_of_nonneg_left (hb y hy) (G_pos _).le
    · rw [show F y = 0 from indicator_of_notMem hy _, zero_sub, abs_neg, abs_of_pos (G_pos _)]
      exact le_mul_of_one_le_right (G_pos _).le (one_le_mul_of_one_le_of_one_le hA
        (one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) (le_of_not_ge hy))))
  have hi' : Integrable (fun y => F y - G (x-y)) := hF.sub (G_shift_int x)
  have h₁ := integral_mono hi'.norm hg
    (fun y => by simpa only [Real.norm_eq_abs] using hp y)
  have h₂ := (norm_integral_le_integral_norm (μ := volume)
    (fun y => F y - G (x-y))).trans h₁
  rw [integral_sub hF (G_shift_int x), G_shift_mass, integral_const_mul, G_shift_mass,
    mul_one, Real.norm_eq_abs] at h₂
  unfold F at h₂
  rwa [integral_indicator measurableSet_Ici] at h₂

namespace ProfileIteration

open Overlap

abbrev p := (Strip.halfLine zero_lt_one).overlap

variable {l u : ℝ}

def T (h : l ≤ u) : Box ℝ l u → Box ℝ l u :=
  p.step h (continuous_const (y := (1:ℝ))) (fun _ => zero_lt_one)

theorem Z_lower (f : Box ℝ l u) (x : ℝ) :
    (p.k * p.m) * exp l ≤ Z (volume.restrict (Ici 0)) (Strip.halfLine zero_lt_one).K f x := by
  apply le_trans (mul_le_mul_of_nonneg_right (p.mass_lower x) (exp_pos _).le)
  rw [← integral_mul_const]
  exact integral_mono ((p.int x).mul_const _) (p.row_int (val_cont f).rexp (exp_bound f) x)
    fun y => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (f y).property.1) (p.nonneg x y)

def localized (f : Box ℝ l u) (D : ℝ) : Prop :=
  ∀ x, 0 ≤ x → |val f x| ≤ D * exp (-x)

theorem propagation (hl : l ≤ 0) (hu : 0 ≤ u) :
    ∃ R ≥ 1, ∀ (f : Box ℝ l u) (D : ℝ), 1 ≤ D → localized f D →
      localized (T (hl.trans hu) f) (D * R) := by
  let d := min 1 ((p.k*p.m)*exp l)
  have hd : 0 < d := lt_min zero_lt_one (mul_pos (mul_pos p.kpos p.mpos) (exp_pos _))
  let R := 1 + exp u * exp (1/4) / d
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R, hR, ?_⟩
  intro f D hD hf x hx
  let s := Strip.halfLine zero_lt_one
  let z := Z (volume.restrict (Ici 0)) s.K f x
  have hz : d ≤ z := (min_le_right _ _).trans (Z_lower f x)
  have hi : IntegrableOn (fun y => G (x-y) * exp (val f y)) (Ici 0) := by
    have hi' := p.row_int (val_cont f).rexp (exp_bound f) x
    change Integrable (fun y => s.K x y * exp (val f y)) _ at hi'
    simpa only [IntegrableOn, Strip.K, s.fix x hx, gaussian_one] using hi'
  have hrow : |z - 1| ≤ (exp u * D) * exp (1/4) * exp (-x) := by
    have h := row_weight_bound (φ := fun y => exp (val f y)) zero_le_one
      (one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hu) hD) hi
      (fun y hy => by
        rw [neg_one_mul, mul_assoc]
        exact (exp_error hu (f y).property.2).trans
          (mul_le_mul_of_nonneg_left (hf y hy) (exp_pos _).le))
    simpa only [z, Z, row, Strip.K, s.fix x hx, gaussian_one, one_pow, neg_one_mul] using h
  have hlog := (log_error_bound hd (min_le_left _ _) hz).trans
    (div_le_div_of_nonneg_right hrow hd.le)
  have hpos : 0 ≤ D*R*exp (-x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (exp_pos _).le
  change |max l (min u ((val f x + log 1 - log z)/2))| ≤ _
  rw [log_one, abs_le]
  have h₁ := abs_le.mp (hf x hx)
  have h₂ := abs_le.mp hlog
  have he : D*R*exp (-x) = D*exp (-x) + exp u * D * exp (1/4) * exp (-x)/d := by
    unfold R; ring
  constructor
  · apply le_max_of_le_right
    exact le_min (by linarith) (by linarith)
  · exact max_le (by linarith) (min_le_of_right_le (by linarith))

theorem interpolate {R q M : ℝ} {v : ℝ → ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hq' : q < 1)
    (hM : 0 ≤ M) (hb : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      |v x| ≤ R^n * exp (-x) + q^n * M) :
    ∃ c > 0, ∃ A > 0, ∀ x, 0 ≤ x → |v x| ≤ A * exp (-c*x) := by
  let a := log R
  let b := -log q
  have ha : 0 ≤ a := log_nonneg hR
  have hb₀ : 0 < b := neg_pos.mpr (log_neg hq hq')
  let c := b / (a+b)
  have hab := add_pos_of_nonneg_of_pos ha hb₀
  have hc : 0 < c := div_pos hb₀ hab
  refine ⟨c, hc, 1 + exp b*M, by positivity, fun x hx => ?_⟩
  let n := ⌊x/(a+b)⌋₊
  have hn : (n:ℝ) ≤ x/(a+b) := Nat.floor_le (div_nonneg hx hab.le)
  have hn' : x/(a+b) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : (a+b) * (x/(a+b)) = x := mul_div_cancel₀ _ hab.ne'
  have hc' : c*x = b * (x/(a+b)) := by unfold c; ring
  have h₁ : R^n * exp (-x) ≤ exp (-c*x) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hR), ← Real.exp_nat_mul, ← exp_add, exp_le_exp]
    change n*a + -x ≤ _
    linarith [mul_le_mul_of_nonneg_left hn ha]
  have h₂ : q^n ≤ exp b * exp (-c*x) := by
    rw [← Real.exp_log hq, ← Real.exp_nat_mul, ← exp_add, exp_le_exp]
    rw [show log q = -b by unfold b; ring]
    linarith [mul_lt_mul_of_pos_left hn' hb₀]
  linarith only [hb n x hx, h₁, mul_le_mul_of_nonneg_right h₂ hM]

theorem fixed_decay (hl : l ≤ 0) (hu : 0 ≤ u) (f : Box ℝ l u)
    (hf : Function.IsFixedPt (T (hl.trans hu)) f) :
    ∃ c > 0, ∃ A > 0, ∀ x, 0 ≤ x → |val f x| ≤ A * exp (-c*x) := by
  let g : Box ℝ l u := BoundedContinuousFunction.const ℝ ⟨0, hl, hu⟩
  let S := (T (hl.trans hu))^[2]
  have hS : ∃ k : ℝ≥0, ContractingWith k S :=
    p.contracting (hl.trans hu) (continuous_const (y := (1:ℝ))) (fun _ => zero_lt_one)
  obtain ⟨k, hk⟩ := hS
  obtain ⟨R, hR, hprop⟩ := propagation hl hu
  have hR' := one_le_mul_of_one_le_of_one_le hR hR
  let q := max (k:ℝ) (1/2)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)
  have hq' : q < 1 := max_lt (NNReal.coe_lt_one.mpr hk.1) (by norm_num)
  apply interpolate hR' hq hq' (dist_nonneg (x := f) (y := g))
  intro n x hx
  have hloc : localized (S^[n] g) ((R*R)^n) := by
    induction n with
    | zero =>
      intro y _
      change |(0:ℝ)| ≤ _
      rw [abs_zero, pow_zero, one_mul]; exact (exp_pos _).le
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      have hp := one_le_pow₀ (n := n) hR'
      exact hprop _ _ (one_le_mul_of_one_le_of_one_le hp hR) (hprop _ _ hp ih)
  have hdist := (hk.toLipschitzWith.iterate n).dist_le_mul f g
  have hfix : S^[n] f = f := ((hf.iterate 2).iterate n).eq
  rw [hfix, NNReal.coe_pow] at hdist
  have h₁ : |val f x - val (S^[n] g) x| ≤ q^n * dist f g := by
    rw [← Real.dist_eq]
    refine (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := S^[n] g) x).trans
      (hdist.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.coe_nonneg (le_max_left _ _) _)
      dist_nonneg
  linarith only [abs_sub_abs_le_abs_sub (val f x) (val (S^[n] g) x), hloc x hx, h₁]

end ProfileIteration

namespace IsProfile

variable {m : ℝ → ℝ}

theorem log_decay (hm : IsProfile m) :
    ∃ c > 0, ∃ A > 0, ∀ x, 0 ≤ x → |log (m x)| ≤ A * exp (-c*x) := by
  let s := Strip.halfLine zero_lt_one
  obtain ⟨A, hA, B, _, hb⟩ := hm.bounds
  have h₁ : 0 < min A 1 := lt_min hA zero_lt_one
  have h₂ : 1 ≤ max B 1 := le_max_right _ _
  have hl := log_nonpos h₁.le (min_le_right _ _)
  have hu := log_nonneg h₂
  have hh (x : ℝ) : min A 1 ≤ m (s.center x) ∧ m (s.center x) ≤ max B 1 :=
    ⟨(min_le_left _ _).trans (hb _ (s.mem x)).1, (hb _ (s.mem x)).2.trans (le_max_left _ _)⟩
  have he := s.extend hm.scaling
  have hf := s.overlap.logs_fixed (continuous_const (y := (1:ℝ))) (fun _ => zero_lt_one) h₁
    ((min_le_right _ _).trans h₂) he hh
  obtain ⟨c, hc, C, hC, h⟩ := ProfileIteration.fixed_decay hl hu _ hf
  refine ⟨c, hc, C, hC, fun x hx => ?_⟩
  have hx' := h x hx
  change |log (m (s.center x))| ≤ _ at hx'
  rwa [s.fix x hx] at hx'

theorem decay (hm : IsProfile m) :
    ∃ c > 0, ∃ A > 0, ∀ x, 0 ≤ x → |m x-1| ≤ A * exp (-c*x) := by
  obtain ⟨c, hc, C, hC, h⟩ := hm.log_decay
  refine ⟨c, hc, exp C * C, by positivity, fun x hx => ?_⟩
  have hl : log (m x) ≤ C := (le_abs_self _).trans ((h x hx).trans
    (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hx))))
  have he := exp_error hC.le hl
  rw [exp_log (hm.pos x hx)] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le)

theorem log_moment_integrable (hm : IsProfile m) (n : ℕ) :
    IntegrableOn (fun x => x^n * log (m x)) (Ici 0) := by
  obtain ⟨c, hc, C, _, h⟩ := hm.log_decay
  have hs : (-1:ℝ) < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi : IntegrableOn (fun x : ℝ => x^n * exp (-c*x)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hc
  have hl : ContinuousOn (fun x => log (m x)) (Ici 0) :=
    hm.cont.log fun x hx => (hm.pos x hx).ne'
  refine (hi.const_mul C).mono'
    (((continuousOn_id.pow n).mul hl).aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (show 0 ≤ x from hx) n)]
  linarith only [mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (show 0 ≤ x from hx) n)]

end IsProfile

def logMoment (n : ℕ) := ∫ x in Ici (0:ℝ), x^n * log (profile x)
def C := logMoment 0
def C₁ := logMoment 1
def C₂ := logMoment 2

end SinkhornBoundary
