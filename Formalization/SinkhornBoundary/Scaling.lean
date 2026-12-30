module

public import Formalization.SinkhornBoundary.Contraction

/-! ## Scaling without clipping

For a positive kernel we first solve on any logarithmic box. A local
estimate for the integral of the scaling and an estimate of the row tails
give a single box that works for a family of kernels.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace SinkhornBoundary

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X} {K : X → X → ℝ} {ρ a b : X → ℝ}

structure Scales (μ : Measure X) (K : X → X → ℝ) (ρ a : X → ℝ) : Prop where
  cont : Continuous a
  pos : ∀ x, 0 < a x
  eq : ∀ x, a x * row μ K a x = ρ x

namespace Overlap

variable [OpensMeasurableSpace X] (p : Overlap μ K)
  {A B c C : ℝ}

include p in
theorem clipped (hc : Continuous ρ) (hr : ∀ x, 0 < ρ x)
    (ha : 0 < A) (hab : A ≤ B) :
    ∃ a : X → ℝ, Continuous a ∧ (∀ x, A ≤ a x ∧ a x ≤ B) ∧
      (∀ x, A < a x → a x * row μ K a x ≤ ρ x) ∧
      (∀ x, a x < B → ρ x ≤ a x * row μ K a x) := by
  have h := Real.log_le_log ha hab
  have hb := ha.trans_le hab
  let : Nonempty (Box X (log A) (log B)) :=
    ⟨BoundedContinuousFunction.const X ⟨log A, le_rfl, h⟩⟩
  obtain ⟨r, hr'⟩ := p.contracting h hc hr
  let f := hr'.fixedPoint _
  have hfix : p.step h hc hr f = f := hr'.isFixedPt_fixedPoint_iterate
  have hval (x : X) : val f x = max (log A) (min (log B)
      ((val f x + log (ρ x) - log (Z μ K f x)) / 2)) :=
    congrArg (fun g => val g x) hfix.symm
  refine ⟨fun x => exp (val f x), (val_cont f).rexp, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact ⟨(log_le_iff_le_exp ha).mp (f x).property.1,
      (le_log_iff_exp_le hb).mp (f x).property.2⟩
  · change exp (val f x) * Z μ K f x ≤ ρ x
    have hlt := (log_lt_iff_lt_exp ha).mpr hx
    rw [← log_le_log_iff (mul_pos (exp_pos _) (p.Z_pos f x)) (hr x),
      log_mul (exp_pos _).ne' (p.Z_pos f x).ne', log_exp]
    have := hval x
    grind
  · change ρ x ≤ exp (val f x) * Z μ K f x
    have hlt := (lt_log_iff_exp_lt hb).mpr hx
    rw [← log_le_log_iff (hr x) (mul_pos (exp_pos _) (p.Z_pos f x)),
      log_mul (exp_pos _).ne' (p.Z_pos f x).ne', log_exp]
    have := hval x
    grind

def logs (ha : Continuous a) (hA : 0 < A) (h : ∀ x, A ≤ a x ∧ a x ≤ B) :
    Box X (log A) (log B) :=
  let f : C(X, Icc (log A) (log B)) := ⟨fun x => ⟨log (a x),
    log_le_log hA (h x).1, log_le_log (hA.trans_le (h x).1) (h x).2⟩,
      (ha.log fun x => (hA.trans_le (h x).1).ne').subtype_mk _⟩
  BoundedContinuousFunction.mkOfBound f (log B-log A) (by
    intro x y
    change dist (f x).val (f y).val ≤ _
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(f x).property.1, (f x).property.2, (f y).property.1,
      (f y).property.2])

theorem logs_fixed (hc : Continuous ρ) (hr : ∀ x, 0 < ρ x)
    (hA : 0 < A) (hAB : A ≤ B) (ha : Scales μ K ρ a) (h : ∀ x, A ≤ a x ∧ a x ≤ B) :
    Function.IsFixedPt (p.step (log_le_log hA hAB) hc hr) (logs ha.cont hA h) := by
  let f := logs ha.cont hA h
  have he (x : X) : exp (val f x) = a x := Real.exp_log (ha.pos x)
  have hz (x : X) : Z μ K f x = row μ K a x := by unfold Z; rw [funext he]
  change p.step _ hc hr f = f
  ext x
  change max (log A) (min (log B) ((val f x + log (ρ x) - log (Z μ K f x)) / 2)) = val f x
  have hv : val f x = log (a x) := rfl
  have hm : log (ρ x) = val f x + log (Z μ K f x) := by
    rw [hv, ← log_mul (ha.pos x).ne' (p.Z_pos f x).ne', hz, ha.eq]
  rw [hm, show (val f x + (val f x + log (Z μ K f x)) - log (Z μ K f x))/2 =
    val f x by ring, val, min_eq_right (f x).property.2, max_eq_right (f x).property.1]

include p in
theorem unique_box (hc : Continuous ρ) (hr : ∀ x, 0 < ρ x)
    (hA : 0 < A) (hAB : A ≤ B) (ha : Scales μ K ρ a) (hb : Scales μ K ρ b)
    (ha' : ∀ x, A ≤ a x ∧ a x ≤ B) (hb' : ∀ x, A ≤ b x ∧ b x ≤ B) : a = b := by
  obtain ⟨r, h⟩ := p.contracting (log_le_log hA hAB) hc hr
  have he := h.fixedPoint_unique' ((p.logs_fixed hc hr hA hAB ha ha').iterate 2)
    ((p.logs_fixed hc hr hA hAB hb hb').iterate 2)
  funext x
  have he' : log (a x) = log (b x) := congrArg (fun g => val g x) he
  exact log_injOn_pos (ha.pos x) (hb.pos x) he'

theorem lower_of_upper (ha : Scales μ K ρ a) (hl : ∀ x, c ≤ ρ x)
    (hu : ∀ x, a x ≤ B) (hB : 0 < B) (x : X) : c / (p.U * B) ≤ a x := by
  have hhi (y : X) : |a y| ≤ B := by rw [abs_of_pos (ha.pos y)]; exact hu y
  have hk : row μ K a x ≤ p.U * B := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (p.upper x) hB.le)
    rw [← integral_mul_const]
    exact integral_mono (p.row_int ha.cont hhi x) ((p.int x).mul_const B)
      fun y => mul_le_mul_of_nonneg_left (hu y) (p.nonneg x y)
  rw [div_le_iff₀ (mul_pos p.Upos hB)]
  exact (hl x).trans ((ha.eq x).symm.trans_le (mul_le_mul_of_nonneg_left hk (ha.pos x).le))

include p in
theorem unique (hc : Continuous ρ) (hc₀ : 0 < c) (hl : ∀ x, c ≤ ρ x)
    (ha : Scales μ K ρ a) (hb : Scales μ K ρ b)
    (ha' : ∃ A, ∀ x, a x ≤ A) (hb' : ∃ B, ∀ x, b x ≤ B) : a = b := by
  obtain ⟨A, hA⟩ := ha'
  obtain ⟨B, hB⟩ := hb'
  let D := max 1 (max A B)
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₁ (x : X) : a x ≤ D := (hA x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ (x : X) : b x ≤ D := (hB x).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact p.unique_box hc (fun x => hc₀.trans_le (hl x))
    (lt_min hd (div_pos hc₀ (mul_pos p.Upos hd))) (min_le_left _ _) ha hb
    (fun x => ⟨(min_le_right _ _).trans (p.lower_of_upper ha hl h₁ hd x), h₁ x⟩)
    (fun x => ⟨(min_le_right _ _).trans (p.lower_of_upper hb hl h₂ hd x), h₂ x⟩)

/-- Control large values on a patch by lower comparison of the rows on
that patch. This argument is independent of the size of the domain. -/
theorem patch_estimate (ha : Continuous a) (ha₀ : ∀ x, 0 ≤ a x) (ha₁ : ∀ x, a x ≤ B)
    (hB : 0 < B) (hh : ∀ x, 1 < a x → a x * row μ K a x ≤ C)
    {ε η : ℝ} (hη : 0 < η) (x : X) (S : Set X) (hS : MeasurableSet S)
    (hout : ∫ y in Sᶜ, K x y ∂μ ≤ ε)
    (hin : ∀ y ∈ S, ∀ t ∈ S, η * K x t ≤ K y t) :
    row μ K a x ≤ max p.U (C/η) + ε * B := by
  have hhi (y : X) : |a y| ≤ B := by rw [abs_of_nonneg (ha₀ y)]; exact ha₁ y
  have i := p.row_int ha hhi
  unfold row
  rw [← integral_add_compl hS (i x)]
  apply add_le_add
  · let W := ∫ y in S, K x y * a y ∂μ
    by_cases hw : W ≤ C/η
    · exact hw.trans (le_max_right _ _)
    have hs (y : X) (hy : y ∈ S) : a y ≤ 1 := by
      have hy₁ : η * W ≤ row μ K a y := by
        unfold W row
        rw [← integral_const_mul]
        refine le_trans (setIntegral_mono_on ((i x).integrableOn.const_mul η)
          (i y).integrableOn hS ?_) (setIntegral_le_integral (i y) ?_)
        · intro t ht
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hin y hy t ht) (ha₀ t)
        · filter_upwards with t
          exact mul_nonneg (p.nonneg _ _) (ha₀ t)
      by_contra! hy'
      have hy₂ : 0 ≤ row μ K a y :=
        integral_nonneg fun t => mul_nonneg (p.nonneg _ _) (ha₀ t)
      have hw' := (div_lt_iff₀ hη).mp (lt_of_not_ge hw)
      nlinarith [hh y hy']
    apply le_trans _ (le_max_left _ _)
    exact (setIntegral_mono_on (i x).integrableOn (p.int x).integrableOn hS fun y hy =>
      mul_le_of_le_one_right (p.nonneg x y) (hs y hy)).trans
      ((setIntegral_le_integral (p.int x) (Filter.Eventually.of_forall (p.nonneg x))).trans
        (p.upper x))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hout hB.le)
    rw [← integral_mul_const]
    exact integral_mono (i x).integrableOn ((p.int x).integrableOn.mul_const _)
      fun y => mul_le_mul_of_nonneg_left (ha₁ y) (p.nonneg x y)

end Overlap

def TightRows (μ : Measure X) (K : X → X → ℝ) (ε η : ℝ) : Prop :=
  ∀ x, ∃ S : Set X, MeasurableSet S ∧ (∫ y in Sᶜ, K x y ∂μ) ≤ ε ∧
    ∀ y ∈ S, ∀ t ∈ S, η * K x t ≤ K y t

/-- All constants are chosen before the measure and the kernel. -/
theorem uniform_scaling [OpensMeasurableSpace X] {δ c : ℝ} (hδ : 0 < δ)
    (hc : 0 < c) (C U : ℝ) :
    ∃ ε > 0, ∀ η : ℝ, 0 < η → ∃ A > 0, ∃ B ≥ A,
    ∀ (μ : Measure X) (K : X → X → ℝ) (ρ : X → ℝ) (p : Overlap μ K),
      p.U ≤ U → δ ≤ p.k * p.m → TightRows μ K ε η →
      Continuous ρ → (∀ x, c ≤ ρ x) → (∀ x, ρ x ≤ C) →
      ∃ a, Scales μ K ρ a ∧ ∀ x, A ≤ a x ∧ a x ≤ B := by
  let L := max 1 (C/δ)
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hL₁ : C ≤ L * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  let ε := c / (2*L)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε, he, fun η hη => ?_⟩
  let D := max U (C/η)
  let B := max L (D / ε)
  let A := L / B
  have hB₁ : L ≤ B := le_max_left _ _
  have hB : 0 < B := hL₀.trans_le hB₁
  have hA : 0 < A := div_pos hL₀ hB
  have hA₁ : A ≤ 1 := (div_le_one hB).mpr hB₁
  have hab := hA₁.trans (hL.trans hB₁)
  have hD : D ≤ ε * B := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨A, hA, B, hab, fun μ K ρ p hU hm hT hρ hl hu => ?_⟩
  obtain ⟨a, ha, hb, hu', hl'⟩ := p.clipped hρ (fun x => hc.trans_le (hl x)) hA hab
  have h₀ (x : X) := (hA.trans_le (hb x).1).le
  have hi (x : X) : |a x| ≤ B := by rw [abs_of_nonneg (h₀ x)]; exact (hb x).2
  have hrow (x : X) : δ * A ≤ row μ K a x := by
    apply le_trans (mul_le_mul_of_nonneg_right (hm.trans (p.mass_lower x)) hA.le)
    rw [← integral_mul_const]
    exact integral_mono ((p.int x).mul_const _) (p.row_int ha hi x)
      fun y => mul_le_mul_of_nonneg_left (hb y).1 (p.nonneg x y)
  refine ⟨a, ⟨ha, fun x => hA.trans_le (hb x).1, fun x => le_antisymm ?_ ?_⟩, hb⟩
  · rcases (hb x).1.eq_or_lt with hx | hx
    · obtain ⟨S, hS, hout, hin⟩ := hT x
      have hr := p.patch_estimate ha h₀ (fun y => (hb y).2) hB
        (fun y hy => (hu' y (hA₁.trans_lt hy)).trans (hu y)) hη x S hS hout hin
      have hmax : max p.U (C/η) ≤ D := max_le_max hU le_rfl
      rw [← hx]
      calc
        A * row μ K a x ≤ A * (ε*B+ε*B) := by gcongr; linarith
        _ = c := by unfold A ε; field_simp; ring
        _ ≤ ρ x := hl x
    · exact hu' x hx
  · rcases (hb x).2.eq_or_lt with hx | hx
    · rw [hx]
      calc
        ρ x ≤ L * δ := (hu x).trans hL₁
        _ = B * (δ*A) := by unfold A; field_simp
        _ ≤ B * row μ K a x := mul_le_mul_of_nonneg_left (hrow x) hB.le
    · exact hl' x hx

end SinkhornBoundary
