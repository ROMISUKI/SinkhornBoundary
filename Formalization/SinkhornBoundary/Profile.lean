module

public import Formalization.SinkhornBoundary.Gaussian

/-! ## Lemma 2.1 on intervals and the existence and uniqueness in Proposition 2.3

The equations on a closed set are stated using ambient functions and
restricted Lebesgue measure. Uniqueness is equality **on** that set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

structure GaussianScaling (D : Set ℝ) (h : ℝ) (ρ a : ℝ → ℝ) : Prop where
  cont : ContinuousOn a D
  pos : ∀ x ∈ D, 0 < a x
  eq : ∀ x ∈ D, a x * (∫ y in D, gaussian h x y * a y) = ρ x

variable {D : Set ℝ} {L h : ℝ} {ρ a b : ℝ → ℝ}

namespace Strip

variable (s : Strip D h)

theorem on_domain (ha : Scales (volume.restrict D) s.K (ρ ∘ s.center) a) :
    GaussianScaling D h ρ a := by
  refine ⟨ha.cont.continuousOn, fun x _ => ha.pos x, fun x hx => ?_⟩
  simpa only [Function.comp_apply, row, K, s.fix x hx] using ha.eq x

theorem extend (ha : GaussianScaling D h ρ a) :
    Scales (volume.restrict D) s.K (ρ ∘ s.center) (a ∘ s.center) := by
  refine ⟨ha.cont.comp_continuous s.cont s.mem, fun x => ha.pos _ (s.mem x), fun x => ?_⟩
  have he : row (volume.restrict D) s.K (a ∘ s.center) x =
      ∫ y in D, gaussian h (s.center x) y * a y :=
    setIntegral_congr_fun s.meas fun y hy => by rw [Function.comp_apply, s.fix y hy]; rfl
  rw [he]
  exact ha.eq _ (s.mem x)

include s in
theorem unique {c : ℝ} (hc : 0 < c) (hr : ∀ x ∈ D, c ≤ ρ x) (hρ : ContinuousOn ρ D)
    (ha : GaussianScaling D h ρ a) (hb : GaussianScaling D h ρ b)
    (ha' : ∃ A, ∀ x ∈ D, a x ≤ A) (hb' : ∃ B, ∀ x ∈ D, b x ≤ B) : EqOn a b D := by
  obtain ⟨A, hA⟩ := ha'
  obtain ⟨B, hB⟩ := hb'
  have he := s.overlap.unique (hρ.comp_continuous s.cont s.mem) hc
    (fun x => hr _ (s.mem x)) (s.extend ha) (s.extend hb)
    ⟨A, fun x => hA _ (s.mem x)⟩ ⟨B, fun x => hB _ (s.mem x)⟩
  intro x hx
  simpa only [Function.comp_apply, s.fix x hx] using congrFun he x

end Strip

/-- The uniform bounds cover varying interval lengths and varying densities
with common positive lower and finite upper bounds. -/
theorem interval_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ A > 0, ∃ B ≥ A, ∀ (L h : ℝ), 0 < h → h ≤ L → ∀ ρ : ℝ → ℝ,
      ContinuousOn ρ (Icc 0 L) → (∀ x ∈ Icc 0 L, c ≤ ρ x) → (∀ x ∈ Icc 0 L, ρ x ≤ C) →
      ∃ a, GaussianScaling (Icc 0 L) h ρ a ∧ ∀ x ∈ Icc 0 L, A ≤ a x ∧ a x ≤ B := by
  obtain ⟨A, hA, B, hB, hs⟩ := Strip.uniform hc C
  refine ⟨A, hA, B, hB, ?_⟩
  intro L h hh hL ρ hρ hl hu
  let s := Strip.interval hh hL
  obtain ⟨a, ha, hb⟩ := hs _ _ s (ρ ∘ s.center) (hρ.comp_continuous s.cont s.mem)
    (fun x => hl _ (s.mem x)) (fun x => hu _ (s.mem x))
  exact ⟨a, s.on_domain ha, fun x _ => hb x⟩

theorem interval_scaling (hL : 0 < L) (hρ : ContinuousOn ρ (Icc 0 L))
    (hp : ∀ x ∈ Icc 0 L, 0 < ρ x) :
    ∃ A > 0, ∃ B ≥ A, ∀ h : ℝ, 0 < h → h ≤ L →
      ∃ a, GaussianScaling (Icc 0 L) h ρ a ∧ (∀ x ∈ Icc 0 L, A ≤ a x ∧ a x ≤ B) ∧
        ∀ b, GaussianScaling (Icc 0 L) h ρ b → EqOn b a (Icc 0 L) := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hρ
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hρ
  obtain ⟨A, hA, B, hB, hs⟩ := interval_uniform (hp x hx) (ρ y)
  refine ⟨A, hA, B, hB, fun h hh hl => ?_⟩
  obtain ⟨a, ha, hb⟩ := hs L h hh hl ρ hρ (fun _ ht => hmin ht) (fun _ ht => hmax ht)
  refine ⟨a, ha, hb, fun b hb' => ?_⟩
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hb'.cont
  exact (Strip.interval hh hl).unique (hp x hx) (fun _ ht => hmin ht) hρ hb' ha
    ⟨b z, fun _ ht => hz ht⟩ ⟨B, fun t ht => (hb t ht).2⟩

theorem interval_unit_scaling :
    ∃ A > 0, ∃ B ≥ A, ∀ R : ℝ, 1 ≤ R →
      ∃ m, GaussianScaling (Icc 0 R) 1 (fun _ => 1) m ∧
        ∀ x ∈ Icc 0 R, A ≤ m x ∧ m x ≤ B := by
  obtain ⟨A, hA, B, hB, hs⟩ := interval_uniform zero_lt_one 1
  exact ⟨A, hA, B, hB, fun R hR => hs R 1 zero_lt_one hR _ continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)⟩

/-- The solution class in (1.3), including only the upper bound. -/
structure IsProfile (m : ℝ → ℝ) : Prop where
  cont : ContinuousOn m (Ici 0)
  pos : ∀ x, 0 ≤ x → 0 < m x
  bounded : ∃ M, ∀ x, 0 ≤ x → m x ≤ M
  eq : ∀ x, 0 ≤ x → m x * (∫ y in Ici (0 : ℝ), G (x-y) * m y) = 1

namespace IsProfile

variable {m n : ℝ → ℝ}

theorem scaling (hm : IsProfile m) : GaussianScaling (Ici 0) 1 (fun _ => 1) m :=
  ⟨hm.cont, hm.pos, fun x hx => by simpa only [gaussian_one] using hm.eq x hx⟩

theorem unique (hm : IsProfile m) (hn : IsProfile n) : EqOn m n (Ici 0) :=
  (Strip.halfLine zero_lt_one).unique zero_lt_one (fun _ _ => le_rfl) continuousOn_const
    hm.scaling hn.scaling hm.bounded hn.bounded

theorem reciprocal_lower (hm : IsProfile m) {M : ℝ} (hM : ∀ x, 0 ≤ x → m x ≤ M)
    (x : ℝ) (hx : 0 ≤ x) : 1/M ≤ m x := by
  let s := Strip.halfLine zero_lt_one
  have h := s.overlap.lower_of_upper (s.extend hm.scaling) (c := 1) (fun _ => le_rfl)
    (fun t => hM _ (s.mem t)) ((hm.pos 0 le_rfl).trans_le (hM 0 le_rfl)) x
  change 1/(1*M) ≤ m (s.center x) at h
  rwa [one_mul, s.fix _ hx] at h

theorem bounds (hm : IsProfile m) :
    ∃ A > 0, ∃ B ≥ A, ∀ x, 0 ≤ x → A ≤ m x ∧ m x ≤ B := by
  obtain ⟨M, hM⟩ := hm.bounded
  have h := hM 0 le_rfl
  have h' := hm.reciprocal_lower hM
  exact ⟨1/M, one_div_pos.mpr ((hm.pos 0 le_rfl).trans_le h), M, (h' 0 le_rfl).trans h,
    fun x hx => ⟨h' x hx, hM x hx⟩⟩

end IsProfile

/-- The construction applies directly to the unbounded half-line. -/
theorem profile_exists : ∃ m, IsProfile m := by
  let s := Strip.halfLine zero_lt_one
  obtain ⟨A, _, B, _, hs⟩ := Strip.uniform zero_lt_one 1
  obtain ⟨m, hm, hb⟩ := hs _ _ s (fun _ => 1) continuous_const (fun _ => le_rfl)
    (fun _ => le_rfl)
  have he := s.on_domain (ρ := fun _ => 1) hm
  exact ⟨m, he.cont, he.pos, ⟨B, fun x _ => (hb x).2⟩,
    fun x hx => by simpa only [gaussian_one] using he.eq x hx⟩

theorem profile_exists_unique :
    ∃ m, IsProfile m ∧ (∃ A > 0, ∀ x, 0 ≤ x → A ≤ m x) ∧
      ∀ n, IsProfile n → EqOn n m (Ici 0) := by
  obtain ⟨m, hm⟩ := profile_exists
  obtain ⟨A, hA, _, _, hb⟩ := hm.bounds
  exact ⟨m, hm, ⟨A, hA, fun x hx => (hb x hx).1⟩, fun _ hn => hn.unique hm⟩

def profile : ℝ → ℝ := Classical.choose profile_exists
theorem isProfile_profile : IsProfile profile := Classical.choose_spec profile_exists

end SinkhornBoundary
