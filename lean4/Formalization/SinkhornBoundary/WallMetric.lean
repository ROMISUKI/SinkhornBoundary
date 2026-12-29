module

public import Formalization.SinkhornBoundary.SurfaceLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! ## Lipschitz dependence of the normal length and bulk amplitude -/

@[expose] public section
noncomputable section

open Real Set MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {M : E → E →L[ℝ] E} {p x : E} {c L B r : ℝ} {k : ℕ}
  {f Φ : E → ℝ} {T : E → E}

structure WallMetric (U : Set E) (M : E → E →L[ℝ] E) (c : ℝ) : Prop where
  cpos : 0 < c
  positive : ∀ x ∈ closure U, PositiveMap (M x)
  coercive : ∀ x ∈ closure U, ∀ u : E, c * ‖u‖^2 ≤ ⟪M x u,u⟫
  lip : ∃ K, LipschitzOnWith K M (closure U)

def unitField (_ : E) := ContinuousLinearMap.id ℝ E

def wallLength (U : Set E) (M : E → E →L[ℝ] E) (p : E) :=
  normalScale (M p) (outwardNormal U p)

def bulkAmplitude (f : E → ℝ) (M : E → E →L[ℝ] E) (x : E) :=
  √(f x)*√(√((M x).det))

def normalRate (U : Set E) (M : E → E →L[ℝ] E) (z : E × E) :=
  (normalScale (M z.1) (extendedNormal U z.2))⁻¹

theorem unitField_metric (U : Set E) : WallMetric U unitField 1 := by
  refine ⟨zero_lt_one,fun x _ => ⟨fun _ _ => rfl,fun v hv => ?_⟩,fun _ _ v => ?_,
    ⟨0,LipschitzWith.const _ |>.lipschitzOnWith⟩⟩
  · simpa [unitField,real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hv)
  simp [unitField]

theorem unitField_scale {n : E} (hn : ‖n‖ = 1) : normalScale (unitField (0:E)) n = 1 := by
  have hi : (ContinuousLinearMap.id ℝ E).inverse n = n :=
    by rw [ContinuousLinearMap.inverse_id]; rfl
  rw [unitField,normalScale,hi,real_inner_self_eq_norm_sq,hn,one_pow,sqrt_one]

theorem bulkAmplitude_unit (f : E → ℝ) (x : E) : bulkAmplitude f unitField x = √(f x) := by
  rw [bulkAmplitude,show (unitField x).det = 1 from LinearMap.det_id,sqrt_one,sqrt_one,mul_one]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem GradientMap.wallMetric (g : GradientMap U Φ T M c L B) (ho : IsOpen U) (hne : U.Nonempty) :
    WallMetric U M c := by
  refine ⟨g.cpos,g.positive ho hne,fun x hx v => (g.ell _ hx v).1,⟨⟨B,g.bnn⟩,?_⟩⟩
  exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm]; exact g.lip _ hx _ hy

theorem Tube.normal_lipschitz (q : Tube U k r) :
    ∃ K, LipschitzOnWith K (extendedNormal U) (collar U r) := by
  have hk : 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast q.order
  exact compact_lipschitz q.collar_compact fun x hx => (q.normal x hx).of_le hk

namespace WallMetric

variable (m : WallMetric U M c)
include m

omit [FiniteDimensional ℝ E] in
theorem continuous : ContinuousOn M (closure U) := m.lip.choose_spec.continuousOn

theorem length_cont (q : Tube U k r) : ContinuousOn (wallLength U M) (frontier U) := by
  have hn := (normal_smooth q.opened q.regular).continuousOn
  exact (hn.inner (((inverse_continuousOn m.continuous m.positive).mono frontier_subset_closure).clm_apply
    hn)).sqrt

theorem length_pos (q : Tube U k r) (hp : p ∈ frontier U) : 0 < wallLength U M p :=
  (m.positive p hp.1).scale_pos (norm_ne_zero_iff.mp
    (by rw [(regular_normal q.opened q.regular hp).unit]; exact one_ne_zero))

theorem layer (q : Tube U k r) :
    NormalLayer U (wallLength U M) (r/2) (surfaceLayer U (wallLength U M) r) :=
  q.surfaceLayer_spec (m.length_cont q) (fun _ hp => m.length_pos q hp)

theorem rate_pos (q : Tube U k r) (hx : x ∈ closure U) (y : E) : 0 < normalRate U M (x,y) :=
  inv_pos.mpr ((m.positive _ hx).scale_pos (norm_ne_zero_iff.mp
    (by rw [extendedNormal_unit q.opened q.regular q.ne]; exact one_ne_zero)))

theorem rate_lip (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ K, LipschitzOnWith K (normalRate U M) (closure U ×ˢ collar U r) := by
  obtain ⟨K,hK⟩ := m.lip
  obtain ⟨N,hN⟩ := q.normal_lipschitz
  let S := closure U ×ˢ collar U r
  let F := fun z : E × E => (M z.1,extendedNormal U z.2)
  let G := fun z : (E →L[ℝ] E) × E => (normalScale z.1 z.2)⁻¹
  have hF : LipschitzOnWith (max K N) F S := by
    have h₁ : LipschitzOnWith K (fun z : E × E => M z.1) S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (hK.dist_le_mul _ hx.1 _ hy.1).trans (mul_le_mul_of_nonneg_left
        (by rw [Prod.dist_eq]; exact le_max_left _ _) K.coe_nonneg)
    have h₂ : LipschitzOnWith N (fun z : E × E => extendedNormal U z.2) S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (hN.dist_le_mul _ hx.2 _ hy.2).trans (mul_le_mul_of_nonneg_left
        (by rw [Prod.dist_eq]; exact le_max_right _ _) N.coe_nonneg)
    exact h₁.prodMk h₂
  have hs := (hb.isCompact_closure.prod q.collar_compact).image_of_continuousOn hF.continuousOn
  obtain ⟨A,ha⟩ := compact_lipschitz (f := G) hs (by
    rintro _ ⟨z,hz,rfl⟩
    have h₁ : ContDiffAt ℝ 1 Prod.fst (F z) := contDiffAt_fst
    have h₂ : ContDiffAt ℝ 1 Prod.snd (F z) := contDiffAt_snd
    have hi := (m.positive _ hz.1).invertible.contDiffAt_map_inverse (n := 1)
    have ha := h₂.inner ℝ ((hi.comp (F z) h₁).clm_apply h₂)
    have hp : 0 < normalScale (F z).1 (F z).2 :=
      inv_pos.mp (m.rate_pos q hz.1 z.2)
    exact (ha.sqrt (sqrt_pos.mp hp).ne').inv hp.ne')
  exact ⟨_,ha.comp hF (mapsTo_image _ _)⟩

theorem rate_bounds (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ a > 0, ∃ b ≥ a, ∀ x ∈ closure U, ∀ y ∈ collar U r,
      a ≤ normalRate U M (x,y) ∧ normalRate U M (x,y) ≤ b := by
  obtain ⟨_,h⟩ := m.rate_lip q hb
  obtain ⟨p,hp⟩ := q.ne
  have hs : (closure U ×ˢ collar U r).Nonempty :=
    ⟨(p,p),hp.1,(depth_wall hp).trans_le q.pos.le⟩
  have hc := hb.isCompact_closure.prod q.collar_compact
  obtain ⟨z,hz,h₁⟩ := hc.exists_isMinOn hs h.continuousOn
  obtain ⟨w,hw,h₂⟩ := hc.exists_isMaxOn hs h.continuousOn
  exact ⟨_,m.rate_pos q hz.1 z.2,_,h₁ hw,fun x hx y hy =>
    ⟨h₁ (show (x,y) ∈ closure U ×ˢ collar U r from ⟨hx,hy⟩),h₂ ⟨hx,hy⟩⟩⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem amplitude_lip (hf : DomainDensity U f) {K : ℝ≥0} (hf' : LipschitzOnWith K f (closure U)) :
    ∃ L, LipschitzOnWith L (bulkAmplitude f M) (closure U) := by
  obtain ⟨N,hN⟩ := m.lip
  let F := fun x => (f x,M x)
  let G := fun z : ℝ × (E →L[ℝ] E) => √z.1 * √(√z.2.det)
  have hF : LipschitzOnWith (max K N) F (closure U) := hf'.prodMk hN
  obtain ⟨A,hA⟩ := compact_lipschitz (f := G)
    (hf.bounded.isCompact_closure.image_of_continuousOn hF.continuousOn) (by
      rintro _ ⟨x,hx,rfl⟩
      have h₁ : ContDiffAt ℝ 1 Prod.fst (F x) := contDiffAt_fst
      have h₂ : ContDiffAt ℝ 1 Prod.snd (F x) := contDiffAt_snd
      have hd := ((determinant_smooth E).of_le (show 1 ≤ 2 by norm_num)).contDiffAt.comp (F x) h₂
      have hp := (m.positive x hx).det_pos
      exact (h₁.sqrt (hf.pos _ hx).ne').mul ((hd.sqrt hp.ne').sqrt (sqrt_pos.mpr hp).ne'))
  exact ⟨_,hA.comp hF (mapsTo_image _ _)⟩

theorem amplitude_sq (hf : DomainDensity U f) (hx : x ∈ closure U) :
    bulkAmplitude f M x ^ 2 = f x * √((M x).det) := by
  rw [bulkAmplitude,mul_pow,sq_sqrt (hf.pos _ hx).le,sq_sqrt (sqrt_pos.mpr (m.positive x hx).det_pos).le]

end WallMetric
end SinkhornBoundary
