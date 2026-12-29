module

public import Formalization.NonAffineSinkhorn.ClusterCost
public import Formalization.NonAffineSinkhorn.ClusterInterval
public import Formalization.SinkhornBoundary.SurfaceLaw

/-! The full interval of second-order limits under the hypotheses of the
higher-dimensional surface law, with no further boundary derivatives. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Asymptotics SinkhornBoundary
open scoped Topology NNReal
namespace NonAffineSinkhorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ} {K D : ℝ≥0}

/-- The actual debiased transport remainder after removing the surface term. -/
def surfaceRatio (U V : Set E) (f g : E → ℝ) (M : E → E →L[ℝ] E) (ε : ℝ) :=
  (euclideanBias ε (law volume U f) (law volume V g) -
    surfaceCoefficient U f M * ε^(3/2:ℝ))/ε^2

theorem surfaceRatio_continuousOn (hf : DomainDensity U f) (hg : DomainDensity V g)
    (M : E → E →L[ℝ] E) : ContinuousOn (surfaceRatio U V f g M) (Ioi 0) := by
  have hr : ContinuousOn (fun ε : ℝ => ε^(3/2:ℝ)) (Ioi 0) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (3/2:ℝ))).continuousOn
  exact ((open_bias_continuousOn hf hg).sub (hr.const_mul (surfaceCoefficient U f M))).div
    (continuousOn_id.pow 2) (fun _ hε => (pow_pos hε 2).ne')

section
variable [Nontrivial E] (p : GradientMap U Φ T M c L B)
  (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hd : RegularBoundary U) (he : RegularBoundary V)
  (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
  (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
include p hf hg hd he hl hj hv hp

theorem surfaceRatio_bounded :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (surfaceRatio U V f g M) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (surfaceRatio U V f g M) := by
  apply isBoundedUnder_le_abs.mp
  simpa only [Real.norm_eq_abs,surfaceRatio] using
    div_isBoundedUnder_of_isBigO (surface_expansion p hf hg hd he hl hj hv hp).1

/-- Both endpoints and every value between them are realized by sequences. -/
theorem lipschitz_cluster (b : ℝ) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => surfaceRatio U V f g M (u n)) atTop (𝓝 b)) ↔
    b ∈ Icc (liminf (surfaceRatio U V f g M) (𝓝[>] 0))
      (limsup (surfaceRatio U V f g M) (𝓝[>] 0)) := by
  obtain ⟨hu,hl'⟩ := surfaceRatio_bounded p hf hg hd he hl hj hv hp
  exact right_cluster_iff (surfaceRatio_continuousOn hf hg M) hu hl' b

theorem lipschitz_cluster_interval :
    let q := surfaceRatio U V f g M
    let s := {b : ℝ | ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => q (u n)) atTop (𝓝 b)}
    s = Icc (liminf q (𝓝[>] 0)) (limsup q (𝓝[>] 0)) ∧
      s.Nonempty ∧ IsCompact s ∧ IsClosed s := by
  intro q s
  have hs : s = Icc (liminf q (𝓝[>] 0)) (limsup q (𝓝[>] 0)) :=
    Set.ext (lipschitz_cluster p hf hg hd he hl hj hv hp)
  obtain ⟨hu,hl'⟩ := surfaceRatio_bounded p hf hg hd he hl hj hv hp
  rw [hs]
  exact ⟨rfl,nonempty_Icc.mpr (liminf_le_limsup hu hl'),isCompact_Icc,isClosed_Icc⟩

/-- Changing the surface coefficient destroys even finite subsequential limits. -/
theorem lipschitz_cluster_with_lead (a b : ℝ) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => (euclideanBias (u n) (law volume U f) (law volume V g) -
        a * (u n)^(3/2:ℝ))/(u n)^2) atTop (𝓝 b)) ↔
    a = surfaceCoefficient U f M ∧
      b ∈ Icc (liminf (surfaceRatio U V f g M) (𝓝[>] 0))
        (limsup (surfaceRatio U V f g M) (𝓝[>] 0)) := by
  constructor
  · rintro ⟨u,hu,hb⟩
    have ha := leading_of_second_limit (surface_expansion p hf hg hd he hl hj hv hp).1 hu hb
    subst a
    exact ⟨rfl,(lipschitz_cluster p hf hg hd he hl hj hv hp b).mp ⟨u,hu,hb⟩⟩
  rintro ⟨rfl,hb⟩
  exact (lipschitz_cluster p hf hg hd he hl hj hv hp b).mpr hb

/-- Characterization of all pairs of coefficients of a two-term expansion. -/
theorem lipschitz_expansion_iff (a b : ℝ) :
    ((fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      a * ε^(3/2:ℝ) - b * ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ↔
    a = surfaceCoefficient U f M ∧
      liminf (surfaceRatio U V f g M) (𝓝[>] 0) = b ∧
      limsup (surfaceRatio U V f g M) (𝓝[>] 0) = b := by
  rw [second_remainder_iff]
  constructor
  · intro ht
    have ha := leading_of_second_limit (u := id)
      (surface_expansion p hf hg hd he hl hj hv hp).1 tendsto_id ht
    subst a
    exact ⟨rfl,ht.liminf_eq,ht.limsup_eq⟩
  rintro ⟨rfl,h₁,h₂⟩
  obtain ⟨hu,hl'⟩ := surfaceRatio_bounded p hf hg hd he hl hj hv hp
  exact tendsto_of_liminf_eq_limsup h₁ h₂ hu hl'

/-- The interval degenerates exactly when a constant second coefficient exists. -/
theorem lipschitz_singleton_iff :
    liminf (surfaceRatio U V f g M) (𝓝[>] 0) = limsup (surfaceRatio U V f g M) (𝓝[>] 0) ↔
    ∃ b : ℝ, (fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ) - b * ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  have h := lipschitz_expansion_iff p hf hg hd he hl hj hv hp (surfaceCoefficient U f M)
  constructor
  · intro heq
    exact ⟨_,(h _).mpr ⟨rfl,rfl,heq.symm⟩⟩
  rintro ⟨b,hb⟩
  obtain ⟨_,h₁,h₂⟩ := (h b).mp hb
  exact h₁.trans h₂.symm

end
end NonAffineSinkhorn
