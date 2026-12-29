module

public import Formalization.SinkhornBoundary.Interval

/-! Right-hand cluster values of a continuous bounded remainder, and
uniqueness of the leading power even along a single convergent sequence. -/
@[expose] public noncomputable section
open Real Set Filter Asymptotics SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn

/-- The endpoints are cluster points by boundedness. Every strictly
intermediate value is attained on each interval `(0, δ)`, however small. -/
theorem right_cluster_iff {q : ℝ → ℝ} (hc : ContinuousOn q (Ioi 0))
    (hu : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) q) (hl : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) q)
    (b : ℝ) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧ Tendsto (fun n => q (u n)) atTop (𝓝 b)) ↔
      b ∈ Icc (liminf q (𝓝[>] 0)) (limsup q (𝓝[>] 0)) := by
  constructor
  · rintro ⟨u,ht,hb⟩
    have hm : MapClusterPt b (𝓝[>] 0) q := MapClusterPt.of_comp ht hb.mapClusterPt
    exact ⟨hm.liminf_le hl,hm.le_limsup hu⟩
  rintro ⟨ha,hb⟩
  suffices hm : MapClusterPt b (𝓝[>] 0) q by
    obtain ⟨u,hq,ht⟩ := hm.exists_seq_tendsto
    exact ⟨u,ht,hq⟩
  have h₁ := IsBounded.isCobounded_ge hu
  have h₂ := IsBounded.isCobounded_le hl
  rcases ha.eq_or_lt with rfl | ha
  · exact MapClusterPt.liminf h₁ hl
  rcases hb.eq_or_lt with rfl | hb
  · exact MapClusterPt.limsup h₂ hu
  have he : ∃ᶠ ε in 𝓝[>] (0:ℝ), q ε = b := by
    apply (nhdsGT_basis _).frequently_iff.mpr
    intro δ hδ
    obtain ⟨x,hx,hₓ⟩ := (nhdsGT_basis _).frequently_iff.mp
      (frequently_lt_of_liminf_lt h₁ ha) δ hδ
    obtain ⟨y,hy,hᵧ⟩ := (nhdsGT_basis _).frequently_iff.mp
      (frequently_lt_of_lt_limsup h₂ hb) δ hδ
    exact isPreconnected_Ioo.intermediate_value hx hy (hc.mono Ioo_subset_Ioi_self)
      ⟨hₓ.le,hᵧ.le⟩
  exact mapClusterPt_iff_frequently.mpr fun _ hs =>
    he.mono fun _ h => h.symm ▸ mem_of_mem_nhds hs

/-- A finite limit at order two forces the leading coefficient, even if
the limit only holds along a family of positive scales tending to zero. -/
theorem leading_of_second_limit {F : ℝ → ℝ} {A a b : ℝ}
    (h : (fun ε => F ε - A * ε^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun ε => ε^2))
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0))
    (hb : Tendsto (fun i => (F (u i) - a * (u i)^(3/2:ℝ))/(u i)^2) l (𝓝 b)) :
    a = A := by
  have ht : Tendsto (fun i => √(u i)) l (𝓝 0) :=
    (sqrt_tends_right.mono_right nhdsWithin_le_nhds).comp hu
  have hz : Tendsto (fun i => √(u i) * ((F (u i) - A * (u i)^(3/2:ℝ))/(u i)^2)) l (𝓝 0) :=
    NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded
      (f := fun i => (F (u i) - A * (u i)^(3/2:ℝ))/(u i)^2) ht
      (hu.isBoundedUnder_comp (div_isBoundedUnder_of_isBigO h))
  have hd := hz.sub (ht.mul hb)
  rw [zero_mul,sub_zero] at hd
  have he : Tendsto (fun _ : ι => a - A) l (𝓝 0) := by
    apply hd.congr'
    filter_upwards [hu.eventually self_mem_nhdsWithin] with i hi
    have hp : 0 < u i := hi
    obtain ⟨h₁,h₂,_⟩ := epsilon_powers hp.le
    rw [h₁,h₂]
    field_simp
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)

theorem second_remainder_iff (D : ℝ → ℝ) (b : ℝ) :
    ((fun ε => D ε - b * ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ↔
      Tendsto (fun ε => D ε/ε^2) (𝓝[>] 0) (𝓝 b) := by
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^2 ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun _ he => (pow_pos he 2).ne'
  rw [isLittleO_iff_tendsto' (hε.mono fun _ he hz => (he hz).elim)]
  refine Iff.trans (tendsto_congr' ?_) tendsto_sub_nhds_zero_iff
  filter_upwards [hε] with ε he
  rw [sub_div,mul_div_cancel_right₀ _ he]

end NonAffineSinkhorn
