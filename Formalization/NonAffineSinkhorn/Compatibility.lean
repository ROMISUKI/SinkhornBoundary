module

public import Formalization.NonAffineSinkhorn.Extended
public import Formalization.SinkhornBoundary.Interval

/-! Comparison of coefficients for actual laws on the line. The two
independent expansions refer to the same infima and have unique coefficients. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn

theorem epsilon_unique {D : ℝ → ℝ} {A B a b : ℝ}
    (h : Tendsto (fun ε => (D ε-A*ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 B))
    (k : Tendsto (fun ε => (D ε-a*ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 b)) :
    A = a ∧ B = b := by
  have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) :=
    sqrt_tends_right.mono_right nhdsWithin_le_nhds
  have hd := (k.sub h).mul ht
  rw [mul_zero] at hd
  have hs : Tendsto (fun _ : ℝ => A-a) (𝓝[>] 0) (𝓝 0) := by
    apply hd.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0 < ε := he
    obtain ⟨h₁,h₂,_⟩ := epsilon_powers hp.le
    rw [h₁,h₂]
    field_simp
    ring
  have he := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hs)
  subst a
  exact ⟨rfl,tendsto_nhds_unique h k⟩

namespace Interval
variable {L R a b : ℝ} {f g : ℝ → ℝ} {X Y : ℝ ≃o ℝ}

theorem agrees (ε L R a b : ℝ) (f g : ℝ → ℝ) :
    extendedBias (shiftedLaw L f a) (shiftedLaw R g b) ε = intervalBias ε L R f g a b := by
  have hs : sqCost (id : ℝ → ℝ) id = squareCost := by
    funext z
    simp [sqCost,squareCost]
  have hw (μ η : Measure ℝ) : transportCost 0 squareCost μ η = wassersteinSq μ η := by
    simp [transportCost,SinkhornBoundary.objective,wassersteinSq]
  simp only [extendedBias,hs,hw,intervalBias,SinkhornBoundary.sinkhorn,entropicCost]

theorem two_terms (q : Quantile L f X) (r : Quantile R g Y) (a b : ℝ) :
    Tendsto (fun ε => (intervalBias ε L R f g a b -
      (-C*endpointA (traceDensity f X) (traceDensity g Y))*ε^(3/2:ℝ))/ε^2)
        (𝓝[>] 0) (𝓝 (coefficientB (traceDensity f X) (traceDensity g Y))) := by
  let B := coefficientB (traceDensity f X) (traceDensity g Y)
  obtain ⟨K,_,hk⟩ := q.interval_estimate r
  have ht : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) :=
    sqrt_tends_right.mono_right nhdsWithin_le_nhds
  have h (k : ℝ) : Tendsto (fun ε => B+k*√ε) (𝓝[>] 0) (𝓝 B) := by
    simpa using (ht.const_mul k).const_add B
  apply (h (-K)).squeeze' (h K)
  all_goals
    filter_upwards [sqrt_tends_right.eventually hk,self_mem_nhdsWithin] with ε he hp
    have hε : 0 < ε := hp
    have hu := abs_le.mp (he a b)
    rw [sq_sqrt hε.le] at hu
    obtain ⟨h₁,h₂,_⟩ := epsilon_powers hε.le
    rw [h₁,h₂]
    unfold B
    first | rw [le_div_iff₀ (by positivity)] | rw [div_le_iff₀ (by positivity)]
    linarith only [hu]

/-- On the common hypotheses, the radial formula is exactly the
quantile formula, including both endpoint terms and the bulk integral. -/
theorem agreement {U : Body ℝ} (P : U.Gradient)
    (hμ : U.law = shiftedLaw L f a) (hη : U.law.map P.T = shiftedLaw R g b)
    (q : Quantile L f X) (r : Quantile R g Y) :
    P.leadingBias = -C * endpointA (traceDensity f X) (traceDensity g Y) ∧
    P.closedCoefficient = coefficientB (traceDensity f X) (traceDensity g Y) := by
  have : IsProbabilityMeasure U.law := hμ.symm ▸ shifted_prob q.density a
  have h := P.extended_expansion hη
  rw [hμ] at h
  simp_rw [agrees] at h
  exact epsilon_unique h (two_terms q r a b)

end Interval
end NonAffineSinkhorn
