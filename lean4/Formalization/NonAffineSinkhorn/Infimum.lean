module

public import Formalization.NonAffineSinkhorn.Approximation

/-! Quantitative passage to the true infimum. For an arbitrary depth
function the estimate keeps the maximum row defect explicit. The corollary
identifies the interior term whenever that defect in the chart is O(h). -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Frame
open Model
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Model E} (p : Frame s) [IsProbabilityMeasure s.μ]

theorem infimum_estimate :
    ∃ D > 0, ∀ A : ℝ, 0 ≤ A → ∀ δ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∀ x, |residual s.μ (s.P h) x| ≤ A*h) →
      |(s.value h - p.layer h)/h^2 - p.bulk| <
        D * ((∫ x, residual s.μ (s.P h) x ^ 2 ∂s.μ)/h^2) + δ := by
  obtain ⟨D,hD,hd⟩ := p.cost_estimate
  refine ⟨3*D, by positivity, ?_⟩
  intro A hA δ hδ
  obtain ⟨B,hb⟩ := s.approximate_skew (half_pos hδ)
  have ht : Tendsto (fun h : ℝ => (A*D+B)*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul
      (A*D+B)
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds, hb, ht.eventually (eventually_le_nhds (half_pos zero_lt_one)),
    (p.remainder_limit (A*D+B)).eventually (gt_mem_nhds (half_pos hδ))] with h hh hh' hj hs hr
  intro hrow
  obtain ⟨J,hJ,h₁,h₂,h₃,h₄⟩ := hj
  apply (hd h hh hh' J A B hA hJ h₁ h₂ hrow h₃ hs).trans_lt
  linarith only [hr,h₄]

theorem infimum_limit [Fintype ι] (b : OrthonormalBasis ι ℝ E) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, |residual s.μ (p.chartP h) x| ≤ A*h) :
    Tendsto (fun h : ℝ => (s.value h - p.layer h)/h^2) (𝓝[>] 0)
      (𝓝 (∫ x in s.U, p.integrand b x)) := by
  obtain ⟨C,hC,hc⟩ := p.rowChange_bound
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x, |residual s.μ (s.P h) x| ≤ (A+C)*h := by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds, ha] with h hh hh' hl
    intro x
    have hd := hc h hh hh' x
    rw [rowChange, abs_div, abs_of_pos (show 0 < h from hh), div_le_iff₀
      (show 0 < h from hh)] at hd
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hd, hl x]
  obtain ⟨D,_,hd⟩ := p.infimum_estimate
  rw [← p.bulk_eq b]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (s.residual_energy he).const_mul D
  rw [mul_zero] at ht
  filter_upwards [he, hd (A+C) (by positivity) _ (half_pos hε),
    ht.eventually (gt_mem_nhds (half_pos hε))] with h hr hb hs
  rw [Real.dist_eq]
  exact (hb hr).trans_le (by linarith only [hs])

end NonAffineSinkhorn.Frame
