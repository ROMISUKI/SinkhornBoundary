module

public import Formalization.NonAffineSinkhorn.Reciprocity

/-! Continuity in the regularization parameter. The comparison is made
before taking either infimum, including plans with infinite entropy. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter SinkhornBoundary
open scoped Topology ENNReal
namespace NonAffineSinkhorn

section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ ν : Measure X)

theorem euclideanCost_le_scale {s : ℝ} (hs : 0 < s) (t : ℝ) :
    euclideanCost t μ ν ≤ ENNReal.ofReal (max 1 (t/s)) * euclideanCost s μ ν := by
  have hk : 1 ≤ ENNReal.ofReal (max 1 (t/s)) := ENNReal.one_le_ofReal.mpr (le_max_left _ _)
  have hn := (zero_lt_one.trans_le hk).ne'
  unfold euclideanCost transportCost
  simp only [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine iInf_mono fun γ => iInf_mono fun _ => ?_
  rw [SinkhornBoundary.objective,SinkhornBoundary.objective,mul_add,← mul_assoc]
  refine add_le_add (le_mul_of_one_le_left' hk) (mul_le_mul_left ?_ _)
  rw [← ENNReal.ofReal_mul (zero_le_one.trans (le_max_left _ _))]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hs).mp (le_max_right _ _))

/-- The extended nonnegative infimum is continuous at positive parameters. -/
theorem euclideanCost_continuousOn :
    ContinuousOn (fun ε => euclideanCost ε μ ν) (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hi : Tendsto (fun t => t) (𝓝[Ioi 0] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun t => s/t) (𝓝[Ioi 0] s) (𝓝 (s/s)) := tendsto_const_nhds.div hi hs'.ne'
  have hu : Tendsto (fun t => ENNReal.ofReal (max 1 (t/s))) (𝓝[Ioi 0] s) (𝓝 1) := by
    simpa [div_self hs'.ne'] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).max (hi.div_const s))
  have hl : Tendsto (fun t => ENNReal.ofReal (max 1 (s/t))) (𝓝[Ioi 0] s) (𝓝 1) := by
    simpa [div_self hs'.ne'] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).max hr)
  have hd := ENNReal.Tendsto.div (tendsto_const_nhds (x := euclideanCost s μ ν))
    (Or.inr one_ne_zero) hl (Or.inl ENNReal.one_ne_top)
  have hm := ENNReal.Tendsto.mul_const (b := euclideanCost s μ ν) hu (Or.inl one_ne_zero)
  rw [div_one] at hd
  rw [one_mul] at hm
  apply hd.squeeze' hm
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine (ENNReal.div_le_iff' ?_ ENNReal.ofReal_ne_top).mpr (euclideanCost_le_scale μ ν ht s)
    exact (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))).ne'
  exact .of_forall (euclideanCost_le_scale μ ν hs')

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g : E → ℝ}

theorem open_cost_continuousOn (hf : DomainDensity U f) (hg : DomainDensity V g) :
    ContinuousOn (fun ε => (euclideanCost ε (law volume U f) (law volume V g)).toReal)
      (Ioi 0) := fun ε hε =>
  (ENNReal.tendsto_toReal (open_costs hf hg ε).1).comp (euclideanCost_continuousOn _ _ ε hε)

theorem open_bias_continuousOn (hf : DomainDensity U f) (hg : DomainDensity V g) :
    ContinuousOn (fun ε => euclideanBias ε (law volume U f) (law volume V g)) (Ioi 0) :=
  (((open_cost_continuousOn hf hg).sub ((open_cost_continuousOn hf hf).div_const 2)).sub
    ((open_cost_continuousOn hg hg).div_const 2)).sub continuousOn_const

end NonAffineSinkhorn
