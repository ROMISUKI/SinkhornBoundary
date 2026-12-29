module

public import Formalization.NonAffineSinkhorn.Comparable

/-! Transfer to the actual ambient bias. The tests of a pair (a,b) and
the Cauchy test use only sampled values of J. The latter determines whether
a coefficient exists without supplying either candidate coefficient. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn.Recovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ} {K D : ℝ≥0}

def Accurate (μ ν : Measure E) (J : ℝ → ℝ) :=
  ∃ H, ∀ t > 0, |euclideanBias t μ ν + (euclideanW2Sq μ ν).toReal - J t| ≤ H*t^3

def Expansion (μ ν : Measure E) (a b : ℝ) :=
  (fun t => euclideanBias t μ ν - a*t^(3/2:ℝ) - b*t^2) =o[𝓝[>] (0:ℝ)] (fun t => t^2)

def Test (J : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun n => leading J (sample n)) atTop (𝓝 a) ∧
  Tendsto (comparable J) atTop (𝓝 b)

theorem raw_accurate (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    Accurate (law volume U f) (law volume V g) (Iteration.raw (law volume U f) (law volume V g)) :=
  ⟨rawBudget U V,fun _ ht => raw_error p hf hg hv hp ht⟩

section
variable {J : ℝ → ℝ} (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hs : (fun t => euclideanBias t (law volume U f) (law volume V g) -
    surfaceCoefficient U f M * t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
  (hJ : Accurate (law volume U f) (law volume V g) J)
include hs hJ

theorem first_limits :
    Tendsto (offset J) (𝓝[>] 0) (𝓝 (euclideanW2Sq (law volume U f) (law volume V g)).toReal) ∧
    Tendsto (leading J) (𝓝[>] 0) (𝓝 (surfaceCoefficient U f M)) := by
  obtain ⟨_,hc⟩ := hJ
  obtain ⟨ho,hl⟩ := lower_orders hs hc
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨tendsto_sub_nhds_zero_iff.mp (ho.trans_tendsto (by simpa using ht.pow 2)),
    tendsto_sub_nhds_zero_iff.mp (hl.trans_tendsto
      (sqrt_tends_right.mono_right nhdsWithin_le_nhds))⟩

theorem modulated :
    (fun t => euclideanBias t (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * t^(3/2:ℝ) - second J t * t^2)
      =O[𝓝[>] (0:ℝ)] (fun t => t^3) := by
  obtain ⟨_,hc⟩ := hJ
  obtain ⟨C,h⟩ := isBigO_iff.mp (second_bound hs hc)
  apply IsBigO.of_bound C
  filter_upwards [h,self_mem_nhdsWithin] with t ht h₀
  have hp : 0 < t := h₀
  have hn := pow_pos hp 2
  rw [residual,sub_zero,norm_eq_abs,norm_eq_abs,abs_of_pos hp,div_sub' hn.ne',
    abs_div,abs_of_pos hn,div_le_iff₀ hn] at ht
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (pow_pos hp 3),mul_comm (second J t)]
  exact ht.trans_eq (by ring)

theorem second_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) (b : ℝ) :
    Tendsto (fun i => second J (u i)) l (𝓝 b) ↔
      Tendsto (fun i => surfaceRatio U V f g M (u i)) l (𝓝 b) := by
  obtain ⟨_,hc⟩ := hJ
  have h : Tendsto (fun i => surfaceRatio U V f g M (u i) - second J (u i)) l (𝓝 0) := by
    simpa only [comp_def,residual,sub_zero,surfaceRatio] using (second_error hs hc).comp hu
  constructor
  · intro ht
    simpa only [sub_add_cancel,zero_add] using h.add ht
  intro ht
  simpa only [sub_sub_cancel,sub_zero] using ht.sub h

include hf hg

theorem sequence_cluster (b : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => sequence J (φ n)) atTop (𝓝 b)) ↔
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => surfaceRatio U V f g M (u n)) atTop (𝓝 b)) := by
  rw [← sample_cluster_iff hf hg M]
  exact exists_congr fun φ => and_congr_right fun hφ =>
    second_iff hs hJ (sample_tendsto.comp hφ.tendsto_atTop) b

theorem sequence_iff (b : ℝ) :
    Tendsto (sequence J) atTop (𝓝 b) ↔
      Tendsto (surfaceRatio U V f g M) (𝓝[>] 0) (𝓝 b) :=
  (second_iff hs hJ sample_tendsto b).trans (sample_tendsto_iff hf hg M b)

theorem comparable_limit (b : ℝ) :
    Tendsto (comparable J) atTop (𝓝 b) ↔
      Tendsto (surfaceRatio U V f g M) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨_,hc⟩ := hJ
  rw [comparable_iff hs hc]
  simpa only [residual,sub_zero,surfaceRatio] using sample_tendsto_iff hf hg M b

theorem criterion (a b : ℝ) :
    Expansion (law volume U f) (law volume V g) a b ↔ Test J a b := by
  have hl := (first_limits hs hJ).2.comp sample_tendsto
  rw [Expansion,second_remainder_iff,Test,comparable_limit hf hg hs hJ]
  constructor
  · intro h
    have he := leading_of_second_limit (u := id) hs tendsto_id h
    subst a
    exact ⟨hl,h⟩
  rintro ⟨ha,hb⟩
  have he := tendsto_nhds_unique ha hl
  subst a
  exact hb

theorem cauchy_iff :
    (∃ a b, Expansion (law volume U f) (law volume V g) a b) ↔ CauchySeq (comparable J) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ((criterion hf hg hs hJ a b).mp h).2.cauchySeq
  intro h
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨_,b,(criterion hf hg hs hJ _ _).mpr ⟨(first_limits hs hJ).2.comp sample_tendsto,hb⟩⟩

end

section
variable [Nontrivial E] (p : GradientMap U Φ T M c L B)
  (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hd : RegularBoundary U) (he : RegularBoundary V)
  (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
  (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
include p hf hg hd he hl hj hv hp

theorem laws_criterion (a b : ℝ) :
    let μ := law volume U f
    let ν := law volume V g
    ((fun t => euclideanBias t μ ν - a*t^(3/2:ℝ) - b*t^2) =o[𝓝[>] (0:ℝ)] (fun t => t^2)) ↔
      Tendsto (fun n => leading (Iteration.raw μ ν) (sample n)) atTop (𝓝 a) ∧
      Tendsto (comparable (Iteration.raw μ ν)) atTop (𝓝 b) :=
  criterion hf hg (surface_expansion p hf hg hd he hl hj hv hp).1 (raw_accurate p hf hg hv hp) a b

theorem laws_cauchy :
    let μ := law volume U f
    let ν := law volume V g
    (∃ a b, Expansion μ ν a b) ↔ CauchySeq (comparable (Iteration.raw μ ν)) :=
  cauchy_iff hf hg (surface_expansion p hf hg hd he hl hj hv hp).1 (raw_accurate p hf hg hv hp)

theorem laws_cluster (b : ℝ) :
    let μ := law volume U f
    let ν := law volume V g
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => sequence (Iteration.raw μ ν) (φ n)) atTop (𝓝 b)) ↔
    b ∈ Icc (liminf (surfaceRatio U V f g M) (𝓝[>] 0))
      (limsup (surfaceRatio U V f g M) (𝓝[>] 0)) :=
  (sequence_cluster hf hg (surface_expansion p hf hg hd he hl hj hv hp).1
    (raw_accurate p hf hg hv hp) b).trans (lipschitz_cluster p hf hg hd he hl hj hv hp b)

end
end NonAffineSinkhorn.Recovery
