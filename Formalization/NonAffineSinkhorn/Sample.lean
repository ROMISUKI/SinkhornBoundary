module

public import Formalization.NonAffineSinkhorn.SampleBound

/-! The fixed fourth-root sequence detects convergence and every finite
subsequential limit of the second-order Sinkhorn remainder. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Function SinkhornBoundary
open scoped Topology NNReal
namespace NonAffineSinkhorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g : E → ℝ}

section
variable (hf : DomainDensity U f) (hg : DomainDensity V g) (M : E → E →L[ℝ] E)
include hf hg

/-- Testing a single sequence suffices for the full right-hand limit. -/
theorem sample_tendsto_iff (b : ℝ) :
    Tendsto (fun n => surfaceRatio U V f g M (sample n)) atTop (𝓝 b) ↔
    Tendsto (surfaceRatio U V f g M) (𝓝[>] 0) (𝓝 b) := by
  refine ⟨fun ht => ?_,fun ht => ht.comp sample_tendsto⟩
  have h := (ht.comp sampleIndex_tendsto).sub (sample_error_tendsto hf hg M)
  simpa only [comp_apply,sub_sub_cancel,sub_zero] using h

/-- The explicit indices obtained by rounding any given sequence of scales
tend to infinity and preserve its limit. -/
theorem sample_subseq {u : ℕ → ℝ} {b : ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (hb : Tendsto (fun n => surfaceRatio U V f g M (u n)) atTop (𝓝 b)) :
    Tendsto (fun n => sampleIndex (u n)) atTop atTop ∧
    Tendsto (fun n => surfaceRatio U V f g M (sample (sampleIndex (u n)))) atTop (𝓝 b) := by
  refine ⟨sampleIndex_tendsto.comp hu,?_⟩
  have h := ((sample_error_tendsto hf hg M).comp hu).add hb
  simpa only [comp_apply,sub_add_cancel,zero_add] using h

/-- The sampled indices may also be chosen strictly increasing. -/
theorem sample_cluster_iff (b : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => surfaceRatio U V f g M (sample (φ n))) atTop (𝓝 b)) ↔
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧
      Tendsto (fun n => surfaceRatio U V f g M (u n)) atTop (𝓝 b)) := by
  constructor
  · rintro ⟨φ,hφ,hb⟩
    exact ⟨fun n => sample (φ n),sample_tendsto.comp hφ.tendsto_atTop,hb⟩
  rintro ⟨u,hu,hb⟩
  obtain ⟨ht,h⟩ := sample_subseq hf hg M hu hb
  obtain ⟨φ,hφ,hψ⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨_,hψ,h.comp hφ.tendsto_atTop⟩

end

variable [Nontrivial E] {Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E}
  {c L B : ℝ} {K D : ℝ≥0}

/-- Under the surface law, the sampled cluster set fills the entire
closed interval between the continuous-scale lower and upper limits. -/
theorem lipschitz_sample_cluster (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hd : RegularBoundary U) (he : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) (b : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => surfaceRatio U V f g M (sample (φ n))) atTop (𝓝 b)) ↔
    b ∈ Icc (liminf (surfaceRatio U V f g M) (𝓝[>] 0))
      (limsup (surfaceRatio U V f g M) (𝓝[>] 0)) :=
  (sample_cluster_iff hf hg M b).trans (lipschitz_cluster p hf hg hd he hl hj hv hp b)

end NonAffineSinkhorn
