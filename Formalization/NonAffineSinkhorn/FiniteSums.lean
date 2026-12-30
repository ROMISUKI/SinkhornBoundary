module

public import Formalization.NonAffineSinkhorn.Grid
public import Formalization.NonAffineSinkhorn.RecoveryCases

/-! Finite sums of exact cell masses. Any admissible family of partitions
can be used, independently at the different positive scales. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn.Grid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ} {K D : ℝ≥0}
  {P : ℝ → SimpleFunc E E}

def Admissible (P : ℝ → SimpleFunc E E) (U V : Set E) := ∀ t > 0, Valid (P t) U V t

def sums (P : ℝ → SimpleFunc E E) (μ ν : Measure E) (t : ℝ) := raw (P t) μ ν t

theorem admissible_exists (hf : DomainDensity U f) (hg : DomainDensity V g) :
    ∃ P, Admissible P U V := by
  have h : ∀ t : ℝ, ∃ Q : SimpleFunc E E, 0 < t → Valid Q U V t := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨Q,hQ⟩ := Grid.exists hf hg ht
      exact ⟨Q,fun _ => hQ⟩
    exact ⟨SimpleFunc.const E 0,fun hp => (ht hp).elim⟩
  exact Classical.axiomOfChoice h

section
variable (p : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
  (hP : Admissible P U V)
include p hf hg hv hp hP

/-- A bound against the actual Sinkhorn divergence, uniform in the choice
of partition at every positive scale. -/
theorem error {t : ℝ} (ht : 0 < t) :
    let μ := law volume U f
    let ν := law volume V g
    |euclideanSinkhorn t μ ν - sums P μ ν t| ≤ (rawBudget U V + budget U V)*t^3 := by
  intro μ ν
  have h₁ := NonAffineSinkhorn.raw_error p hf hg hv hp ht
  have h₂ := Grid.raw_error hf hg ht (hP t ht)
  dsimp only at h₁
  rw [euclideanBias,sub_add_cancel] at h₁
  rw [add_mul]
  exact (abs_sub_le _ (Iteration.raw μ ν t) _).trans (add_le_add h₁ h₂)

theorem accurate :
    let μ := law volume U f
    let ν := law volume V g
    Recovery.Accurate μ ν (sums P μ ν) := by
  refine ⟨rawBudget U V + budget U V,fun t ht => ?_⟩
  rw [euclideanBias,sub_add_cancel]
  exact error p hf hg hv hp hP ht

variable [Nontrivial E]

theorem geometric_limit (hu : RegularBoundary U) (hw : RegularBoundary V)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ) :
    Tendsto (Recovery.comparable (sums P (law volume U f) (law volume V g))) atTop
      (𝓝 (secondCoefficient U V f g M)) :=
  (smooth_recovery hf hg hu hw p hv hp hd hΦ (accurate p hf hg hv hp hP)).1.2

variable (hd : RegularBoundary U) (he : RegularBoundary V)
  (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
include hd he hl hj

theorem modulated_expansion :
    let μ := law volume U f
    let ν := law volume V g
    (fun t => euclideanBias t μ ν - surfaceCoefficient U f M * t^(3/2:ℝ) -
      Recovery.second (sums P μ ν) t * t^2) =O[𝓝[>] (0:ℝ)] (fun t => t^3) :=
  Recovery.modulated (surface_expansion p hf hg hd he hl hj hv hp).1 (accurate p hf hg hv hp hP)

/-- The sampled expression at separated scales recovers every subsequential
limit of the original normalized bias, including both endpoints. -/
theorem cluster (b : ℝ) :
    let μ := law volume U f
    let ν := law volume V g
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Recovery.sequence (sums P μ ν) (φ n)) atTop (𝓝 b)) ↔
    b ∈ Icc (liminf (surfaceRatio U V f g M) (𝓝[>] 0))
      (limsup (surfaceRatio U V f g M) (𝓝[>] 0)) :=
  (Recovery.sequence_cluster hf hg (surface_expansion p hf hg hd he hl hj hv hp).1
    (accurate p hf hg hv hp hP) b).trans (lipschitz_cluster p hf hg hd he hl hj hv hp b)

/-- The fixed-ratio expression detects convergence. Its formula uses only
cell masses, centres and the prescribed positive parameters. -/
theorem criterion (a b : ℝ) :
    let μ := law volume U f
    let ν := law volume V g
    let J := sums P μ ν
    ((fun t => euclideanBias t μ ν - a*t^(3/2:ℝ) - b*t^2) =o[𝓝[>] (0:ℝ)] (fun t => t^2)) ↔
      Tendsto (fun n => Recovery.leading J (sample n)) atTop (𝓝 a) ∧
      Tendsto (Recovery.comparable J) atTop (𝓝 b) :=
  Recovery.criterion hf hg (surface_expansion p hf hg hd he hl hj hv hp).1
    (accurate p hf hg hv hp hP) a b

theorem cauchy_iff :
    let μ := law volume U f
    let ν := law volume V g
    (∃ a b, (fun t => euclideanBias t μ ν - a*t^(3/2:ℝ) - b*t^2)
      =o[𝓝[>] (0:ℝ)] (fun t => t^2)) ↔ CauchySeq (Recovery.comparable (sums P μ ν)) :=
  Recovery.cauchy_iff hf hg (surface_expansion p hf hg hd he hl hj hv hp).1
    (accurate p hf hg hv hp hP)

end
end NonAffineSinkhorn.Grid

namespace NonAffineSinkhorn.Radial
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem wave_finite_sums {P : ℝ → SimpleFunc E E}
    (hP : Grid.Admissible P (interior (body E)) (interior (body E))) :
    let U := interior (body E)
    let J := Grid.sums P (SinkhornBoundary.law volume U (F E wave))
      (SinkhornBoundary.law volume U (G E wave))
    (¬ CauchySeq (Recovery.comparable J)) ∧
    ∀ b, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Recovery.sequence J (φ n)) atTop (𝓝 b)) ↔
      b ∈ Icc (centre E - amplitude E) (centre E + amplitude E) := by
  obtain ⟨_,hf,hg,_,_,⟨_,_,p⟩,ho,hp⟩ := wave_data E
  exact wave_recovery E (Grid.accurate p hf hg ho hp hP)

end NonAffineSinkhorn.Radial
