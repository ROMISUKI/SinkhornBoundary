module

public import Formalization.NonAffineSinkhorn.Recovery
public import Formalization.NonAffineSinkhorn.Sharpness

/-! The discrete test on the smooth class and on the polynomial example.
The smooth specialization uses the original geometric theorem directly. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

theorem smooth_recovery (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ)
    {J : ℝ → ℝ} (hJ : Recovery.Accurate (law volume U f) (law volume V g) J) :
    Recovery.Test J (surfaceCoefficient U f M) (secondCoefficient U V f g M) ∧
    Tendsto (Recovery.sequence J) atTop (𝓝 (secondCoefficient U V f g M)) := by
  have he := nonaffine_expansion hf hg hu hv p ho hp hd hΦ
  have hs : (fun t => euclideanBias t (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2) := by
    have h := he.isBigO.add ((isBigO_refl (fun t : ℝ => t^2) (𝓝[>] 0)).const_mul_left
      (secondCoefficient U V f g M))
    simpa only [Pi.add_apply,sub_add_cancel] using h
  exact ⟨(Recovery.criterion hf hg hs hJ _ _).mp he,
    (Recovery.sequence_iff hf hg hs hJ _).mpr (second_order_limit hf hg hu hv p ho hp hd hΦ)⟩

theorem smooth_laws (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ) :
    Tendsto (Recovery.comparable (Iteration.raw (law volume U f) (law volume V g))) atTop
      (𝓝 (secondCoefficient U V f g M)) :=
  (smooth_recovery hf hg hu hv p ho hp hd hΦ (Recovery.raw_accurate p hf hg ho hp)).1.2

end

namespace Radial
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem wave_recovery {J : ℝ → ℝ} (hJ : Recovery.Accurate
    (SinkhornBoundary.law volume (interior (body E)) (F E wave))
    (SinkhornBoundary.law volume (interior (body E)) (G E wave)) J) :
    (¬ CauchySeq (Recovery.comparable J)) ∧
    ∀ b, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Recovery.sequence J (φ n)) atTop (𝓝 b)) ↔
      b ∈ Icc (centre E - amplitude E) (centre E + amplitude E) := by
  obtain ⟨_,hf,hg,_,_,⟨_,_,_⟩,_,_⟩ := wave_data E
  constructor
  · intro h
    obtain ⟨a,b,hb⟩ := (Recovery.cauchy_iff hf hg (M := fderiv ℝ T)
      (wave_bound E) hJ).mpr h
    exact no_expansion E a b hb
  intro b
  exact (Recovery.sequence_cluster hf hg (M := fderiv ℝ T) (wave_bound E) hJ b).trans
    (wave_cluster E b)

theorem wave_laws :
    let U := interior (body E)
    let J := Iteration.raw (SinkhornBoundary.law volume U (F E wave))
      (SinkhornBoundary.law volume U (G E wave))
    (¬ CauchySeq (Recovery.comparable J)) ∧
    ∀ b, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Recovery.sequence J (φ n)) atTop (𝓝 b)) ↔
      b ∈ Icc (centre E - amplitude E) (centre E + amplitude E) := by
  obtain ⟨_,hf,hg,_,_,⟨_,_,p⟩,ho,hp⟩ := wave_data E
  exact wave_recovery E (Recovery.raw_accurate p hf hg ho hp)

end Radial
end NonAffineSinkhorn
