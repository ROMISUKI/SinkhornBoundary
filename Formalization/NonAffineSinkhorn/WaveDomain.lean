module

public import Formalization.NonAffineSinkhorn.DomainLaw
public import Formalization.NonAffineSinkhorn.Wave

/-! The explicit non-affine example stated in the original domain,
gradient and extended-cost conventions. The auxiliary constant density
on `unitBody` is used only to access the geometry of the ball. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def unitBody : Body E where
  U := body E
  o := 0
  F := fun x => 1 - ‖x‖^2
  f := fun _ => 1
  compact := isCompact_closedBall _ _
  convex := convex_closedBall _ _
  center := by rw [body,interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos
  smooth := (regular_ball E flat).smooth
  inside := (regular_ball E flat).inside
  zero := (regular_ball E flat).zero
  regular := (regular_ball E flat).regular
  density := contDiffOn_const
  positive := fun _ _ => one_pos

def polynomial : (unitBody E).Gradient where
  T := T
  φ := phi
  ellipticity := 3/8
  pos := by norm_num
  potential := smooth_phi
  grad := gradient_T E
  smooth := smooth_T
  lower := fun x _ => elliptic x

omit [MeasurableSpace E] [BorelSpace E] in
theorem open_image : T '' interior (body E) = interior (body E) := by
  have he : (diffeo E) ⁻¹' body E = body E := Set.ext fun x => T_body x
  change diffeo E '' interior (body E) = _
  conv_lhs => rw [← he,← Homeomorph.preimage_interior]
  exact image_preimage_eq _ (diffeo E).surjective

theorem wave_data :
    let U := interior (body E)
    let f := F E wave
    let g := G E wave
    RegularBoundary U ∧ DomainDensity U f ∧ DomainDensity U g ∧
      (∃ K, LipschitzOnWith K f (closure U)) ∧ (∃ K, LipschitzOnWith K g (closure U)) ∧
      (∃ L B, GradientMap U phi T (fderiv ℝ T) (3/8) L B) ∧
      T '' U = U ∧ (SinkhornBoundary.law volume U f).map T = SinkhornBoundary.law volume U g := by
  intro U f g
  have hc : IsCompact (body E) := (unitBody E).compact
  have hv : Convex ℝ (body E) := (unitBody E).convex
  have hi : U.Nonempty := ⟨_,(unitBody E).center⟩
  obtain ⟨hp,⟨K,hf⟩,⟨L,hg⟩⟩ := density_regular E wave
  obtain ⟨hm,hn,he⟩ := ambient_push E wave
  refine ⟨(unitBody E).boundary_reg,
    domain_of_closed hc hv hi hf.continuousOn (fun x hx => (hp x hx).1) hm,
    domain_of_closed hc hv hi hg.continuousOn (fun x hx => (hp x hx).2) hn,
    ⟨K,?_⟩,⟨L,?_⟩,(polynomial E).gradient_map,open_image E,?_⟩
  · rw [show closure U = body E from (unitBody E).closure_int]; exact hf
  · rw [show closure U = body E from (unitBody E).closure_int]; exact hg
  rw [← open_law hc hv,← open_law hc hv]
  exact he

variable [Nontrivial E]

theorem no_coefficient (A B : ℝ) :
    let U := interior (body E)
    let μ := SinkhornBoundary.law volume U (F E wave)
    let η := SinkhornBoundary.law volume U (G E wave)
    ¬ Tendsto (fun ε => (euclideanBias ε μ η - A*ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 B) := by
  intro U μ η h
  have hc : IsCompact (body E) := (unitBody E).compact
  have hv : Convex ℝ (body E) := (unitBody E).convex
  have hcarr (f : E → ℝ) : Carried (law E f) := by
    refine ⟨body E,hc,?_⟩
    rw [law,open_law hc hv,SinkhornBoundary.law]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hx => interior_subset hx)
  obtain ⟨hm,hn,_,he⟩ := explicit_counterexample E
  apply he A B
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hμ : μ = law E (F E wave) := (open_law hc hv _).symm
  have hη : η = law E (G E wave) := (open_law hc hv _).symm
  rw [hμ,hη,← bias_eq_euclidean,extended_eq (hcarr _) (hcarr _) hε]

theorem surface_remainder_fails (B : ℝ) :
    let U := interior (body E)
    let μ := SinkhornBoundary.law volume U (F E wave)
    let η := SinkhornBoundary.law volume U (G E wave)
    ¬ Tendsto (fun ε => (euclideanBias ε μ η -
      surfaceCoefficient U (F E wave) (fderiv ℝ T)*ε^(3/2:ℝ))/ε^2) (𝓝[>] 0) (𝓝 B) :=
  no_coefficient E _ B

end NonAffineSinkhorn.Radial
