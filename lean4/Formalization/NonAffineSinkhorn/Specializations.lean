module

public import Formalization.NonAffineSinkhorn.Expansion
public import Formalization.SinkhornBoundary.Supplement.LayerValues

/-! Checks against the two formulas in the manuscript. We use the original
surface integrals P, inwardMass and J and the original quantile coefficient. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {U : Set E} {f : E → ℝ} {A : E →L[ℝ] E}

/-- Here f denotes the smooth representative before the measure is restricted to U. -/
def manuscriptB (U : Set E) (f : E → ℝ) :=
  (∫ x in U, ‖chartGradient f x‖^2 / f x)/16 +
    2*C₁*inwardMass U f + (1/8-2*C₁)*Collar.J U f

theorem euclidean_eq_B (hf : DomainDensity U f) (hu : RegularBoundary U) (hv : Convex ℝ U)
    (hd : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) :
    euclideanTerm U f = manuscriptB U f := by
  obtain ⟨_,w⟩ := regular_tube hf.opened hf.bounded hf.ne hu
  have hi : Integrable (inward U f) (surfaceMeasure U) := by
    rw [← w.area_eq]; exact w.area_int (w.inward_cont fun _ hx => hd _ hx.1)
  have hj : Integrable (fun x => curvature U x * f x) (surfaceMeasure U) := by
    rw [← w.area_eq]
    exact w.area_int (w.curvature_continuous.mul (hf.cont.mono frontier_subset_closure))
  have he (x : E) (hx : x ∈ closure U) : fderivWithin ℝ f (closure U) x = fderiv ℝ f x :=
    ((hd x hx).differentiableAt (by norm_num)).fderivWithin
      (uniqueDiffOn_convex hv.closure
        (hf.ne.mono (interior_maximal subset_closure hf.opened)) _ hx)
  have hb : euclideanBulk U f = (∫ x in U, ‖chartGradient f x‖^2 / f x)/16 := by
    rw [euclideanBulk,← integral_div]
    apply setIntegral_congr_fun hf.opened.measurableSet
    intro x hx
    dsimp only
    rw [he _ (subset_closure hx),chartGradient,LinearIsometryEquiv.norm_map]
  rw [euclideanTerm,hb,manuscriptB,add_assoc,inwardMass,Collar.J,
    ← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hj.const_mul _)]
  congr 1
  apply integral_congr_ae
  filter_upwards [surface_ae U] with x hx
  rw [euclideanWall,he _ hx.1,inward]
  ring

theorem transformed_B (hf : DomainDensity U f) (hu : RegularBoundary U) (hv : Convex ℝ U)
    (hd : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) (hA : PositiveMap A) :
    euclideanTerm (affineImage A 0 U) (affineDensity A 0 f) =
      manuscriptB (affineImage A 0 U) (affineDensity A 0 f) := by
  apply euclidean_eq_B (hA.affine_density hf _) (hA.affine_regular hu _)
  · simp only [affineImage,add_zero]
    exact hv.linear_image A.toLinearMap
  intro y hy
  have hi : A.inverse (y-0) ∈ closure U := by
    rw [affineImage,← (hA.affine_homeo 0).image_closure] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    simpa [hA.invertible.inverse_apply_self] using hx
  exact ((hd _ hi).comp y (by fun_prop : ContDiffAt ℝ 2 (fun z => A.inverse (z-0)) y)).div_const A.det

def affineDifference (Q : Set E → (E → ℝ) → ℝ) (U : Set E) (f : E → ℝ) (R A : E →L[ℝ] E) :=
  Q (affineImage R 0 U) (affineDensity R 0 f) - Q U f / 2 -
    Q (affineImage A 0 U) (affineDensity A 0 f) / 2

/-- The hypothesis on U here is the intersection with the non-affine theorem.
The translation does not occur in either coefficient. -/
theorem affine_formula (hf : DomainDensity U f) (hu : RegularBoundary U) (hv : Convex ℝ U)
    (hd : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) (hA : PositiveMap A) (b : E) :
    ∃ R : E →L[ℝ] E, PositiveMap R ∧ R.comp R = A ∧
      Hessian.cross U f (fun _ => A) = manuscriptB (affineImage R 0 U) (affineDensity R 0 f) ∧
      surfaceCoefficient U f (fun _ => A) = 2*C*affineDifference P U f R A ∧
      secondCoefficient U (affineImage A b U) f (affineDensity A b f) (fun _ => A) =
        affineDifference manuscriptB U f R A := by
  have hd' : ContDiffOn ℝ 1 f (closure U) :=
    fun x hx => ((hd x hx).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  obtain ⟨X,rfl,rfl,hF⟩ := lift_body hf hv hu hd'
  have : IsProbabilityMeasure X.law := X.law_eq.symm ▸ prob_law hf
  let Q := X.linearGradient hA b
  have ht : EqOn Q.T (fun x => A x + b) X.U := fun _ _ => rfl
  have hm : EqOn (fderiv ℝ Q.T) (fun _ => A) X.U := fun _ _ =>
    (A.hasFDerivAt.add_const b).fderiv
  obtain ⟨R,hR,hr,h₁,h₂⟩ := Q.affine_agreement hA ht
  have he := (Q.affine_cross_agreement (b := b) hR (by
    intro x hx
    rw [ht hx,← hr]
    rfl)).2
  have hp := Q.affine_push_eq hA ht
  have ho : Q.T '' interior X.U = affineImage A b (interior X.U) := rfl
  have hg := hA.affine_density hf b
  have hi := Q.target_term hg ho hp (Q.target_differentiable hg ho hp) (hA.affine_regular hu b)
  rw [Q.open_leading hm] at h₁
  refine ⟨R,hR,hr,?_,h₁,?_⟩
  · rw [← Q.open_cross hm hF,he,Body.affineB,transformed_B hf hu hv hd hR]
  rw [secondCoefficient,← Q.open_cross hm hF,← hi,← X.identity_term]
  change Q.coefficient = _
  rw [h₂,Body.affineB,Body.affineB,transformed_B hf hu hv hd hA,transformed_B hf hu hv hd hR,
    euclidean_eq_B hf hu hv hd]
  rfl

theorem Interval.open_agreement {U V : Set ℝ} {f g Φ : ℝ → ℝ} {T : ℝ → ℝ}
    {M : ℝ → ℝ →L[ℝ] ℝ} {c L B : ℝ}
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ)
    {D R a b : ℝ} {u v : ℝ → ℝ} {X Y : ℝ ≃o ℝ}
    (hμ : law volume U f = shiftedLaw D u a) (hν : law volume V g = shiftedLaw R v b)
    (q : Quantile D u X) (r : Quantile R v Y) :
    surfaceCoefficient U f M = -C * endpointA (traceDensity u X) (traceDensity v Y) ∧
      secondCoefficient U V f g M = coefficientB (traceDensity u X) (traceDensity v Y) := by
  have ht := second_order_limit hf hg hu hv p ho hp hd hΦ
  rw [hμ,hν] at ht
  simp_rw [← bias_eq_euclidean,Interval.agrees] at ht
  exact epsilon_unique ht (Interval.two_terms q r a b)

end NonAffineSinkhorn
