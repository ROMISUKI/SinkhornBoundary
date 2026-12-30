module

public import Formalization.NonAffineSinkhorn.Integrability
public import Formalization.NonAffineSinkhorn.MatchedNormals

/-! Under the rigidity condition of the surface law the entire boundary
part of the second coefficient cancels, including the curvature terms. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Body E} {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

namespace Body
namespace Gradient
variable (P : X.Gradient) {x : E}

theorem self_log_zero : X.identity.logdet = fun _ => 0 := by
  funext z
  change log (fderiv ℝ (id : E → E) z).det = 0
  rw [fderiv_id]
  change log (LinearMap.det (LinearMap.id (R := ℝ) (M := E))) = 0
  simp

variable [Nontrivial E]

theorem matched_mean (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    X.identity.crossData.mean (X.identity.logVolume (1/2)) x +
      P.imageData.mean (P.logVolume 1) x = 2 * P.crossData.mean (P.logVolume (1/2)) x := by
  obtain ⟨h₀,h₁,h₂⟩ := P.matched_normals h hx
  simp only [DepthData.mean,logVolume_deriv _ hx.1,h₀,h₁,h₂,self_log_zero,
    fderiv_const_apply,zero_apply]
  linarith only [P.matched_divergence h hx]

theorem matched_wall (h : P.Matched) (hx : x ∈ X.U \ interior X.U) :
    let Q := fun (Z : X.DepthData) ω => Z.areaRatio ω x * Z.boundaryDensity ω x
    Q X.identity.crossData (X.identity.logVolume (1/2)) + Q P.imageData (P.logVolume 1) =
      2 * Q P.crossData (P.logVolume (1/2)) := by
  intro Q
  have hd := X.identity.defining.speed_pos hx.1
  have he (Z : X.DepthData) (ω : E → ℝ) (hw : ContDiffOn ℝ 1 ω X.U)
      (hz : Z.D x = X.identity.crossData.D x) :
      Q Z ω = -2*C₁ * (fderivWithin ℝ X.f X.U x (Z.normal x) + X.f x * X.divOn Z.normal x) +
        Z.mean ω x * X.f x / 8 := by
    change Z.D x / X.identity.model.speed X.F x * exp (ω x) * Z.boundaryDensity ω x = _
    rw [hz,show X.identity.crossData.D x = X.identity.model.speed X.F x from rfl,
      div_self hd.ne',one_mul,Z.density_calc hw hx.1]
  obtain ⟨hc,ht,_⟩ := P.matched_data h hx
  obtain ⟨h₀,h₁,h₂⟩ := P.matched_normals h hx
  rw [he _ _ (X.identity.logVolume_smooth _) rfl,he _ _ (P.logVolume_smooth _) ht,
    he _ _ (P.logVolume_smooth _) hc,h₀,h₁,h₂,
    eq_sub_of_add_eq (P.matched_divergence h hx),eq_sub_of_add_eq (P.matched_mean h hx)]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem matched_surface (h : P.Matched) :
    X.identity.crossData.surfaceTerm (X.identity.logVolume (1/2)) +
      P.imageData.surfaceTerm (P.logVolume 1) = 2 * P.crossData.surfaceTerm (P.logVolume (1/2)) := by
  obtain ⟨_,w⟩ := X.tube
  have hi (Z : X.DepthData) (ω : E → ℝ) (hw : ContDiffOn ℝ 1 ω X.U) :
      Integrable (fun y => Z.areaRatio ω y * Z.boundaryDensity ω y)
        (surfaceMeasure (interior X.U)) := by
    rw [← w.area_eq]
    exact w.area_int (((Z.area_continuous hw).mul (Z.density_cont hw)).mono
      (by rw [X.frontier_int]; exact sdiff_subset))
  rw [DepthData.surfaceTerm,DepthData.surfaceTerm,DepthData.surfaceTerm,
    ← integral_add (hi _ _ (X.identity.logVolume_smooth _)) (hi _ _ (P.logVolume_smooth _)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [surface_ae _] with y hy
  rw [X.frontier_int] at hy
  exact P.matched_wall h hy

end Gradient

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem self_wall (X : Body E) [IsProbabilityMeasure X.law] :
    X.identity.crossData.surfaceTerm (X.identity.logVolume (1/2)) =
      ∫ x, euclideanWall (interior X.U) X.f x ∂surfaceMeasure (interior X.U) := by
  have hm : X.identity.Matched := by intro x _; simp [identity]
  have ht := X.identity.matched_surface hm
  have he := X.identity.target_wall X.domain_density (show id '' interior X.U = _ from image_id _)
    ((Measure.map_id (μ := X.law)).trans X.law_eq)
    (by rw [X.closure_int]; exact X.density.differentiableOn one_ne_zero) X.boundary_reg
  rw [← he]
  linarith only [ht]

end Body

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def interiorCoefficient (U V : Set E) (f g : E → ℝ) (M : E → E →L[ℝ] E) :=
  (∫ x in U, Hessian.bulk f M x) - euclideanBulk U f / 2 - euclideanBulk V g / 2

section
variable (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hu : RegularBoundary U) (hv : RegularBoundary V)
  (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
  (hp : (law volume U f).map T = law volume V g)
  (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ)
  (hz : surfaceCoefficient U f M = 0)
include hf hg hu hv p ho hp hd hΦ hz

theorem boundary_cancellation :
    (∫ x, euclideanWall U f x ∂surfaceMeasure U) + (∫ y, euclideanWall V g y ∂surfaceMeasure V) =
      2 * ∫ x, Hessian.wall U f M x ∂surfaceMeasure U := by
  have hn := (p.surface_cancellation hf hu).2.2.mp hz
  obtain ⟨X,rfl,rfl,hF⟩ := lift_body hf p.convex hu hd
  have : IsProbabilityMeasure X.law := X.law_eq.symm ▸ prob_law hf
  rw [ExtendsPotential,X.closure_int] at hΦ
  obtain ⟨P,ht,hm⟩ := lift_gradient p hΦ
  have hi := (ht.mono interior_subset).image_eq.trans ho
  have he := P.push_of_eq ht hp
  have hm' : P.Matched := by
    intro x hx
    have h := hn x hx
    rw [X.frontier_int] at hx
    rw [hm hx.1,h]
  rw [← X.self_wall,← P.target_wall hg hi he (P.target_differentiable hg hi he) hv,
    P.matched_surface hm']
  congr 1
  exact integral_congr_ae ((surface_ae _).mono fun x hx => P.open_wall hm hx (hF x hx))

theorem second_eq_interior :
    secondCoefficient U V f g M = interiorCoefficient U V f g M := by
  unfold secondCoefficient Hessian.cross euclideanTerm interiorCoefficient
  linarith only [boundary_cancellation hf hg hu hv p ho hp hd hΦ hz]

theorem matched_limit :
    Tendsto (fun ε => euclideanBias ε (law volume U f) (law volume V g) / ε^2)
      (𝓝[>] 0) (𝓝 (interiorCoefficient U V f g M)) := by
  have ht := second_order_limit hf hg hu hv p ho hp hd hΦ
  simpa only [hz,zero_mul,sub_zero,second_eq_interior hf hg hu hv p ho hp hd hΦ hz] using ht

end
end NonAffineSinkhorn
