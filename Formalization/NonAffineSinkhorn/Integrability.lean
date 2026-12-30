module

public import Formalization.NonAffineSinkhorn.Expansion

/-! Integrability of the six terms of the open-domain coefficient.
In particular the derivative of the target density is continuous up to
the boundary, even when the target domain is nonconvex. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Body E} {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

namespace Body.Gradient
variable (P : X.Gradient)

theorem inv_continuous : ContinuousOn P.inv X.U :=
  fun _ hx => (P.inv_at hx).continuousAt.continuousWithinAt

theorem logSlope_cont (k : ℝ) : ContinuousOn (P.logSlope k) X.U := by
  have hs := relative_smooth (P.logVolume_smooth k)
  exact (hs.log (fun x hx => (mul_pos (X.positive x hx) (exp_pos _)).ne')).continuousOn_fderivWithin
    X.unique_on le_rfl

theorem dual_cont {l : E → E →L[ℝ] ℝ} (hl : ContinuousOn l X.U) :
    ContinuousOn (fun x => P.dualSq x (l x)) X.U :=
  hl.clm_apply (P.inv_continuous.clm_apply
    ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hl))

variable [MeasurableSpace E] [BorelSpace E]

theorem push_of_eq (ht : EqOn P.T T X.U)
    (hp : (SinkhornBoundary.law volume (interior X.U) X.f).map T = SinkhornBoundary.law volume V g) :
    X.law.map P.T = SinkhornBoundary.law volume V g := by
  have ha : P.T =ᵐ[X.law] T := by
    rw [← X.push_val,EventuallyEq,(MeasurableEmbedding.subtype_coe X.compact.measurableSet).ae_map_iff]
    exact ae_of_all _ fun x => ht x.property
  rw [Measure.map_congr ha,X.law_eq,hp]

theorem target_derivative_cont [IsProbabilityMeasure X.law] (hg : DomainDensity V g)
    (ho : P.T '' interior X.U = V) (hp : X.law.map P.T = SinkhornBoundary.law volume V g) :
    ContinuousOn (fderivWithin ℝ g (closure V)) (closure V) := by
  obtain ⟨S,hs,he,hd⟩ := P.inverse_on ho
  have h := (relative_smooth (P.logVolume_smooth 1)).continuousOn_fderivWithin X.unique_on le_rfl
  apply ((h.clm_comp P.inv_continuous).comp hd.continuousOn hs).congr
  intro y hy
  ext z
  simp only [comp_apply,ContinuousLinearMap.comp_apply,
    P.target_derivative hg ho hp (P.target_differentiable hg ho hp) (hs hy),
    P.inverse_right (hs hy),he hy]

theorem bulk_integrable (hm : EqOn (fderiv ℝ P.T) M X.U) :
    IntegrableOn (Hessian.bulk X.f M) (interior X.U) := by
  let p := P.model.frame
  let b := stdOrthonormalBasis ℝ E
  have ha := P.dual_cont (P.logSlope_cont (1/2))
  have hc := X.density.continuousOn.mul (((ha.div_const 16).add
    ((p.cube_cont b).continuousOn.div_const 48)).sub ((p.tr_cont b).continuousOn.div_const 64))
  apply ((hc.integrableOn_compact (μ := volume) X.compact).mono_set interior_subset).congr
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,b]
  rw [← P.open_bulk hm hx,P.cubic_sq p (interior_subset hx),P.contract_cubic p (interior_subset hx),
    P.trace_sq p hx]

variable [Nontrivial E]

theorem wall_integrable (hm : EqOn (fderiv ℝ P.T) M X.U)
    (hF : ∀ x ∈ frontier (interior X.U), X.F =ᶠ[𝓝 x] Collar.depth (interior X.U)) :
    Integrable (Hessian.wall (interior X.U) X.f M) (surfaceMeasure (interior X.U)) := by
  obtain ⟨_,w⟩ := X.tube
  rw [← w.area_eq]
  apply w.area_int
  have hω := P.logVolume_smooth (1/2)
  have hc := (P.crossData.area_continuous hω).mul (P.crossData.density_cont hω)
  exact (hc.mono (by rw [X.frontier_int]; exact sdiff_subset)).congr fun x hx =>
    (P.open_wall hm hx (hF x hx)).symm

end Body.Gradient

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def SelfIntegrable (V : Set E) (g : E → ℝ) :=
  IntegrableOn (fun y => ‖fderivWithin ℝ g (closure V) y‖^2 / g y / 16) V ∧
    Integrable (euclideanWall V g) (surfaceMeasure V)

theorem self_integrable (hg : DomainDensity V g) (hv : RegularBoundary V)
    (hd : ContinuousOn (fderivWithin ℝ g (closure V)) (closure V)) :
    SelfIntegrable V g := by
  obtain ⟨_,w⟩ := regular_tube hg.opened hg.bounded hg.ne hv
  have hc := (((hd.norm.pow 2).div hg.cont (fun _ hx => (hg.pos _ hx).ne')).div_const 16)
  refine ⟨(hc.integrableOn_compact hg.bounded.isCompact_closure).mono_set subset_closure,?_⟩
  apply surface_integrable hg hv
  exact (continuousOn_const.mul ((hd.mono frontier_subset_closure).clm_apply
    (normal_smooth hg.opened hv).continuousOn)).add
    ((continuousOn_const.mul w.curvature_continuous).mul (hg.cont.mono frontier_subset_closure))

theorem coefficient_integrable (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ) :
    IntegrableOn (Hessian.bulk f M) U ∧ Integrable (Hessian.wall U f M) (surfaceMeasure U) ∧
      SelfIntegrable U f ∧ SelfIntegrable V g := by
  obtain ⟨X,rfl,rfl,hF⟩ := lift_body hf p.convex hu hd
  have : IsProbabilityMeasure X.law := X.law_eq.symm ▸ prob_law hf
  rw [ExtendsPotential,X.closure_int] at hΦ
  obtain ⟨P,ht,hm⟩ := lift_gradient p hΦ
  have hi := (ht.mono interior_subset).image_eq.trans ho
  refine ⟨P.bulk_integrable hm,P.wall_integrable hm hF,self_integrable hf hu ?_,
    self_integrable hg hv (P.target_derivative_cont hg hi (P.push_of_eq ht hp))⟩
  rw [X.closure_int]
  exact X.density.continuousOn_fderivWithin X.unique_on le_rfl

end NonAffineSinkhorn
