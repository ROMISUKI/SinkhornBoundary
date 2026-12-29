module

public import Formalization.NonAffineSinkhorn.Geometric
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! Pass from the original local geometric hypotheses to the auxiliary
global functions. Only the potential needs a neighbourhood extension.
The image density is differentiated by inverting the map on its support. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

/-- A compactly localized potential can always be used for the auxiliary model. -/
theorem extend_potential (hc : IsCompact U) (hd : ∀ x ∈ U, ContDiffAt ℝ 3 Φ x) :
    ∃ ψ : E → ℝ, ContDiff ℝ 3 ψ ∧ EqOn ψ Φ U := by
  let W := interior {x | ContDiffAt ℝ 3 Φ x}
  have hu : U ⊆ W := fun x hx => mem_interior_iff_mem_nhds.mpr ((hd x hx).eventually (by simp))
  obtain ⟨a,ha,h₁,_⟩ := (isOpen_interior (s := {x | ContDiffAt ℝ 3 Φ x})).exists_contDiff_support_eq
    (n := 3)
  have h₂ : ContDiff ℝ 3 a := h₁
  change support a = W at ha
  obtain ⟨r,hr,hb⟩ := positive_min hc (f := fun x => ‖a x‖) h₂.continuous.norm.continuousOn
    (fun x hx => norm_pos_iff.mpr (show x ∈ support a from ha.symm ▸ hu hx))
  let β : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => (1-β (a x))*Φ x,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ W
    · have he : ContDiffAt ℝ 3 Φ x := interior_subset h
      exact (contDiffAt_const.sub (β.contDiff.comp h₂).contDiffAt).mul he
    have hz : a x = 0 := not_ne_iff.mp (fun hn => h (ha ▸ (show x ∈ support a from hn)))
    have hn : a x ∈ ball 0 β.rIn := by rw [hz]; exact mem_ball_self β.rIn_pos
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h₂.continuous.continuousAt.eventually
      (β.eventuallyEq_one_of_mem_ball hn)] with y hy
    simp [show β (a y) = 1 from hy]
  intro x hx
  change (1-β (a x))*Φ x = Φ x
  rw [β.zero_of_le_dist (by rw [dist_zero_right]; exact hb x hx),sub_zero,one_mul]

/-- Smooth away the cut locus, retaining the actual signed distance near the wall. -/
theorem extend_depth {r : ℝ} (w : Tube 1 U r) :
    ∃ F : E → ℝ, ContDiff ℝ 2 F ∧ (∀ x ∈ U, 0 < F x) ∧
      ∀ x ∈ frontier U, F =ᶠ[𝓝 x] depth U ∧ fderiv ℝ F x ≠ 0 := by
  let β : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by linarith [w.pos],by linarith [w.pos]⟩
  let F (x : E) := β (depth U x) * depth U x + (1-β (depth U x))
  refine ⟨F,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : |depth U x| < r
    · have ha : ContDiffAt ℝ 2 (depth U) x := w.smooth x h
      have hb := (β.contDiff (n := 2)).contDiffAt.comp x ha
      exact (hb.mul ha).add (contDiffAt_const.sub hb)
    have ht : β.rOut < |depth U x| := (half_lt_self w.pos).trans_le (le_of_not_gt h)
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [((depth_cont U).abs.continuousAt (x := x)).eventually
      (lt_mem_nhds ht)] with y hy
    have hz : β (depth U y) = 0 := β.zero_of_le_dist
      (by rw [dist_zero_right,Real.norm_eq_abs]; exact le_of_lt hy)
    simp [F,hz]
  · intro x hx
    have hp := (depth_pos w.opened w.ne).mpr hx
    by_cases h : β (depth U x) = 0
    · simp [F,h]
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne β.nonneg (Ne.symm h)) hp)
      (sub_nonneg.mpr β.le_one)
  intro x hx
  have hn : depth U x ∈ ball 0 β.rIn := by rw [depth_zero hx]; exact mem_ball_self β.rIn_pos
  have he : F =ᶠ[𝓝 x] depth U := by
    filter_upwards [(depth_cont U).continuousAt.eventually
      (β.eventuallyEq_one_of_mem_ball hn)] with y hy
    simp [F,show β (depth U y) = 1 from hy]
  refine ⟨he,?_⟩
  rw [he.fderiv_eq,(w.derivative (w.near hx)).fderiv]
  intro hz
  have ha := DFunLike.congr_fun hz (direction U x)
  simp [innerSL_apply_apply,unit w.opened w.regular w.ne] at ha

theorem lift_gradient {X : Body E} (p : GradientMap (interior X.U) Φ T M c L B)
    (hΦ : ∃ ψ : E → ℝ, EqOn ψ Φ X.U ∧ ∀ x ∈ X.U, ContDiffAt ℝ 3 ψ x) :
    ∃ P : X.Gradient, EqOn P.T T X.U ∧ EqOn (fderiv ℝ P.T) M X.U := by
  obtain ⟨ψ,hψ,hψ'⟩ := hΦ
  obtain ⟨φ,hφ,he⟩ := extend_potential X.compact hψ'
  let S := fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
  have hs : ContDiff ℝ 2 S := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (hφ.fderiv_right (m := 2) (by norm_num))
  have hg (x : E) : HasGradientAt φ (S x) x :=
    (hφ.differentiable (by norm_num) x).hasFDerivAt.hasGradientAt
  have hf := p.grad
  have hj := p.jac
  have hl := p.ell
  rw [X.closure_int] at hf hj hl
  have ht : EqOn S T X.U := by
    intro x hx
    apply (InnerProductSpace.toDual ℝ E).injective
    exact (X.unique_on x hx).eq (hg x).hasFDerivAt.hasFDerivWithinAt
      ((hf x hx).congr' (he.trans hψ) hx)
  have hm : EqOn (fderiv ℝ S) M X.U := by
    intro x hx
    exact (X.unique_on x hx).eq (hs.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
      ((hj x hx).congr' ht hx)
  refine ⟨⟨S,φ,c,p.cpos,hφ,hg,hs,?_⟩,ht,hm⟩
  intro x hx v
  rw [hm hx,real_inner_comm]
  exact (hl x hx v).1

variable [MeasurableSpace E] [BorelSpace E]

theorem lift_body [Nontrivial E] (hf : DomainDensity U f) (hv : Convex ℝ U)
    (hw : RegularBoundary U) (hd : ContDiffOn ℝ 1 f (closure U)) :
    ∃ X : Body E, interior X.U = U ∧ X.f = f ∧
      ∀ x ∈ frontier U, X.F =ᶠ[𝓝 x] depth U := by
  obtain ⟨_,w⟩ := regular_tube hf.opened hf.bounded hf.ne hw
  obtain ⟨F,hF,hp,he⟩ := extend_depth w
  have hi : interior (closure U) = U := (hv.interior_closure_eq_interior_of_nonempty_interior
    (hf.opened.interior_eq.symm ▸ hf.ne)).trans hf.opened.interior_eq
  have hb {x : E} (hx : x ∈ closure U) (hn : x ∉ interior (closure U)) : x ∈ frontier U :=
    ⟨hx,fun h => hn (hi.symm ▸ interior_subset h)⟩
  obtain ⟨o,ho⟩ := hf.ne
  exact ⟨⟨closure U,o,F,f,hf.bounded.isCompact_closure,hv.closure,hi.symm ▸ ho,hF,
    hi.symm ▸ hp,fun _ hx hn => ((he _ (hb hx hn)).1.eq_of_nhds).trans (depth_zero (hb hx hn)),
    fun _ hx hn => (he _ (hb hx hn)).2,hd,hf.pos⟩,hi,rfl,fun x hx => (he x hx).1⟩

namespace Body.Gradient
variable {X : Body E} (P : X.Gradient)

omit [MeasurableSpace E] [BorelSpace E] in
theorem inverse_on (ho : P.T '' interior X.U = V) :
    ∃ S : E → E, MapsTo S (closure V) X.U ∧ RightInvOn S P.T (closure V) ∧
      DifferentiableOn ℝ S (closure V) := by
  let m := P.domainMap ho
  have hi : SurjOn P.T X.U (closure V) := by
    have he := m.image_closure
    rw [X.closure_int] at he
    exact he.ge
  let S := invFunOn P.T X.U
  have hs : MapsTo S (closure V) X.U := hi.mapsTo_invFunOn
  have he : RightInvOn S P.T (closure V) := hi.rightInvOn_invFunOn
  have hl : LipschitzOnWith ⟨P.ellipticity⁻¹,(inv_pos.mpr P.pos).le⟩ S (closure V) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := m.lower
    rw [X.closure_int] at h
    change dist (S x) (S y) ≤ P.ellipticity⁻¹ * dist x y
    rw [le_inv_mul_iff₀ P.pos]
    have h' := h _ (hs hx) _ (hs hy)
    rwa [he hx,he hy] at h'
  refine ⟨S,hs,he,fun y hy => ?_⟩
  obtain ⟨A,hA⟩ := P.model.invertible (hs hy)
  have hd : HasFDerivWithinAt P.T A.toContinuousLinearMap X.U (S y) := by
    rw [hA]
    exact (P.smooth.differentiable (by norm_num) _).hasFDerivAt.hasFDerivWithinAt
  exact (HasFDerivWithinAt.of_local_left_inverse
    ((hl.continuousOn y hy).tendsto_nhdsWithin hs) hd hy
    (Eventually.mono self_mem_nhdsWithin fun _ hz => he hz)).differentiableWithinAt

theorem target_differentiable [IsProbabilityMeasure X.law]
    (hg : DomainDensity V g) (ho : P.T '' interior X.U = V)
    (hp : X.law.map P.T = SinkhornBoundary.law volume V g) :
    DifferentiableOn ℝ g (closure V) := by
  obtain ⟨S,hs,he,hd⟩ := P.inverse_on ho
  apply (((relative_smooth (P.logVolume_smooth 1)).differentiableOn one_ne_zero).comp hd hs).congr
  intro y hy
  rw [comp_apply,P.target_relative hg ho hp (hs hy),he hy]

end Body.Gradient
end NonAffineSinkhorn
