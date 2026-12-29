module

public import Formalization.NonAffineSinkhorn.General
public import Formalization.SinkhornBoundary.SurfaceCoefficient

/-! The normal factors of the three first coefficients in the same source
coordinates. The defining function is only prescribed on the body. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary NormedSpace
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (X : Body E) {x : E}

omit [FiniteDimensional ℝ E] in
theorem frontier_int : frontier (interior X.U) = X.U \ interior X.U := by
  rw [frontier,interior_interior,X.convex.closure_interior_eq_closure_of_nonempty_interior
    ⟨_,X.center⟩,X.compact.isClosed.closure_eq]

def gaugeAt (x : E) := gauge (shifted X.identity.model X.o) (x-X.o)

theorem gauge_at : X.gaugeAt x = 1 ↔ x ∈ X.U \ interior X.U := by
  have hv : Convex ℝ (shifted X.identity.model X.o) := X.convex.translate_preimage_right X.o
  rw [gaugeAt,gauge_eq_one_iff_mem_frontier hv
    (shifted_nhds (s := X.identity.model) X.center)]
  change x-X.o ∈ frontier ((Homeomorph.addLeft X.o) ⁻¹' X.U) ↔ _
  rw [← Homeomorph.preimage_frontier,mem_preimage,frontier,X.compact.isClosed.closure_eq]
  simp

theorem gauge_inside : X.gaugeAt x < 1 ↔ x ∈ interior X.U := by
  have hv : Convex ℝ (shifted X.identity.model X.o) := X.convex.translate_preimage_right X.o
  rw [gaugeAt,gauge_lt_one_iff_mem_interior hv
    (shifted_nhds (s := X.identity.model) X.center)]
  change x-X.o ∈ interior ((Homeomorph.addLeft X.o) ⁻¹' X.U) ↔ _
  rw [← Homeomorph.preimage_interior,mem_preimage]
  simp

theorem edge_onto (hx : x ∈ X.U \ interior X.U) :
    ∃ u : Dir E, X.identity.edgePt u = x := by
  have hn : x-X.o ≠ 0 := sub_ne_zero.mpr fun h => hx.2 (h.symm ▸ X.center)
  let u : Dir E := ⟨normalize (x-X.o),mem_sphere_zero_iff_norm.mpr (norm_normalize hn)⟩
  refine ⟨u,?_⟩
  have he : gauge (shifted X.identity.model X.o) (x-X.o) = 1 := X.gauge_at.mpr hx
  change X.o + (gauge (shifted X.identity.model X.o) (normalize (x-X.o)))⁻¹ •
    normalize (x-X.o) = x
  rw [show gauge (shifted X.identity.model X.o) (normalize (x-X.o)) = ‖x-X.o‖⁻¹ by
    rw [NormedSpace.normalize,gauge_smul_of_nonneg (by positivity),smul_eq_mul,he,mul_one],
    inv_inv,norm_smul_normalize,add_sub_cancel]

/-- Outside the body, compare `x` to the point with gauge one on the
same ray. Strict differentiability controls the difference of the two values. -/
theorem sign_near (hx : x ∈ X.U \ interior X.U) :
    ∀ᶠ y in 𝓝 x, y ∈ interior X.U ↔ 0 < X.F y := by
  let z := fun y => X.o + (X.gaugeAt y)⁻¹ • (y-X.o)
  let D := fderiv ℝ X.F x
  have hc : Continuous X.gaugeAt :=
    (continuous_gauge (X.convex.translate_preimage_right X.o)
      (shifted_nhds (s := X.identity.model) X.center)).comp (continuous_id.sub continuous_const)
  have he := X.gauge_at.mpr hx
  have ht : Tendsto z (𝓝 x) (𝓝 x) := by
    have h : ContinuousAt z x := continuousAt_const.add
      ((hc.continuousAt.inv₀ (he.trans_ne one_ne_zero)).smul (continuousAt_id.sub continuousAt_const))
    simpa [z,he] using h.tendsto
  have hp : 0 < D (X.o-x) := X.identity.defining.transverse hx.1 hx.2 X.center
  let b := D (X.o-x)/(‖X.o-x‖+1)
  have hb : 0 < b := by unfold b; positivity
  have hle : b*‖X.o-x‖ < D (X.o-x) := by
    have h : b*(‖X.o-x‖+1) = D (X.o-x) := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd := X.smooth.contDiffAt.hasStrictFDerivAt_fderiv (x := x) (by norm_num)
  have hv := (hd.isLittleO.comp_tendsto (ht.prodMk_nhds tendsto_id)).bound hb
  have hw := (tendsto_const_nhds (x := X.o)).sub ht
  filter_upwards [hv,(hw.norm.const_mul b).eventually_lt (D.continuous.continuousAt.tendsto.comp hw)
    hle] with y hy hl
  refine ⟨X.inside y,fun h => ?_⟩
  by_contra ho
  have ha := le_of_not_gt (mt X.gauge_inside.mp ho)
  have hg := zero_lt_one.trans_le ha
  have hz : z y ∈ X.U \ interior X.U := by
    apply X.gauge_at.mp
    rw [gaugeAt,show z y-X.o = (X.gaugeAt y)⁻¹ • (y-X.o) from add_sub_cancel_left _ _,
      gauge_smul_of_nonneg (inv_pos.mpr hg).le,smul_eq_mul]
    exact inv_mul_cancel₀ hg.ne'
  have hm : z y-y = (X.gaugeAt y-1) • (X.o-z y) := by
    have hu : X.gaugeAt y • (z y-X.o) = y-X.o := by
      rw [show z y-X.o = (X.gaugeAt y)⁻¹ • (y-X.o) from add_sub_cancel_left _ _,
        smul_inv_smul₀ hg.ne']
    rw [sub_smul,one_smul,← neg_sub (z y) X.o,smul_neg,hu]
    abel
  change ‖X.F (z y)-X.F y-D (z y-y)‖ ≤ b*‖z y-y‖ at hy
  change b*‖X.o-z y‖ < D (X.o-z y) at hl
  rw [X.zero _ hz.1 hz.2,hm,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)] at hy
  linarith only [h,(abs_le.mp hy).1,mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr ha)]

theorem outward (hx : x ∈ X.U \ interior X.U) :
    Outward (interior X.U) x (chartNormal X.F x) :=
  chart_outward isOpen_interior (X.frontier_int.symm ▸ hx) X.smooth.contDiffAt
    (X.regular _ hx.1 hx.2) (X.sign_near hx)

theorem self_speed (hx : x ∈ X.U \ interior X.U) :
    X.identity.model.speed X.F x = ‖chartGradient X.F x‖ := by
  let v := chartGradient X.F x
  have he : (fderiv ℝ X.identity.T x).inverse v = v := by
    apply (X.identity.model.invertible hx.1).inverse_apply_eq.mpr
    change v = fderiv ℝ (id : E → E) x v
    simp
  change √(X.F x ^ 2 + fderiv ℝ X.F x ((fderiv ℝ X.identity.T x).inverse v)) = ‖v‖
  rw [he,show fderiv ℝ X.F x v = ⟪v,v⟫ from InnerProductSpace.toDual_symm_apply.symm,
    real_inner_self_eq_norm_sq,X.zero _ hx.1 hx.2]
  simp

namespace Gradient
variable {X} (P : X.Gradient)

theorem positive_map (hx : x ∈ X.U) : PositiveMap (fderiv ℝ P.T x) := by
  constructor
  · intro u v
    exact (P.model.symmetric x u v).trans (real_inner_comm _ _)
  intro v hv
  rw [real_inner_comm]
  exact (mul_pos P.pos (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (P.lower x hx v)

theorem normal_image (hx : x ∈ X.U) : P.normalVector x = P.inv x (chartGradient X.F x) := by
  apply ext_inner_right ℝ
  intro w
  rw [normalVector,InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,
    inv,(P.positive_map hx).inverse.inner,chartGradient,InnerProductSpace.toDual_symm_apply]

theorem normal_speeds (hx : x ∈ X.U \ interior X.U) :
    let n := outwardNormal (interior X.U) x
    let M := fderiv ℝ P.T x
    P.model.speed X.F x = X.identity.model.speed X.F x * normalScale M n ∧
    P.speed x = X.identity.model.speed X.F x * ‖M.inverse n‖ := by
  let v := chartGradient X.F x
  let n := outwardNormal (interior X.U) x
  let M := fderiv ℝ P.T x
  have hv : 0 < ‖v‖ := by
    rw [← X.self_speed hx]
    exact X.identity.defining.speed_pos hx.1
  have he : v = -(‖v‖ • n) := by
    unfold n
    rw [(X.outward hx).normal_eq,chartNormal,smul_neg,neg_neg,smul_inv_smul₀ hv.ne']
  dsimp only
  rw [X.self_speed hx,P.speed_eq hx.1 hx.2,P.normal_image hx.1]
  change √(X.F x^2 + fderiv ℝ X.F x (M.inverse v)) = ‖v‖ * √⟪n,M.inverse n⟫ ∧
    ‖M.inverse v‖ = ‖v‖ * ‖M.inverse n‖
  have h₁ : ⟪v,M.inverse v⟫ = ‖v‖^2 * ⟪n,M.inverse n⟫ := by
    calc
      _ = ⟪-(‖v‖ • n),M.inverse (-(‖v‖ • n))⟫ := congrArg (fun u => ⟪u,M.inverse u⟫) he
      _ = _ := by rw [map_neg,map_smul,inner_neg_left,inner_neg_right,real_inner_smul_left,
                    real_inner_smul_right]; ring
  constructor
  · rw [show fderiv ℝ X.F x (M.inverse v) = ⟪v,M.inverse v⟫ from
      InnerProductSpace.toDual_symm_apply.symm,h₁,X.zero _ hx.1 hx.2,zero_pow (by decide : 2 ≠ 0),
      zero_add,sqrt_mul (sq_nonneg _),sqrt_sq hv.le]
  calc
    _ = ‖M.inverse (-(‖v‖ • n))‖ := congrArg (fun u => ‖M.inverse u‖) he
    _ = _ := by rw [map_neg,map_smul,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hv]

end Gradient
end NonAffineSinkhorn.Body
