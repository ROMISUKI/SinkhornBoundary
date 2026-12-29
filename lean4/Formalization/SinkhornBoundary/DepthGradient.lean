module

public import Formalization.SinkhornBoundary.WallInverse

/-! ## Gradient of the signed distance and the derivative of the unit normal -/

@[expose] public section
noncomputable section

open InnerProductSpace Set Filter
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {x p : E} {k : ℕ}

def shape (U : Set E) (x : E) := fderiv ℝ (extendedNormal U) x

def depthDifferential (U : Set E) (x : E) := -(innerSL ℝ (extendedNormal U x))

theorem extendedNormal_wall (hp : p ∈ frontier U) :
    extendedNormal U p = outwardNormal U p := by rw [extendedNormal,foot_wall hp]

theorem extendedNormal_unit (ho : IsOpen U) (hd : RegularBoundary U)
    (hne : (frontier U).Nonempty) (x : E) : ‖extendedNormal U x‖ = 1 :=
  (regular_normal ho hd (foot_spec hne x).1).unit

theorem foot_tangent (ho : IsOpen U) (hd : RegularBoundary U) (hne : (frontier U).Nonempty)
    (hf : DifferentiableAt ℝ (foot U) x) (v : E) :
    ⟪extendedNormal U x,fderiv ℝ (foot U) x v⟫ = 0 := by
  obtain ⟨F,hc,hn,he⟩ := hd _ (foot_spec hne x).1
  have h : F ∘ foot U =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hf.continuousAt.eventually (defining_frontier ho hc hn he)] with y hy
    exact hy.mp (foot_spec hne y).1
  have hi := ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq h)
  have h₀ : fderiv ℝ F (foot U x) (fderiv ℝ (foot U) x v) = 0 :=
    DFunLike.congr_fun hi v
  rw [extendedNormal,(chart_outward ho (foot_spec hne x).1 hc hn he).normal_eq,
    chartNormal,inner_neg_left,real_inner_smul_left,chartGradient,toDual_symm_apply,h₀,mul_zero,
    neg_zero]

theorem shape_tangent (ho : IsOpen U) (hd : RegularBoundary U) (hne : (frontier U).Nonempty)
    (hn : DifferentiableAt ℝ (extendedNormal U) x) (v : E) :
    ⟪extendedNormal U x,shape U x v⟫ = 0 := by
  have hu : (fun y => ‖extendedNormal U y‖^2) = fun _ => (1:ℝ) := by
    funext y; rw [extendedNormal_unit ho hd hne,one_pow]
  have hh := hn.hasFDerivAt.norm_sq
  rw [hu] at hh
  have he := DFunLike.congr_fun (hh.unique (hasFDerivAt_const 1 x)) v
  simp only [two_smul,add_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,zero_apply] at he
  unfold shape
  linarith only [he]

theorem signedDepth_deriv (ho : IsOpen U) (hd : RegularBoundary U) (hne : (frontier U).Nonempty)
    (hc : DifferentiableAt ℝ (wallCoords U) x) (hn : DifferentiableAt ℝ (extendedNormal U) x) :
    HasFDerivAt (signedDepth U) (depthDifferential U x) x := by
  have hf : DifferentiableAt ℝ (foot U) x := hc.snd
  have hs : DifferentiableAt ℝ (signedDepth U) x := hc.fst
  have he : (foot U - signedDepth U • extendedNormal U) = id :=
    funext (normalRay_coords ho hd hne)
  have hg := hf.hasFDerivAt.sub (hs.hasFDerivAt.smul hn.hasFDerivAt)
  rw [he] at hg
  apply hs.hasFDerivAt.congr_fderiv
  ext v
  have hw := DFunLike.congr_fun (hg.unique (hasFDerivAt_id x)) v
  change fderiv ℝ (foot U) x v -
    (signedDepth U x • shape U x v + fderiv ℝ (signedDepth U) x v • extendedNormal U x) = v at hw
  have hh := congrArg (fun w => ⟪extendedNormal U x,w⟫) hw
  simp only [inner_sub_right,foot_tangent ho hd hne hf,inner_add_right,real_inner_smul_right,
    shape_tangent ho hd hne hn,real_inner_self_eq_norm_sq,extendedNormal_unit ho hd hne,one_pow] at hh
  change _ = -⟪extendedNormal U x,v⟫
  linarith only [hh]

theorem SmoothWall.distance_smooth (h : SmoothWall U k) (hk : 1 ≤ k) (ho : IsOpen U)
    (hp : p ∈ frontier U) : ContDiffAt ℝ (k+1) (signedDepth U) p ∧
      ∀ᶠ x in 𝓝 p, HasFDerivAt (signedDepth U) (depthDifferential U x) x := by
  obtain ⟨hc,hn,-⟩ := h.local_coords hk ho hp
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he : ∀ᶠ x in 𝓝 p, HasFDerivAt (signedDepth U) (depthDifferential U x) x := by
    filter_upwards [hc.eventually (by simp),hn.eventually (by simp)] with x hx hx'
    exact signedDepth_deriv ho (h.regular hk) ⟨p,hp⟩ (hx.differentiableAt hk')
      (hx'.differentiableAt hk')
  have hj : ContDiffAt ℝ k (depthDifferential U) p :=
    ((innerSL ℝ (E := E)).contDiff.contDiffAt.comp p hn).neg
  exact ⟨contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,he,fun _ hx => hx⟩,hj⟩,he⟩

theorem shape_normal (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    shape U p (outwardNormal U p) = 0 := by
  obtain ⟨-,hn,he⟩ := hd.smooth.local_coords le_rfl ho hp
  let n := outwardNormal U p
  let w := fun t : ℝ => p-t • n
  have hw : HasDerivAt w (-n) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const n).const_sub p)
  have h₀ : w 0 = p := by simp [w]
  have ht : Tendsto (fun t : ℝ => (t,p)) (𝓝 0) (𝓝 (0,p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h : extendedNormal U ∘ w =ᶠ[𝓝 0] fun _ => n := by
    filter_upwards [ht.eventually he] with t h'
    have hf : foot U (w t) = p := congrArg Prod.snd (h' hp)
    rw [Function.comp_apply,extendedNormal,hf]
  have hg : HasFDerivAt (extendedNormal U) (shape U p) (w 0) := by
    rw [h₀]; exact (hn.differentiableAt (by norm_num)).hasFDerivAt
  have hv := (hg.comp_hasDerivAt 0 hw).unique ((hasDerivAt_const (0:ℝ) n).congr_of_eventuallyEq h)
  rwa [map_neg,neg_eq_zero] at hv

end SinkhornBoundary
