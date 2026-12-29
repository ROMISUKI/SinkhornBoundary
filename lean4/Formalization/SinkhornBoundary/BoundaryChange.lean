module

public import Formalization.SinkhornBoundary.AreaComparison
public import Formalization.SinkhornBoundary.TangentArea

/-! ## The boundary change of variables in the surface law

All comparisons use pairs of boundary points. For a gradient transport
the two-point derivative estimate follows on convex source chords, so no
smooth extension of the transport across the boundary is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory InnerProductSpace Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Set E} {p n : E} {T : E → E} {A : E →L[ℝ] E}
  {M : E → E →L[ℝ] E} {Φ f g : E → ℝ} {c L B : ℝ}

def tangentPart (n : E) (x : E) := x - ⟪n,x⟫ • n

theorem tangentPart_mem (hn : ‖n‖ = 1) (x : E) : tangentPart n x ∈ plane n := by
  change ⟪n,tangentPart n x⟫ = 0
  rw [tangentPart,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  ring

theorem GradientMap.dist_lower (h : GradientMap U Φ T M c L B)
    (x : E) (hx : x ∈ closure U) (y : E) (hy : y ∈ closure U) :
    c*dist x y ≤ dist (T x) (T y) := by
  by_cases he : x = y
  · simp [he]
  have hr := (h.cubic.sym_bounds ⟨x,hx⟩ ⟨y,hy⟩).1
  rw [symmetrize_directed] at hr
  change c*dist x y^2 ≤ ⟪T x-T y,x-y⟫ at hr
  apply le_of_mul_le_mul_right _ (dist_pos.mpr he)
  rw [mul_assoc,← sq]
  exact hr.trans ((real_inner_le_norm _ _).trans_eq (by rw [dist_eq_norm,dist_eq_norm]))

theorem GradientMap.strict_on (h : GradientMap U Φ T M c L B) (hp : p ∈ closure U)
    {S : Set E} (hs : S ⊆ closure U) : FirstOrderEq S p T (M p) := by
  intro ε he
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp
    ((h.jac_cont p hp).preimage_mem_nhdsWithin (ball_mem_nhds _ he))
  let D := ball p r ∩ closure U
  have hD : Convex ℝ D := (convex_ball _ _).inter h.convex.closure
  have hm (x) (hx : x ∈ D) : ‖M x-M p‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp (hr' hx)).le
  have hd (x) (hx : x ∈ D) := (h.jac _ hx.2).mono (show D ⊆ closure U from inter_subset_right)
  refine ⟨D,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
    (mem_of_superset self_mem_nhdsWithin hs),fun x hx y hy => ?_⟩
  rw [← map_sub,dist_eq_norm]
  exact hD.norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hm hy hx

theorem GradientMap.boundary_image (h : GradientMap U Φ T M c L B)
    (hu : IsOpen U) (hk : IsCompact (closure U)) (hv : IsOpen V) (he : T '' U = V) :
    T '' frontier U = frontier V := by
  subst V
  have hc : T '' closure U = closure (T '' U) :=
    h.map_cont.image_closure.antisymm (closure_minimal (image_mono subset_closure)
      (hk.image_of_continuousOn h.map_cont).isClosed)
  rw [frontier,frontier,hu.interior_eq,hv.interior_eq,h.inj.image_sdiff_subset subset_closure,hc]

variable [FiniteDimensional ℝ E]

theorem boundary_first_order (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    FirstOrderEq (frontier U) p id (tangentPart (outwardNormal U p)) := by
  obtain ⟨F,hc,hn,he⟩ := hd p hp
  have hn' := chart_outward ho hp hc hn he
  rw [hn'.normal_eq]
  have hpos : 0 < ‖chartGradient F p‖ := by
    rw [chartGradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hn
  intro ε hε
  obtain ⟨u,hu,hd'⟩ := (hc.hasStrictFDerivAt_fderiv (by norm_num)).approximates_deriv_on_nhds
    (c := ⟨ε*‖chartGradient F p‖,(mul_pos hε hpos).le⟩) (.inr (mul_pos hε hpos))
  have hz : ∀ᶠ x in 𝓝[frontier U] p, F x = 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (defining_frontier ho hc hn he)] with x hx hx'
    exact hx'.mp hx
  refine ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds hu) hz,fun x hx y hy => ?_⟩
  have hr := hd' _ hx.1 _ hy.1
  rw [show F x = 0 from hx.2,show F y = 0 from hy.2,sub_zero,zero_sub,norm_neg,
    Real.norm_eq_abs] at hr
  let n := chartNormal F p
  have hw : id x-id y-(tangentPart n x-tangentPart n y) = ⟪n,x-y⟫ • n := by
    simp only [tangentPart,id_eq,inner_sub_right,sub_smul]; abel
  have hv : ⟪n,x-y⟫ = -(‖chartGradient F p‖⁻¹ * fderiv ℝ F p (x-y)) := by
    rw [show n = chartNormal F p from rfl,chartNormal,inner_neg_left,
      real_inner_smul_left,chartGradient,toDual_symm_apply]
  rw [hw,norm_smul,hn'.unit,mul_one,Real.norm_eq_abs,hv,abs_neg,abs_mul,
    abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos,dist_eq_norm]
  change ε * ‖chartGradient F p‖ * ‖x-y‖ ≥ _ at hr
  exact hr.trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E]

theorem boundary_local_area (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U)
    (ha : PositiveMap A) (hc : 0 < c)
    (hl : ∀ x ∈ frontier U, ∀ y ∈ frontier U, c*dist x y ≤ dist (T x) (T y))
    (ht : FirstOrderEq (frontier U) p T A) :
    LocalArea μHE[surfaceDim E] μHE[surfaceDim E] (frontier U) T p
      (A.det * ‖A.inverse (outwardNormal U p)‖) := by
  let n := outwardNormal U p
  have hn := (regular_normal ho hd hp).unit
  have hf := boundary_first_order ho hd hp
  have hg : FirstOrderEq (frontier U) p T (A ∘ tangentPart n) := ht.trans (hf.linear A)
  intro b hb
  obtain ⟨a,ha₁,ha₂⟩ := choose_distortion hb 2
  obtain ⟨u,hu,hu'⟩ := hf.mass (surfaceDim E) zero_lt_one (by simp) ha₁
  obtain ⟨v,hv,hv'⟩ := hg.mass (surfaceDim E) hc hl ha₁
  refine ⟨_,inter_mem hu hv,fun s hs _ => ?_⟩
  have h₁ := hu' s (hs.trans inter_subset_left)
  have h₂ := hv' s (hs.trans inter_subset_right)
  rw [image_id] at h₁
  have hi : tangentPart n '' s ⊆ plane n := image_subset_iff.mpr fun x _ => tangentPart_mem hn x
  rw [image_comp,ha.tangent_area hn hi] at h₂
  exact (h₂.trans (h₁.symm.scale _) (zero_le_one.trans ha₁.le)).mono (by rwa [← sq])

def tangentJacobian (U : Set E) (M : E → E →L[ℝ] E) (x : E) :=
  (M x).det * ‖(M x).inverse (outwardNormal U x)‖

theorem boundary_integral (ho : IsOpen U) (hk : IsCompact (closure U)) (hd : RegularBoundary U)
    (hv : T '' frontier U = frontier V) (ht : ContinuousOn T (frontier U))
    (hm : ContinuousOn M (frontier U)) (ha : ∀ p ∈ frontier U, PositiveMap (M p))
    (hc : 0 < c) (hl : ∀ x ∈ frontier U, ∀ y ∈ frontier U, c*dist x y ≤ dist (T x) (T y))
    (hd' : ∀ p ∈ frontier U, FirstOrderEq (frontier U) p T (M p)) (g : E → ℝ) :
    (∫ y, g y ∂surfaceMeasure V) =
      ∫ x, tangentJacobian U M x * g (T x) ∂surfaceMeasure U := by
  have hi : InjOn T (frontier U) := by
    intro x hx y hy he
    by_contra hne
    have h := hl x hx y hy
    rw [he,dist_self] at h
    exact (mul_pos hc (dist_pos.mpr hne)).not_ge h
  have hj : ContinuousOn (tangentJacobian U M) (frontier U) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hm).mul
      (((inverse_continuousOn hm ha).clm_apply (normal_smooth ho hd).continuousOn).norm)
  have hp (p) (h : p ∈ frontier U) : 0 < tangentJacobian U M p := by
    refine mul_pos (ha _ h).det_pos (norm_pos_iff.mpr ?_)
    intro he
    have hn : outwardNormal U p = 0 := by
      rw [← (ha _ h).invertible.self_apply_inverse (outwardNormal U p),he,map_zero]
    have hu := (regular_normal ho hd h).unit
    simp [hn] at hu
  rw [surfaceMeasure_eq,surfaceMeasure_eq,← hv]
  exact area_integral (hk.of_isClosed_subset isClosed_frontier frontier_subset_closure) ht hi
    hj hp (fun p h => boundary_local_area ho hd h (ha _ h) hc hl (hd' _ h)) g

theorem GradientMap.boundary_integral (q : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hd : RegularBoundary U) (hv : IsOpen V)
    (he : T '' U = V) (g : E → ℝ) :
    (∫ y, g y ∂surfaceMeasure V) =
      ∫ x, tangentJacobian U M x * g (T x) ∂surfaceMeasure U :=
  SinkhornBoundary.boundary_integral hf.opened hf.bounded.isCompact_closure hd
    (q.boundary_image hf.opened hf.bounded.isCompact_closure hv he)
    (q.map_cont.mono frontier_subset_closure) (q.jac_cont.mono frontier_subset_closure)
    (fun x hx => q.positive hf.opened hf.ne x hx.1) q.cpos
    (fun x hx y hy => q.dist_lower x hx.1 y hy.1)
    (fun _ hx => q.strict_on hx.1 frontier_subset_closure) g

theorem GradientMap.target_surface (q : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g) (hd : RegularBoundary U)
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    (∫ y, g y ∂surfaceMeasure V) =
      ∫ x, f x * ‖(M x).inverse (outwardNormal U x)‖ ∂surfaceMeasure U := by
  rw [q.boundary_integral hf hd hg.opened hv]
  apply integral_congr_ae
  filter_upwards [surface_ae U] with x hx
  rw [tangentJacobian,q.jacobian hf hg hv hp _ hx.1]
  ring

end SinkhornBoundary
