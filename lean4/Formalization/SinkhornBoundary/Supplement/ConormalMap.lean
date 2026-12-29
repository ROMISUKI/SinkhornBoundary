module
public import Formalization.SinkhornBoundary.Supplement.CollarTaylor
public import Formalization.SinkhornBoundary.MetricTensor
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Normal stretch under a positive symmetric differential. The map and
its differential need only be given on the closed source. The conormal
identity follows by testing the one-sided derivatives in inward directions. -/
@[expose] public noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Set E} {T : E → E} {M : E → E →L[ℝ] E} {Φ : E → ℝ}
  {x p : E} {c L B r d : ℝ} {k l : ℕ}

structure DomainMap (U V : Set E) (T : E → E) (M : E → E →L[ℝ] E) (c : ℝ) : Prop where
  bounded : Bornology.IsBounded U
  image : T '' U = V
  jac : ∀ x ∈ closure U, HasFDerivWithinAt T (M x) (closure U) x
  cont : ContinuousOn M (closure U)
  positive : ∀ x ∈ closure U, PositiveMap (M x)
  cpos : 0 < c
  lower : ∀ x ∈ closure U, ∀ y ∈ closure U, c * dist x y ≤ dist (T x) (T y)

def stretchFactor (U : Set E) (M : E → E →L[ℝ] E) (p : E) :=
  ‖(M p).inverse (outwardNormal U p)‖

theorem gradient_lower (m : GradientMap U Φ T M c L B) (x) (hx : x ∈ closure U)
    (y) (hy : y ∈ closure U) : c * dist x y ≤ dist (T x) (T y) := by
  by_cases h : x = y
  · simp [h]
  have he := (m.cubic.sym_bounds ⟨x,hx⟩ ⟨y,hy⟩).1
  rw [symmetrize_directed] at he
  change c * dist x y ^ 2 ≤ ⟪T x - T y,x-y⟫ at he
  have hi := he.trans (real_inner_le_norm _ _)
  rw [← dist_eq_norm,← dist_eq_norm,sq,← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (dist_pos.mpr h)

theorem gradient_map (m : GradientMap U Φ T M c L B) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hn : U.Nonempty) (hv : T '' U = V) :
    DomainMap U V T M c :=
  ⟨hb,hv,m.jac,m.jac_cont,m.positive ho hn,m.cpos,gradient_lower m⟩

theorem polar_unique {n a : E} (hn : ‖n‖ = 1) (ha : a ≠ 0)
    (h : ∀ v, ⟪n,v⟫ < 0 → ⟪a,v⟫ ≤ 0) : a = ‖a‖ • n := by
  let b := ‖a‖⁻¹ • a
  have hp := norm_pos_iff.mpr ha
  have hb : ‖b‖ = 1 := by rw [show b = ‖a‖⁻¹ • a from rfl,norm_smul_of_nonneg
    (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  have he : n = b := by
    by_contra hne
    have hi := (inner_lt_one_iff_real_of_norm_eq_one hn hb).mpr hne
    have hs : ⟪n,b-n⟫ < 0 := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hn,one_pow]
      exact sub_neg.mpr hi
    have ht : 0 < ⟪b,b-n⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hb,one_pow,real_inner_comm]
      exact sub_pos.mpr hi
    apply ht.not_ge
    unfold b
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (h _ hs)
  rw [he,show b = ‖a‖⁻¹ • a from rfl,smul_inv_smul₀ hp.ne']

theorem inward_quotient {f : E → ℝ} {D : E →L[ℝ] ℝ} {v : E}
    (hd : HasFDerivWithinAt f D (closure U) p) (hz : f p = 0)
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, p+t • v ∈ U) :
    Tendsto (fun t : ℝ ↦ f (p+t • v)/t) (𝓝[>] 0) (𝓝 (D v)) := by
  let S := {t : ℝ | p+t • v ∈ closure U}
  have hs : S ∈ 𝓝[>] (0:ℝ) := hv.mono fun _ h ↦ subset_closure h
  have hl : HasDerivAt (fun t : ℝ ↦ p+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have he := hd.comp_hasDerivWithinAt_of_eq (0:ℝ) (hl.hasDerivWithinAt (s := S))
    (fun _ hx ↦ hx) (by simp)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    (he.mono_of_mem_nhdsWithin hs)
  refine ht.congr' (.of_forall fun t ↦ ?_)
  simp only [slope_def_field,Function.comp_apply,zero_smul,add_zero,hz,sub_zero]

namespace DomainMap
variable [FiniteDimensional ℝ E] (m : DomainMap U V T M c) (u : Tube k U r) (w : Tube l V d)
include m

omit [FiniteDimensional ℝ E] in
theorem inj : InjOn T (closure U) := by
  intro x hx y hy he
  have h := m.lower x hx y hy
  rw [he,dist_self] at h
  by_contra hne
  exact (mul_pos m.cpos (dist_pos.mpr hne)).not_ge h

omit [FiniteDimensional ℝ E] in
theorem map_cont : ContinuousOn T (closure U) := fun x hx ↦ (m.jac x hx).continuousWithinAt

omit [FiniteDimensional ℝ E] in
theorem maps : MapsTo T U V := m.image ▸ mapsTo_image T U

theorem image_closure : T '' closure U = closure V := by
  rw [image_closure_of_isCompact m.bounded.isCompact_closure m.map_cont,m.image]

include u w
theorem image_frontier : T '' frontier U = frontier V := by
  ext y
  rw [frontier,frontier,u.opened.interior_eq,w.opened.interior_eq]
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    refine ⟨m.image_closure ▸ mem_image_of_mem T hx,fun h ↦ ?_⟩
    rw [← m.image] at h
    obtain ⟨z,hz,he⟩ := h
    exact hx' (m.inj (subset_closure hz) hx he ▸ hz)
  · rintro ⟨hy,h⟩
    rw [← m.image_closure] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,⟨hx,fun h' ↦ h (m.maps h')⟩,rfl⟩

theorem frontier_mem (hp : p ∈ frontier U) : T p ∈ frontier V := by
  rw [← m.image_frontier u w]; exact mem_image_of_mem T hp

theorem lower_depth (hx : x ∈ U) : c * depth U x ≤ depth V (T x) := by
  obtain ⟨hp,he⟩ := nearest w.ne (T x)
  rw [← m.image_frontier u w] at hp
  obtain ⟨p,hp,hp'⟩ := hp
  rw [abs_of_pos ((depth_pos w.opened w.ne).mpr (m.maps hx)),← hp'] at he
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dist_depth_le hp)) m.cpos.le).trans
    ((m.lower x (subset_closure hx) p hp.1).trans_eq he)

theorem depth_slope (hp : p ∈ frontier U) {v : E} (hv : ⟪outwardNormal U p,v⟫ < 0) :
    Tendsto (fun t : ℝ ↦ depth V (T (p+t • v))/t) (𝓝[>] 0)
      (𝓝 (-⟪M p (outwardNormal V (T p)),v⟫)) := by
  have hp' := m.frontier_mem u w hp
  have hd := (w.derivative (w.near hp')).comp_hasFDerivWithinAt p (m.jac p hp.1)
  have he := inward_quotient hd (depth_zero hp')
    ((regular_normal u.opened u.regular hp).inward v hv)
  rwa [ContinuousLinearMap.comp_apply,neg_apply,innerSL_apply_apply,direction_frontier hp',
    ← (m.positive p hp.1).inner] at he

theorem pullback (hp : p ∈ frontier U) :
    M p (outwardNormal V (T p)) = ‖M p (outwardNormal V (T p))‖ • outwardNormal U p := by
  have hn := (regular_normal w.opened w.regular (m.frontier_mem u w hp)).unit
  refine polar_unique (regular_normal u.opened u.regular hp).unit ?_ (fun v hv ↦ ?_)
  · intro he
    have hz := (m.positive p hp.1).injective (he.trans (map_zero _).symm)
    simp [hz] at hn
  · apply neg_nonneg.mp
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (m.depth_slope u w hp hv)
    filter_upwards [self_mem_nhdsWithin,(regular_normal u.opened u.regular hp).inward v hv]
      with t ht hi
    exact (div_pos ((depth_pos w.opened w.ne).mpr (m.maps hi)) ht).le

theorem stretch_identity (hp : p ∈ frontier U) :
    ‖M p (outwardNormal V (T p))‖ * stretchFactor U M p = 1 := by
  have he := congrArg (M p).inverse (m.pullback u w hp)
  rw [(m.positive p hp.1).invertible.inverse_apply_self,map_smul] at he
  have hn := (regular_normal w.opened w.regular (m.frontier_mem u w hp)).unit
  rw [he,norm_smul_of_nonneg (norm_nonneg _)] at hn
  exact hn

theorem depth_rate (hp : p ∈ frontier U) :
    Tendsto (fun t : ℝ ↦ depth V (T (along U p t))/t) (𝓝[>] 0)
      (𝓝 ‖M p (outwardNormal V (T p))‖) := by
  have hn := (regular_normal u.opened u.regular hp).unit
  have he := m.depth_slope u w hp (v := -outwardNormal U p) (by
    rw [inner_neg_right,real_inner_self_eq_norm_sq,hn]; norm_num)
  rw [m.pullback u w hp,real_inner_smul_left,inner_neg_right,real_inner_self_eq_norm_sq,
    hn,one_pow,mul_neg_one,neg_neg] at he
  simpa only [along,smul_neg,sub_eq_add_neg] using he

theorem stretch_bounds (hp : p ∈ frontier U) :
    0 < stretchFactor U M p ∧ stretchFactor U M p ≤ 1/c := by
  have hc : c ≤ ‖M p (outwardNormal V (T p))‖ := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (m.depth_rate u w hp)
    filter_upwards [Ioo_mem_nhdsGT u.pos] with t ht
    have hd := (u.inverse p hp t (by rw [abs_of_pos ht.1]; exact ht.2)).2
    have hx := (depth_pos u.opened u.ne).mp (ht.1.trans_eq hd.symm)
    have h := m.lower_depth u w hx
    rw [hd] at h
    exact (le_div_iff₀ ht.1).mpr h
  have hi := m.stretch_identity u w hp
  have hs := pos_of_mul_pos_right (hi.symm ▸ zero_lt_one :
    0 < ‖M p (outwardNormal V (T p))‖ * stretchFactor U M p) (norm_nonneg _)
  refine ⟨hs,(le_div_iff₀ m.cpos).mpr ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hc hs.le).trans_eq hi

end DomainMap
end SinkhornBoundary.Collar
