module
public import Formalization.SinkhornBoundary.Supplement.LayerTrace
public import Formalization.SinkhornBoundary.SurfaceCoefficient

/-! Surface change of variables via a volume change of variables for
the two weighted inner layers. This works for a nonconvex target and
uses the ordinary differential on the closed source. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Set E} {T : E → E} {M : E → E →L[ℝ] E} {f g Φ : E → ℝ}
  {c L B r d : ℝ} {k l : ℕ}

theorem frontier_ne [Nontrivial E] (hb : Bornology.IsBounded U) (h : U.Nonempty) :
    (frontier U).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨p,hp,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx (fun he ↦
    NormedSpace.unbounded_univ ℝ E (he ▸ hb))
  exact ⟨p,hp⟩

theorem regular_tube [Nontrivial E] (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hn : U.Nonempty) (hd : RegularBoundary U) : ∃ r, Tube 1 U r := by
  apply tubular ho hb _ le_rfl (frontier_ne hb hn)
  intro p hp
  obtain ⟨F,hc,hn,he⟩ := hd p hp
  exact ⟨F,hc.of_le (by norm_num),hn,he⟩

variable [MeasurableSpace E] [BorelSpace E]

namespace DomainMap
variable (m : DomainMap U V T M c) (u : Tube k U r) (w : Tube l V d)
include m u w

theorem surface_change (hg : ContinuousOn g (closure V)) :
    (∫ y, g y ∂area V) =
      ∫ x, (M x).det * g (T x) * ‖(M x).inverse (outwardNormal U x)‖ ∂area U := by
  let F := fun x ↦ |(M x).det| * g (T x)
  let D := depth V ∘ T
  let A := fun p ↦ ‖M p (outwardNormal V (T p))‖
  have hm : MapsTo T (closure U) (closure V) := fun _ hx ↦
    m.image_closure ▸ mem_image_of_mem T hx
  have hc : ContinuousOn F (closure U) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn m.cont).abs.mul
      (hg.comp m.map_cont hm)
  have hd : ContinuousOn D (closure U) := (depth_cont V).comp_continuousOn m.map_cont
  have hn : ContinuousOn (outwardNormal V ∘ T) (frontier U) :=
    (normal_smooth w.opened w.regular).continuousOn.comp
      (m.map_cont.mono frontier_subset_closure) (fun _ hp ↦ m.frontier_mem u w hp)
  have ha : ContinuousOn A (frontier U) :=
    ((m.cont.mono frontier_subset_closure).clm_apply hn).norm
  have hl : ∀ x ∈ U, depth U x ≤ (1/c)*D x := by
    intro x hx
    rw [one_div,le_inv_mul_iff₀ m.cpos]
    exact m.lower_depth u w hx
  have ht := u.tent_limit hc hd (one_div_pos.mpr m.cpos) hl ha (S := stretchFactor U M)
    (fun p hp ↦ ⟨(m.stretch_bounds u w hp).1,(m.stretch_bounds u w hp).2,
      m.stretch_identity u w hp⟩) (fun _ hp ↦ m.depth_rate u w hp)
  have he : tentMass V g (depth V) = tentMass U F D := by
    funext h
    have he' := integral_image_eq_integral_abs_det_fderiv_smul volume u.opened.measurableSet
      (fun x hx ↦ (m.jac x (subset_closure hx)).mono subset_closure) (m.inj.mono subset_closure)
      (fun y ↦ g y * tent (depth V y/h))
    rw [m.image] at he'
    simp only [tentMass,he',F,D,Function.comp_apply,smul_eq_mul,mul_assoc]
  rw [← he] at ht
  have hi := tendsto_nhds_unique (w.normal_tent hg) ht
  apply (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp at hi
  refine hi.trans (integral_congr_ae ?_)
  filter_upwards [u.area_ae] with p hp
  simp only [F,stretchFactor,abs_of_pos (m.positive p hp.1).det_pos]

end DomainMap

theorem target_surface [Nontrivial E] (m : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hw : RegularBoundary V) (hv : T '' U = V)
    (hp : (law volume U f).map T = law volume V g) :
    (∫ y, g y ∂area V) =
      ∫ x, f x * ‖(M x).inverse (outwardNormal U x)‖ ∂area U := by
  obtain ⟨_,u⟩ := regular_tube hf.opened hf.bounded hf.ne hu
  obtain ⟨_,w⟩ := regular_tube hg.opened hg.bounded hg.ne hw
  rw [(gradient_map m hf.opened hf.bounded hf.ne hv).surface_change u w hg.cont]
  apply integral_congr_ae
  filter_upwards [u.area_ae] with p h
  rw [m.jacobian hf hg hv hp p h.1]

def coefficient (U : Set E) (f : E → ℝ) (M : E → E →L[ℝ] E) :=
  -C * ∫ p, f p * normalDefect (M p) (outwardNormal U p) ∂area U

theorem area_zero_iff (u : Tube k U r) (hg : ContinuousOn g (frontier U))
    (hn : ∀ x ∈ frontier U, 0 ≤ g x) :
    (∫ p, g p ∂area U) = 0 ↔ ∀ p ∈ frontier U, g p = 0 := by
  rw [integral_eq_zero_iff_of_nonneg_ae (u.area_ae.mono hn) (u.area_int hg)]
  refine ⟨fun he p hp ↦ ?_,fun he ↦ u.area_ae.mono he⟩
  by_contra hne
  have hu : g ⁻¹' {y | y ≠ 0} ∈ 𝓝[frontier U] p :=
    (hg p hp).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne)
  obtain ⟨W,hw,hp',hsub⟩ := mem_nhdsWithin.mp hu
  have hz : ∀ᵐ y ∂area U, y ∉ W := by
    filter_upwards [he,u.area_ae] with y hy hy'
    exact fun h ↦ (hsub ⟨h,hy'⟩ : g y ≠ 0) hy
  exact (u.area_pos hp hw hp').ne' (by simpa [ae_iff] using hz)

theorem cancellation [Nontrivial E] (m : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hu : RegularBoundary U) :
    (∀ p ∈ frontier U, 0 ≤ f p * normalDefect (M p) (outwardNormal U p)) ∧
    coefficient U f M ≤ 0 ∧
    (coefficient U f M = 0 ↔ ∀ p ∈ frontier U, M p (outwardNormal U p) = outwardNormal U p) := by
  obtain ⟨_,u⟩ := regular_tube hf.opened hf.bounded hf.ne hu
  have hp := m.positive hf.opened hf.ne
  let g := fun p ↦ f p * normalDefect (M p) (outwardNormal U p)
  have hn := (normal_smooth hf.opened hu).continuousOn
  have hi := ((inverse_continuousOn m.jac_cont hp).mono frontier_subset_closure).clm_apply hn
  have hc : ContinuousOn g (frontier U) :=
    (hf.cont.mono frontier_subset_closure).mul ((continuousOn_const.add hi.norm).sub
      (continuousOn_const.mul (hn.inner hi).sqrt))
  have hnn : ∀ p ∈ frontier U, 0 ≤ g p := (m.surface_cancellation hf hu).1
  have hC : 0 < C := lt_trans (by positivity) strict_constants.1
  refine ⟨hnn,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
    (integral_nonneg_of_ae (u.area_ae.mono hnn)),?_⟩
  change -C * (∫ p, g p ∂area U) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (neg_ne_zero.mpr hC.ne'),area_zero_iff u hc hnn]
  refine forall_congr' fun p ↦ forall_congr' fun h ↦ ?_
  unfold g
  rw [mul_eq_zero,or_iff_right (hf.pos p h.1).ne',
    ((hp p h.1).normal_defect (regular_normal hf.opened hu h).unit).2.2]

end SinkhornBoundary.Collar
