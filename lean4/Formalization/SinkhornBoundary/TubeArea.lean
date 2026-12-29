module

public import Formalization.SinkhornBoundary.FlatCylinder
public import Formalization.SinkhornBoundary.Tube

/-! ## The volume formula in normal coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {k : ℕ} {r : ℝ} {z : ℝ × E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tube_snd (z : ℝ × E) :
    Tendsto Prod.snd (𝓝[tubeSet U r] z) (𝓝[frontier U] z.2) :=
  continuousAt_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx.2)

theorem ray_first_order (ho : IsOpen U) (hd : RegularBoundary U)
    (hz : z.2 ∈ frontier U) (r : ℝ) :
    FirstOrderEq (tubeSet U r) z (normalRay U)
      (tubeMatrix U z ∘ flatCylinder (outwardNormal U z.2)) := by
  let n := outwardNormal U z.2
  let w : ℝ × E → E := fun y => y.2-y.1 • extendedNormal U y.2
  let f : ℝ × E → E := fun y => y.2-y.1 • n
  have hn := (hd.smooth.local_coords le_rfl ho hz).2.1
  have hs : ContDiffAt ℝ 1 Prod.snd z := contDiffAt_snd
  have ht : ContDiffAt ℝ 1 Prod.fst z := contDiffAt_fst
  have hw : ContDiffAt ℝ 1 w z := hs.sub (ht.smul (hn.comp z hs))
  have hder := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub
    (hasFDerivAt_fst.smul ((hn.differentiableAt (by norm_num)).hasFDerivAt.comp z
      hasFDerivAt_snd))
  have H := FirstOrderEq.of_strict (U := tubeSet U r) (hw.hasStrictFDerivAt hder (by norm_num))
  have hm (x : ℝ × E) : tubeMatrix U z (f x) =
      x.2 - (z.1 • shape U z.2 x.2 + x.1 • extendedNormal U z.2) := by
    change (x.2-x.1 • n)-z.1 • shape U z.2 (x.2-x.1 • n) = _
    rw [map_sub,map_smul,show shape U z.2 n = 0 from shape_normal ho hd hz,
      smul_zero,sub_zero,extendedNormal_wall hz]
    unfold n
    abel
  have h₁ : FirstOrderEq (tubeSet U r) z (normalRay U) (tubeMatrix U z ∘ f) := by
    intro ε hε
    obtain ⟨s,hs',ha⟩ := H ε hε
    refine ⟨_,inter_mem hs' self_mem_nhdsWithin,fun x hx y hy => ?_⟩
    have he (a : ℝ × E) (ha : a ∈ tubeSet U r) : normalRay U a = w a := by
      simp only [w,normalRay,extendedNormal_wall ha.2]
    rw [he x hx.2,he y hy.2,Function.comp_apply,Function.comp_apply,hm,hm]
    exact ha x hx.1 y hy.1
  apply h₁.trans
  apply FirstOrderEq.linear
  intro ε hε
  obtain ⟨u,hu,h⟩ := boundary_first_order ho hd hz ε hε
  refine ⟨_,(tube_snd (U := U) (r := r) z) hu,fun x hx y hy => ?_⟩
  have he : f x - f y - (flatCylinder n x - flatCylinder n y) =
      x.2 - y.2 - (tangentPart n x.2 - tangentPart n y.2) := by
    simp only [f,flatCylinder]; abel
  rw [he]
  exact (h _ hx _ hy).trans (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _) hε.le)

variable [MeasurableSpace E] [BorelSpace E]

namespace Tube

variable (q : Tube U k r)
include q

theorem local_area (hb : Bornology.IsBounded U) (hz : z ∈ tubeSet U r) :
    LocalArea (volume.prod (surfaceMeasure U)) volume (tubeSet U r) (normalRay U) z
      (tubeJacobian U z) := by
  intro b h
  obtain ⟨a,ha,hb'⟩ := choose_distortion h 2
  obtain ⟨c,hc,hl⟩ := q.ray_lower
  obtain ⟨u,hu,hu'⟩ := (ray_first_order q.opened q.regular (z := z) hz.2 r).mass
    (Module.finrank ℝ E) hc hl ha
  obtain ⟨v,hv,hv'⟩ := boundary_cylinder q.opened q.regular hb hz.2 ha
  refine ⟨_,inter_mem hu ((tube_snd z) hv),fun s hs hms => ?_⟩
  have h₁ := hu' _ (hs.trans inter_subset_left)
  have h₂ := hv' s (fun _ hx => (hs hx).2) hms
  rw [euclideanHausdorffMeasure_eq_volume,image_comp,Measure.addHaar_image_continuousLinearMap,
    abs_of_pos (show 0 < LinearMap.det (tubeMatrix U z).toLinearMap from q.jac _ hz)] at h₁
  exact (h₁.trans (h₂.scale _) (zero_le_one.trans ha.le)).mono (by rwa [← sq])

theorem integral (hb : Bornology.IsBounded U) (g : E → ℝ) :
    (∫ x in collar U r, g x) =
      ∫ z, tubeJacobian U z * g (normalRay U z)
        ∂(volume.restrict (Icc (-r) r)).prod (surfaceMeasure U) := by
  let := surface_finite q.opened hb q.regular
  have hc := normalRay_cont q.opened q.regular (s := tubeSet U r) fun _ hz => hz.2
  have hj : ContinuousOn (tubeJacobian U) (tubeSet U r) :=
    fun _ hz => (tubeJacobian_cont q.opened q.regular hz.2).continuousWithinAt
  have he := area_integral q.strip_compact hc q.ray_inj hj q.jac
    (fun _ hz => q.local_area hb hz) g
  rw [q.image,tubeSet,← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem (surface_ae U)] at he
  exact he

theorem inside (hb : Bornology.IsBounded U) (g : E → ℝ) :
    (∫ x in collar U r ∩ U, g x) =
      ∫ z, tubeJacobian U z * g (normalRay U z)
        ∂(volume.restrict (Icc 0 r)).prod (surfaceMeasure U) := by
  let := surface_finite q.opened hb q.regular
  have he := q.integral hb (U.indicator g)
  rw [setIntegral_indicator q.opened.measurableSet,Measure.restrict_prod_eq_prod_univ] at he
  have hs : (Icc (-r) r ×ˢ (univ : Set E)) ∩ (Ioi 0 ×ˢ (univ : Set E)) =
      Ioc 0 r ×ˢ (univ : Set E) := by
    rw [prod_inter_prod,inter_self]
    congr 1
    ext x
    simp only [mem_inter_iff,mem_Icc,mem_Ioc,mem_Ioi]
    have := q.pos
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact (by constructor <;> grind)
  rw [← restrict_Ioc_eq_restrict_Icc,Measure.restrict_prod_eq_prod_univ,← hs,
    ← setIntegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),he]
  apply integral_congr_ae
  rw [← Measure.restrict_prod_eq_prod_univ,← Measure.restrict_eq_self_of_ae_mem (surface_ae U),
    Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod isClosed_frontier.measurableSet)] with z hz
  have hiff : normalRay U z ∈ U ↔ z ∈ Ioi 0 ×ˢ (univ : Set E) := by
    simp [q.mem_iff hz]
  simp only [indicator,hiff,mul_ite,mul_zero]

theorem inside_integrable (hb : Bornology.IsBounded U) {g : E → ℝ}
    (hg : ContinuousOn g (collar U r ∩ closure U)) :
    Integrable (fun z => tubeJacobian U z * g (normalRay U z))
      ((volume.restrict (Icc 0 r)).prod (surfaceMeasure U)) := by
  let := surface_finite q.opened hb q.regular
  let s := Icc 0 r ×ˢ frontier U
  have hs : s ⊆ tubeSet U r := prod_mono (Icc_subset_Icc (neg_nonpos.mpr q.pos.le) le_rfl)
    Subset.rfl
  have hm : MapsTo (normalRay U) s (collar U r ∩ closure U) := by
    intro z hz
    refine ⟨q.maps (hs hz),?_⟩
    rcases (show 0 ≤ z.1 from hz.1.1).eq_or_lt with h|h
    · rw [normalRay,← h,zero_smul,sub_zero]
      exact hz.2.1
    exact subset_closure ((q.mem_iff (hs hz)).mpr h)
  have hc := hg.comp (normalRay_cont q.opened q.regular (s := s) fun _ hz => hz.2) hm
  have hj : ContinuousOn (tubeJacobian U) s :=
    fun _ hz => (tubeJacobian_cont q.opened q.regular hz.2).continuousWithinAt
  have hi := (hj.mul hc).integrableOn_compact (μ := volume.prod (surfaceMeasure U))
    (isCompact_Icc.prod q.compact)
  rwa [IntegrableOn,← Measure.prod_restrict,
    Measure.restrict_eq_self_of_ae_mem (surface_ae U)] at hi

theorem inside_iterated (hb : Bornology.IsBounded U) {g : E → ℝ}
    (hg : ContinuousOn g (collar U r ∩ closure U)) :
    (∫ x in collar U r ∩ U, g x) = ∫ p, ∫ t in Icc 0 r,
      tubeJacobian U (t,p) * g (normalRay U (t,p)) ∂volume ∂surfaceMeasure U := by
  let := surface_finite q.opened hb q.regular
  rw [q.inside hb]
  exact integral_prod_symm _ (q.inside_integrable hb hg)

end Tube
end SinkhornBoundary
