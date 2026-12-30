module

public import Formalization.SinkhornBoundary.DepthGradient

/-! ## Uniform tubular neighborhood of a compact smooth boundary -/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped Topology NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {p x : E} {k : ℕ} {r t : ℝ}

def tubeMatrix (U : Set E) (z : ℝ × E) :=
  ContinuousLinearMap.id ℝ E - z.1 • shape U z.2

def tubeJacobian (U : Set E) (z : ℝ × E) := (tubeMatrix U z).det

def tubeSet (U : Set E) (r : ℝ) := Icc (-r) r ×ˢ frontier U

def collar (U : Set E) (r : ℝ) := {x | depth U x ≤ r}

omit [FiniteDimensional ℝ E] in
theorem tubeJacobian_zero (U : Set E) (x : E) : tubeJacobian U (0,x) = 1 := by
  simp only [tubeJacobian,tubeMatrix,zero_smul,sub_zero]
  exact LinearMap.det_id

theorem shape_cont (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U) :
    ContinuousAt (shape U) p :=
  (hd.smooth.local_coords le_rfl ho hp).2.1.continuousAt_fderiv (by norm_num)

theorem tubeJacobian_cont (ho : IsOpen U) (hd : RegularBoundary U) {z : ℝ × E}
    (hp : z.2 ∈ frontier U) : ContinuousAt (tubeJacobian U) z := by
  have hm : ContinuousAt (tubeMatrix U) z := continuousAt_const.sub
    (continuousAt_fst.smul ((shape_cont ho hd hp).comp continuousAt_snd))
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hm

theorem normalRay_cont (ho : IsOpen U) (hd : RegularBoundary U) {s : Set (ℝ × E)}
    (hs : ∀ z ∈ s, z.2 ∈ frontier U) : ContinuousOn (normalRay U) s :=
  continuous_snd.continuousOn.sub (continuous_fst.continuousOn.smul
    ((normal_smooth ho hd).continuousOn.comp continuous_snd.continuousOn hs))

structure Tube (U : Set E) (k : ℕ) (r : ℝ) : Prop where
  opened : IsOpen U
  order : 1 ≤ k
  regular : RegularBoundary U
  compact : IsCompact (frontier U)
  ne : (frontier U).Nonempty
  pos : 0 < r
  coords : ∀ z ∈ tubeSet U r, wallCoords U (normalRay U z) = z
  jac : ∀ z ∈ tubeSet U r, 0 < tubeJacobian U z
  chart : ∀ x ∈ collar U r, ContDiffAt ℝ k (wallCoords U) x
  normal : ∀ x ∈ collar U r, ContDiffAt ℝ k (extendedNormal U) x
  smooth : ∀ x ∈ collar U r, ContDiffAt ℝ (k+1) (signedDepth U) x
  deriv : ∀ x ∈ collar U r, HasFDerivAt (signedDepth U) (depthDifferential U x) x

theorem SmoothWall.tube (h : SmoothWall U k) (hk : 1 ≤ k) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hn : (frontier U).Nonempty) : ∃ r, Tube U k r := by
  have hd := h.regular hk
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let W := {z : ℝ × E | z.2 ∈ frontier U →
    wallCoords U (normalRay U z) = z ∧ 0 < tubeJacobian U z}
  have hw : W ∈ 𝓝ˢ (({0} : Set ℝ) ×ˢ frontier U) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    change t = 0 at ht
    subst t
    have hj := (tubeJacobian_cont ho hd (z := (0,p)) hp).eventually
      (lt_mem_nhds (show 0 < tubeJacobian U (0,p) by rw [tubeJacobian_zero]; norm_num))
    filter_upwards [(h.local_coords hk ho hp).2.2,hj] with z hz hz'
    exact fun hq => ⟨hz hq,hz'⟩
  let D := {x | ContDiffAt ℝ k (wallCoords U) x ∧ ContDiffAt ℝ k (extendedNormal U) x ∧
    ContDiffAt ℝ (k+1) (signedDepth U) x ∧ HasFDerivAt (signedDepth U) (depthDifferential U x) x}
  have hd' : D ∈ 𝓝ˢ (frontier U) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p hp
    obtain ⟨h₁,h₂,-⟩ := h.local_coords hk ho hp
    obtain ⟨h₃,h₄⟩ := h.distance_smooth hk ho hp
    exact (h₁.eventually (by simp)).and ((h₂.eventually (by simp)).and
      ((h₃.eventually (by simp)).and h₄))
  obtain ⟨a,ha,haw⟩ := (hasBasis_nhdsSet_cthickening (isCompact_singleton.prod hc)).mem_iff.mp hw
  obtain ⟨b,hb',hbd⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp hd'
  have h₁ (z) (hz : z ∈ tubeSet U (min a b)) :
      wallCoords U (normalRay U z) = z ∧ 0 < tubeJacobian U z := by
    have hdist : dist z (0,z.2) ≤ a := by
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,dist_self]
      exact max_le ((abs_le.mpr hz.1).trans (min_le_left _ _)) ha.le
    exact (haw (mem_cthickening_of_dist_le z (0,z.2) a _ ⟨rfl,hz.2⟩ hdist)) hz.2
  have h₂ (x) (hx : x ∈ collar U (min a b)) : x ∈ D := by
    obtain ⟨hp,he⟩ := foot_spec hn x
    have hr : depth U x ≤ b := (show depth U x ≤ min a b from hx).trans (min_le_right _ _)
    exact hbd (mem_cthickening_of_dist_le _ _ _ _ hp (he ▸ hr))
  exact ⟨min a b,ho,hk,hd,hc,hn,lt_min ha hb',fun z hz => (h₁ z hz).1,fun z hz => (h₁ z hz).2,
    fun x hx => (h₂ x hx).1,fun x hx => (h₂ x hx).2.1,fun x hx => (h₂ x hx).2.2.1,
    fun x hx => (h₂ x hx).2.2.2⟩

theorem RegularBoundary.tube [Nontrivial E] (hd : RegularBoundary U) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hne : U.Nonempty) : ∃ r, Tube U 1 r :=
  hd.smooth.tube le_rfl ho hb (nonempty_frontier_iff.mpr
    ⟨hne,fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩)

namespace Tube

variable (q : Tube U k r) {z : ℝ × E}
include q

section
omit [FiniteDimensional ℝ E]

theorem strip_compact : IsCompact (tubeSet U r) := isCompact_Icc.prod q.compact

theorem signed (hz : z ∈ tubeSet U r) : signedDepth U (normalRay U z) = z.1 :=
  congrArg Prod.fst (q.coords z hz)

theorem nearest (hz : z ∈ tubeSet U r) : foot U (normalRay U z) = z.2 :=
  congrArg Prod.snd (q.coords z hz)

theorem depth_eq (hz : z ∈ tubeSet U r) : depth U (normalRay U z) = |z.1| := by
  rw [← abs_signedDepth,q.signed hz]

theorem mem_iff (hz : z ∈ tubeSet U r) : normalRay U z ∈ U ↔ 0 < z.1 := by
  rw [← signedDepth_pos q.opened q.ne,q.signed hz]

theorem maps : MapsTo (normalRay U) (tubeSet U r) (collar U r) := by
  intro z hz
  change depth U _ ≤ _
  rw [q.depth_eq hz]
  exact abs_le.mpr hz.1

theorem ray_inj : InjOn (normalRay U) (tubeSet U r) :=
  LeftInvOn.injOn q.coords

end

theorem inv_maps : MapsTo (wallCoords U) (collar U r) (tubeSet U r) := by
  intro x hx
  refine ⟨abs_le.mp ?_,(foot_spec q.ne x).1⟩
  rw [show (wallCoords U x).1 = signedDepth U x from rfl,abs_signedDepth]
  exact hx

theorem image : normalRay U '' tubeSet U r = collar U r :=
  q.maps.image_subset.antisymm (fun x hx => ⟨_,q.inv_maps hx,
    normalRay_coords q.opened q.regular q.ne x⟩)

theorem collar_compact : IsCompact (collar U r) := by
  rw [← q.image]
  exact q.strip_compact.image_of_continuousOn (normalRay_cont q.opened q.regular fun _ hz => hz.2)

theorem chart_lip : ∃ A : ℝ≥0, LipschitzOnWith A (wallCoords U) (collar U r) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact q.collar_compact
  intro x hx
  have hk : 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast q.order
  obtain ⟨A,u,hu,h⟩ := ((q.chart _ hx).of_le hk).exists_lipschitzOnWith
  exact ⟨A,u,mem_nhdsWithin_of_mem_nhds hu,h⟩

theorem ray_lower : ∃ c > 0, ∀ x ∈ tubeSet U r, ∀ y ∈ tubeSet U r,
    c*dist x y ≤ dist (normalRay U x) (normalRay U y) := by
  obtain ⟨A,hA⟩ := q.chart_lip
  refine ⟨((A:ℝ)+1)⁻¹,by positivity,fun x hx y hy => ?_⟩
  have h := hA.dist_le_mul _ (q.maps hx) _ (q.maps hy)
  rw [q.coords _ hx,q.coords _ hy] at h
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

end Tube
end SinkhornBoundary
