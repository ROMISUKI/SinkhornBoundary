module

public import Formalization.SinkhornBoundary.Normal
public import Mathlib.Topology.MetricSpace.Thickening

/-! ## Nearest boundary points and inward signed distance -/

@[expose] public section
noncomputable section

open Metric Set Filter
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {p x y n : E} {t : ℝ}

def depth (U : Set E) (x : E) := infDist x (frontier U)

open scoped Classical in
def signedDepth (U : Set E) (x : E) := if x ∈ U then depth U x else -depth U x

def foot (U : Set E) (x : E) :=
  Classical.epsilon (fun p => p ∈ frontier U ∧ depth U x = dist x p)

def normalRay (U : Set E) (z : ℝ × E) := z.2 - z.1 • outwardNormal U z.2

def wallCoords (U : Set E) (x : E) := (signedDepth U x, foot U x)

def extendedNormal (U : Set E) (x : E) := outwardNormal U (foot U x)

omit [InnerProductSpace ℝ E] in
theorem depth_nonneg (U : Set E) (x : E) : 0 ≤ depth U x := infDist_nonneg

omit [InnerProductSpace ℝ E] in
theorem depth_wall (hp : p ∈ frontier U) : depth U p = 0 := infDist_zero_of_mem hp

omit [InnerProductSpace ℝ E] in
theorem depth_cont (U : Set E) : Continuous (depth U) := continuous_infDist_pt _

omit [InnerProductSpace ℝ E] in
theorem abs_signedDepth (U : Set E) (x : E) : |signedDepth U x| = depth U x := by
  unfold signedDepth
  split <;> simp [abs_of_nonneg (depth_nonneg U x)]

omit [InnerProductSpace ℝ E] in
theorem signedDepth_wall (hp : p ∈ frontier U) : signedDepth U p = 0 := by
  rw [← abs_eq_zero,abs_signedDepth,depth_wall hp]

omit [InnerProductSpace ℝ E] in
theorem signedDepth_pos (ho : IsOpen U) (hne : (frontier U).Nonempty) :
    0 < signedDepth U x ↔ x ∈ U := by
  by_cases h : x ∈ U
  · rw [signedDepth,ite_eq_left h]
    exact iff_of_true ((isClosed_frontier.notMem_iff_infDist_pos hne).mp
      (fun he => he.2 (ho.interior_eq.symm ▸ h))) h
  rw [signedDepth,ite_eq_right h]
  exact iff_of_false (not_lt.mpr (neg_nonpos.mpr (depth_nonneg U x))) h

omit [InnerProductSpace ℝ E] in
theorem depth_on_closure (ho : IsOpen U) (hx : x ∈ closure U) : signedDepth U x = depth U x := by
  by_cases h : x ∈ U
  · rw [signedDepth,ite_eq_left h]
  have hw : x ∈ frontier U := ⟨hx,by rwa [ho.interior_eq]⟩
  rw [signedDepth_wall hw,depth_wall hw]

theorem depth_ball (ho : IsOpen U) (h : dist x y < depth U x) : x ∈ U ↔ y ∈ U := by
  let S := ball x (depth U x)
  have hx : x ∈ S := mem_ball_self (dist_nonneg.trans_lt h)
  have hy : y ∈ S := mem_ball'.mpr h
  have hs : S ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hzu : z ∈ U
    · exact Or.inl hzu
    exact Or.inr fun hzc => (notMem_of_dist_lt_infDist (s := frontier U) (mem_ball'.mp hz))
      ⟨hzc,by rwa [ho.interior_eq]⟩
  have h₁ (a b : E) (ha : a ∈ S) (hb : b ∈ S) (hu : a ∈ U) : b ∈ U := by
    by_contra hbu
    obtain ⟨z,_,hz,hz'⟩ := (convex_ball x (depth U x)).isPreconnected U (closure U)ᶜ ho
      isClosed_closure.isOpen_compl hs ⟨a,ha,hu⟩ ⟨b,hb,(hs hb).resolve_left hbu⟩
    exact hz' (subset_closure hz)
  exact ⟨h₁ x y hx hy,h₁ y x hy hx⟩

theorem closer_ray {v : E} (hv : 0 < ⟪x-p,v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist x (p+t • v) < dist x p := by
  have ht : Tendsto (fun t : ℝ => t*‖v‖^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const (‖v‖^2)
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < 2*⟪x-p,v⟫ by positivity)),
    self_mem_nhdsWithin] with t h ht'
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t from ht')]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < t from ht')]

theorem Outward.nearest (hn : Outward U p n) (ho : IsOpen U)
    (he : depth U x = dist x p) : x = p - signedDepth U x • n := by
  by_cases hx : x = p
  · have h₀ : signedDepth U x = 0 := by rw [← abs_eq_zero,abs_signedDepth,he,hx,dist_self]
    rw [h₀,zero_smul,sub_zero,hx]
  let d := dist x p
  let e := d⁻¹ • (x-p)
  have hd : 0 < d := dist_pos.mpr hx
  have hu : ‖e‖ = 1 := by
    rw [show e = d⁻¹ • (x-p) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      ← dist_eq_norm,inv_mul_cancel₀ hd.ne']
  have hw : x-p = d • e := (smul_inv_smul₀ hd.ne' _).symm
  have hdir (v : E) (hv : 0 < ⟪e,v⟫) : ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ U ↔ p+t • v ∈ U := by
    have hp : 0 < ⟪x-p,v⟫ := by rw [hw,real_inner_smul_left]; exact mul_pos hd hv
    exact (closer_ray hp).mono fun _ h => depth_ball ho (h.trans_eq he.symm)
  by_cases h : x ∈ U
  · have hne : e = -n := by
      by_contra hne
      have hl := (inner_lt_one_iff_real_of_norm_eq_one hu
        (show ‖-n‖ = 1 by rw [norm_neg,hn.unit])).mpr hne
      rw [inner_neg_right] at hl
      have ha : 0 < ⟪e,e+n⟫ := by
        rw [inner_add_right,real_inner_self_eq_norm_sq,hu,one_pow]; linarith
      have hb : 0 < ⟪n,e+n⟫ := by
        rw [inner_add_right,real_inner_self_eq_norm_sq,hn.unit,one_pow,real_inner_comm]; linarith
      obtain ⟨_,h₁,h₂⟩ := ((hdir _ ha).and (hn.outward _ hb)).exists
      exact h₂ (h₁.mp h)
    rw [hne,smul_neg] at hw
    rw [signedDepth,ite_eq_left h,he]
    change x = p-d • n
    linear_combination (norm := abel) hw
  have hne : e = n := by
    by_contra hne
    have hl := (inner_lt_one_iff_real_of_norm_eq_one hu hn.unit).mpr hne
    have ha : 0 < ⟪e,e-n⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hu,one_pow]; linarith
    have hb : ⟪n,e-n⟫ < 0 := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hn.unit,one_pow,real_inner_comm]; linarith
    obtain ⟨_,h₁,h₂⟩ := ((hdir _ ha).and (hn.inward _ hb)).exists
    exact h (h₁.mpr h₂)
  rw [hne] at hw
  rw [signedDepth,ite_eq_right h,he,neg_smul,sub_neg_eq_add,add_comm]
  exact sub_eq_iff_eq_add.mp hw

variable [FiniteDimensional ℝ E]

theorem foot_spec (hn : (frontier U).Nonempty) (x : E) :
    foot U x ∈ frontier U ∧ depth U x = dist x (foot U x) :=
  Classical.epsilon_spec (isClosed_frontier.exists_infDist_eq_dist hn x)

theorem foot_wall (hp : p ∈ frontier U) : foot U p = p :=
  (dist_eq_zero.mp ((foot_spec ⟨p,hp⟩ p).2.symm.trans (depth_wall hp))).symm

theorem coords_wall (hp : p ∈ frontier U) : wallCoords U p = (0,p) := by
  rw [wallCoords,foot_wall hp,signedDepth_wall hp]

theorem normalRay_coords (ho : IsOpen U) (hd : RegularBoundary U)
    (hn : (frontier U).Nonempty) (x : E) : normalRay U (wallCoords U x) = x :=
  ((regular_normal ho hd (foot_spec hn x).1).nearest ho (foot_spec hn x).2).symm

theorem coords_tendsto (hp : p ∈ frontier U) :
    Tendsto (wallCoords U) (𝓝 p) (𝓝 (0,p)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun x : E => dist x p+dist x p) (𝓝 p) (𝓝 0) := by
    have h := (continuous_id.dist (continuous_const (y := p))).continuousAt (x := p)
    simpa using h.tendsto.add h.tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) ht
  have hd : depth U x ≤ dist x p := infDist_le_dist_of_mem hp
  rw [Prod.dist_eq,wallCoords,Real.dist_eq,sub_zero,abs_signedDepth]
  refine max_le (hd.trans (le_add_of_nonneg_right dist_nonneg)) ?_
  apply (dist_triangle (foot U x) x p).trans
  rw [dist_comm (foot U x),← (foot_spec ⟨p,hp⟩ x).2]
  exact add_le_add_left hd _

end SinkhornBoundary
