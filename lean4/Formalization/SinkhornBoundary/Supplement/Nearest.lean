module
public import Formalization.SinkhornBoundary.Normal
public import Mathlib.Topology.MetricSpace.Thickening

/-! Signed distance and nearest points. At a regular boundary the segment
from any nearest point is normal, on either side of the domain. No
convexity or prior uniqueness of the projection is required. -/
@[expose] public noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E]
  {U : Set E} {x p n : E}

def depth (U : Set E) (x : E) := infDist x Uᶜ - infDist x U
def foot (U : Set E) (x : E) :=
  Classical.epsilon (fun p ↦ p ∈ frontier U ∧ dist x p = |depth U x|)

theorem depth_cont (U : Set E) : Continuous (depth U) :=
  (continuous_infDist_pt _).sub (continuous_infDist_pt _)

theorem depth_inside (hx : x ∈ U) : depth U x = infDist x Uᶜ := by
  rw [depth,infDist_zero_of_mem hx,sub_zero]

theorem depth_outside (hx : x ∉ U) : depth U x = -infDist x U := by
  rw [depth,infDist_zero_of_mem (show x ∈ Uᶜ from hx),zero_sub]

theorem depth_zero (hp : p ∈ frontier U) : depth U p = 0 := by
  rw [frontier_eq_closure_inter_closure] at hp
  rw [depth,infDist_zero_of_mem_closure hp.1,infDist_zero_of_mem_closure hp.2,sub_self]

theorem depth_pos (ho : IsOpen U) (h : (frontier U).Nonempty) : 0 < depth U x ↔ x ∈ U := by
  by_cases hx : x ∈ U
  · rw [depth_inside hx]
    obtain ⟨p,hp⟩ := h
    have hu : p ∉ U := by simpa only [ho.interior_eq] using hp.2
    exact iff_of_true ((ho.isClosed_compl.notMem_iff_infDist_pos ⟨p,hu⟩).mp
      (not_not.mpr hx)) hx
  rw [depth_outside hx]
  exact iff_of_false (not_lt.mpr (neg_nonpos.mpr infDist_nonneg)) hx

theorem dist_depth_le (hp : p ∈ frontier U) : |depth U x| ≤ dist x p := by
  rw [frontier_eq_closure_inter_closure] at hp
  by_cases hx : x ∈ U
  · rw [depth_inside hx,abs_of_nonneg infDist_nonneg,← infDist_closure]
    exact infDist_le_dist_of_mem hp.2
  rw [depth_outside hx,abs_neg,abs_of_nonneg infDist_nonneg,← infDist_closure]
  exact infDist_le_dist_of_mem hp.1

variable [InnerProductSpace ℝ E]

def direction (U : Set E) := outwardNormal U ∘ foot U
def along (U : Set E) (p : E) (t : ℝ) := p - t • outwardNormal U p

theorem nearest_dir (hn : ‖n‖ = 1)
    (h : ∀ v, ⟪n,v⟫ < 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, dist x p ≤ dist x (p + t • v)) :
    x-p = dist x p • n := by
  let a := x-p
  let v := a-‖a‖ • n
  rw [dist_eq_norm]
  by_contra he
  have hv : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  have hn' : ‖v‖^2 = 2*‖a‖*(‖a‖ - ⟪n,a⟫) := by
    rw [show v = a-‖a‖ • n from rfl,norm_sub_sq_real,real_inner_smul_right,
      real_inner_comm a n,norm_smul,hn,Real.norm_eq_abs,abs_norm]
    ring
  have hi : ⟪n,v⟫ < 0 := by
    rw [show v = a-‖a‖ • n from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
    exact sub_neg.mpr (sub_pos.mp (pos_of_mul_pos_right (hn' ▸ hv)
      (by positivity : 0 ≤ 2*‖a‖)))
  have hk : 2*⟪a,v⟫ = ‖v‖^2 := by
    rw [hn',show v = a-‖a‖ • n from rfl,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm a n]
    ring
  obtain ⟨t,ht,hl,hr⟩ := ((h v hi).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [dist_eq_norm,dist_eq_norm,← sub_sub] at ht
  have hu : ‖a‖^2 ≤ ‖a-t • v‖^2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [norm_sub_sq_real a (t • v),real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hl] at hu
  linarith only [hu,congrArg (t*·) hk,mul_pos (mul_pos hl (sub_pos.mpr hr)) hv]

variable [FiniteDimensional ℝ E]

theorem nearest (h : (frontier U).Nonempty) (x : E) :
    foot U x ∈ frontier U ∧ dist x (foot U x) = |depth U x| := by
  apply Classical.epsilon_spec (p := fun p ↦ p ∈ frontier U ∧ dist x p = |depth U x|)
  by_cases hx : x ∈ U
  · have hu : U ≠ univ := by rintro rfl; simp at h
    obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hu
    exact ⟨y,hy,by rw [depth_inside hx,abs_of_nonneg infDist_nonneg,he]⟩
  have hu : Uᶜ ≠ univ := by
    intro he
    have : U = ∅ := by rw [← compl_compl U,he,compl_univ]
    simp [this] at h
  obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist (show x ∈ Uᶜ from hx) hu
  rw [frontier_compl] at hy
  rw [compl_compl] at he
  exact ⟨y,hy,by rw [depth_outside hx,abs_neg,abs_of_nonneg infDist_nonneg,he]⟩

theorem foot_eq (hp : p ∈ frontier U) : foot U p = p := by
  have he := (nearest ⟨p,hp⟩ p).2
  rw [depth_zero hp,abs_zero] at he
  exact (dist_eq_zero.mp he).symm

theorem foot_cont (hp : p ∈ frontier U) : ContinuousAt (foot U) p := by
  rw [ContinuousAt,foot_eq hp,tendsto_iff_dist_tendsto_zero]
  have ht := ((depth_cont U).continuousAt (x := p)).abs.tendsto.add
    (tendsto_id.dist (tendsto_const_nhds (x := p)))
  simp only [depth_zero hp,abs_zero,id_eq,dist_self,add_zero] at ht
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ ht
  intro x
  rw [← (nearest ⟨p,hp⟩ x).2,dist_comm x (foot U x)]
  exact dist_triangle _ _ _

theorem normal_segment (ho : IsOpen U) (hd : RegularBoundary U) (hp : p ∈ frontier U)
    (he : dist x p = |depth U x|) : along U p (depth U x) = x := by
  have hn := regular_normal ho hd hp
  unfold along
  by_cases hx : x ∈ U
  · rw [depth_inside hx,abs_of_nonneg infDist_nonneg] at he
    have hk : x - p = dist x p • (-outwardNormal U p) := by
      refine nearest_dir ((norm_neg _).trans hn.unit) fun v hv ↦ ?_
      rw [inner_neg_left,neg_lt_zero] at hv
      filter_upwards [hn.outward _ hv] with t ht
      exact he.trans_le (infDist_le_dist_of_mem (show _ ∈ Uᶜ from ht))
    rw [he,smul_neg] at hk
    rw [depth_inside hx,sub_eq_add_neg,← hk]
    abel
  rw [depth_outside hx,abs_neg,abs_of_nonneg infDist_nonneg] at he
  have hk : x - p = dist x p • outwardNormal U p := by
    refine nearest_dir hn.unit fun v hv ↦ ?_
    filter_upwards [hn.inward _ hv] with t ht
    exact he.trans_le (infDist_le_dist_of_mem ht)
  rw [he] at hk
  rw [depth_outside hx,neg_smul,← hk]
  abel

theorem recover (ho : IsOpen U) (hd : RegularBoundary U) (h : (frontier U).Nonempty) (x : E) :
    along U (foot U x) (depth U x) = x :=
  normal_segment ho hd (nearest h x).1 (nearest h x).2

end SinkhornBoundary.Collar
