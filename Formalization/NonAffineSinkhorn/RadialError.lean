module

public import Formalization.NonAffineSinkhorn.Radial
public import Mathlib.Analysis.Normed.Module.Normalize

/-! Cancellation of the raw boundary mass between two probability laws
after multiplication by their normalizing constants. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter
open NormedSpace (normalize norm_normalize norm_smul_normalize)
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
open Trace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

theorem radial_normal (x : E) (hx : x ∈ body E) :
    ∃ n : E, ‖n‖ = 1 ∧ ‖x‖ • n = x ∧ ∀ y ∈ body E,
      |depth x - ⟪n,y-x⟫ - depth y| ≤ 2 * ‖y-x‖ * (depth x+‖y-x‖) := by
  have hn : ∃ n : E, ‖n‖ = 1 ∧ ‖x‖ • n = x := by
    by_cases h : x = 0
    · obtain ⟨n,hn⟩ := exists_norm_eq E zero_le_one
      exact ⟨n,hn,by simp [h]⟩
    exact ⟨normalize x,norm_normalize h,norm_smul_normalize _⟩
  obtain ⟨n,hn,he⟩ := hn
  refine ⟨n,hn,he,?_⟩
  intro y hy
  have ha : ⟪n,x⟫ = ‖x‖ := by
    calc
      _ = ⟪n,‖x‖ • n⟫ := congrArg _ he.symm
      _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn]; ring
  have hb : ⟪n,y⟫ ≤ ‖y‖ := by simpa [hn] using real_inner_le_norm n y
  have hc : ‖y‖-⟪n,y⟫ ≤ 2*‖y-x‖ := by
    have h := abs_real_inner_le_norm n (y-x)
    rw [inner_sub_right,ha,hn,one_mul] at h
    linarith only [norm_sub_norm_le y x, (abs_le.mp h).1]
  have hd : 2*‖x‖*(‖y‖-⟪n,y⟫) ≤ ‖y-x‖^2 := by
    have hi : ⟪y,x⟫ = ‖x‖*⟪n,y⟫ := by rw [← real_inner_smul_left,he, real_inner_comm]
    rw [norm_sub_sq_real,hi]
    linarith only [sq_nonneg (‖x‖-‖y‖)]
  have h := mul_le_mul_of_nonneg_left hc (depth_nonneg x)
  rw [depth_eq hx] at h
  rw [depth_eq hx,depth_eq hy,inner_sub_right,ha,
    show 1-‖x‖-(⟪n,y⟫-‖x‖)-(1-‖y‖) = ‖y‖-⟪n,y⟫ by ring,abs_of_nonneg (sub_nonneg.mpr hb)]
  linarith only [hd,h,sq_nonneg ‖y-x‖]

theorem radial_plane (x : E) (hx : x ∈ body E) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ y ∈ body E,
      |depth x - ⟪n,y-x⟫ - depth y| ≤ 2 * ‖y-x‖ * (depth x+‖y-x‖) := by
  obtain ⟨n,hn,_,he⟩ := radial_normal x hx
  exact ⟨n,hn,he⟩

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
attribute [local instance] Measure.Subtype.measureSpace

theorem depth_ok (a : Param) : (euclidean E a).Depth := by
  constructor
  · intro y hy hi
    change depth y = 0
    rw [depth_eq hy]
    change y ∉ interior (body E) at hi
    change y ∈ body E at hy
    simp [body,interior_closedBall _ one_ne_zero] at hi hy
    linarith
  · refine ⟨1,zero_le_one,?_⟩
    intro x hx y hy
    change depth x - depth y ≤ _
    have hd := depth_lip.dist_le_mul x y
    rw [Real.dist_eq,dist_comm,dist_eq_norm] at hd
    exact (le_abs_self _).trans hd
  · exact ⟨2,by norm_num,fun x hx => radial_plane x (interior_subset hx)⟩

def err (h : ℝ) (x : body E) :=
  residual (data E flat).μ ((euclidean E flat).chartP h) x

omit [Nontrivial E] in
/-- The boundary deficit uses only the common chart, depth and profile.
Compare these data before expanding any model-specific definitions. -/
theorem shared_deficit {s d : Model E} (p : Frame s) (q : Frame d)
    {h : ℝ} (hh : 0 < h) (x : s.U) (y : d.U) (hx : (x:E) = y)
    (hu : s.U = d.U) (hm : s.m = d.m) (hr : s.R = d.R) (ht : s.T = d.T)
    (ha : p.A = q.A) (hb : p.B = q.B) :
    residual s.μ (p.chartP h) x = residual d.μ (q.chartP h) y := by
  have he : p.mid x = q.mid y := by rw [Frame.mid,Frame.mid,ha,hb,ht,hx]
  have hs : p.region x h = q.region y h := by rw [Frame.region,Frame.region,he,hu]
  have hg : p.height x h = q.height y h := by rw [Frame.height,Frame.height,hs,hr,he,hu]
  rw [p.deficit_eq x hh,q.deficit_eq y hh,hm,hs,hg,hr,hx]

omit [Nontrivial E] in
theorem err_same (a : Param) {h : ℝ} (hh : 0 < h) (x : body E) :
    residual (data E a).μ ((euclidean E a).chartP h) x = err E h x :=
  shared_deficit E (euclidean E a) (euclidean E flat) hh x x rfl
    (Eq.refl (body E)) (Eq.refl SinkhornBoundary.profile) (Eq.refl depth) (Eq.refl id)
    (Eq.refl (fun _ : E => ContinuousLinearEquiv.refl ℝ E))
    (Eq.refl (fun _ : E => ContinuousLinearEquiv.refl ℝ E))

omit [Nontrivial E] in
theorem err_cont {h : ℝ} (hh : 0 < h) : Continuous (err E h) := by
  have := probability E flat
  let _ : CompactSpace (data E flat).U := isCompact_iff_compactSpace.mp (data E flat).compact
  exact residual_cont (data E flat).μ ((euclidean E flat).chartP_cont hh)

omit [Nontrivial E] in
theorem boundary_eq (a : Param) {h : ℝ} (hh : 0 < h) :
    Z E a * (euclidean E a).boundary h = ∫ x : body E, raw a x.val * err E h x := by
  let s := data E a
  let p := euclidean E a
  have : IsProbabilityMeasure s.μ := probability E a
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have hi := compact_int (μ := s.μ.prod s.μ) (p.chartP_cont hh)
  have he : p.boundary h = ∫ x, residual s.μ (p.chartP h) x ∂s.μ := by
    rw [Frame.boundary, integral_prod _ hi]
    simp only [residual]
    rw [integral_sub (integrable_const _) hi.integral_prod_left, integral_const, probReal_univ,
      one_smul]
  rw [he, Model.μ, weighted_integral s.cf.measurable (fun x => (s.fp x).le), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change Z E a * ((data E a).f x * residual (data E a).μ ((euclidean E a).chartP h) x) = _
  erw [err_same E a hh x, f_eq E a x, ← mul_assoc, mul_div_cancel₀ _ (Z_pos E a).ne']

def boundaryDiff (h : ℝ) :=
  Z E wave * (euclidean E wave).boundary h - Z E flat * (euclidean E flat).boundary h

def average (a : Param) (u : ℝ → body E → ℝ) (h : ℝ) :=
  ∫ x : body E, raw a x.val * u h x

omit [Nontrivial E] in
theorem compare_limit (u : ℝ → body E → ℝ)
    (hu : ∀ h : ℝ, 0 < h → Continuous (u h))
    (hd : ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x : body E,
      |u h x / h| ≤ B * exp (-c*(depth x.val/h))) :
    Tendsto (fun h : ℝ => (average E wave u h-average E flat u h)/h^2) (𝓝[>] 0) (𝓝 0) := by
  let _ : CompactSpace (body E) := isCompact_iff_compactSpace.mp
    (show IsCompact (body E) from isCompact_closedBall _ _)
  let _ : IsFiniteMeasure (volume : Measure (body E)) :=
    ⟨by rw [Measure.Subtype.volume_univ (show MeasurableSet (body E) from
          measurableSet_closedBall).nullMeasurableSet]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  obtain ⟨c,hc,B,hB,hb⟩ := hd
  let F (h : ℝ) (x : body E) := (raw wave x.val - raw flat x.val)/h * (u h x/h)
  have he (h : ℝ) (hh : 0 < h) (x : body E) :
      ‖F h x‖ ≤ B * ((depth x.val/h) * exp (-c*(depth x.val/h))) := by
    have hr : |raw wave x.val - raw flat x.val| ≤ depth x.val := by
      simp only [raw,wave,flat,zero_mul,add_zero,add_sub_cancel_left,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/2| ≤ 1)).trans
        (osc_bound (depth_nonneg _))
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hh]
    apply (mul_le_mul (div_le_div_of_nonneg_right hr hh.le) (hb h hh x)
      (abs_nonneg _) (div_nonneg (depth_nonneg _) hh.le)).trans_eq
    exact mul_left_comm _ B _
  have ht : Tendsto (fun h : ℝ => ∫ x, F h x) (𝓝[>] 0) (𝓝 (∫ _ : body E, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B * c⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (((((raw_lip wave).continuous.comp continuous_subtype_val).sub
        ((raw_lip flat).continuous.comp continuous_subtype_val)).div_const h).mul
          ((hu h hh).div_const h)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards with x
      apply (he h hh x).trans
      apply mul_le_mul_of_nonneg_left _ hB
      rw [neg_mul,exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), le_inv_mul_iff₀ hc]
      linarith [add_one_le_exp (c*(depth x.val/h))]
    · exact integrable_const _
    · filter_upwards with x
      by_cases hx : depth x.val = 0
      · simp only [F, raw, hx, osc, zero_mul, mul_zero, add_zero, sub_self, zero_div]
        exact tendsto_const_nhds
      have hd := (depth_nonneg _).lt_of_ne (Ne.symm hx)
      have hu : Tendsto (fun h : ℝ => depth x.val/h) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop hd tendsto_inv_nhdsGT_zero
      have hv := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hu).const_mul B
      simp only [comp_apply,Real.rpow_one,mul_zero] at hv
      apply squeeze_zero_norm' _ hv
      exact Eventually.mono self_mem_nhdsWithin fun _ hh => he _ hh x
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hi (a : Param) : Integrable (fun x : body E => raw a x.val * u h x) :=
    compact_int (((raw_lip a).continuous.comp continuous_subtype_val).mul (hu h hh))
  rw [average, average, ← integral_sub (hi _) (hi _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  unfold F
  ring

theorem boundary_diff_limit :
    Tendsto (fun h : ℝ => boundaryDiff E h/h^2) (𝓝[>] 0) (𝓝 0) := by
  have := probability E flat
  apply (compare_limit E (err E) (fun _ => err_cont E)
    ((euclidean E flat).chart_decay (depth_ok E flat))).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [boundaryDiff, boundary_eq E wave hh, boundary_eq E flat hh]
  rfl

end NonAffineSinkhorn.Radial
