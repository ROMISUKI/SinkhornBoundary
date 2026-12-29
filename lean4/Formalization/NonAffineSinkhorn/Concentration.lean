module

public import Formalization.NonAffineSinkhorn.Closed
public import Formalization.SinkhornBoundary.Supplement.SurfaceChange

/-! The limit of a thin volume layer for a continuous test function and
an arbitrary transverse depth. Its first application compares the radial
measure with the Euclidean measure constructed from normal columns. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (X : Body E)

abbrev tip := X.identity.edgePt
abbrev rayPoint := X.identity.rayPt
def inward (x : E) := X.o-x
def levelRate (x : E) := fderiv ℝ X.F x (X.inward x)

theorem boundary_reg : RegularBoundary (interior X.U) := by
  intro x hx
  rw [X.frontier_int] at hx
  exact ⟨X.F,X.smooth.contDiffAt,X.regular x hx.1 hx.2,X.sign_near hx⟩

theorem tip_mem (u : Dir E) : X.tip u ∈ X.U \ interior X.U := X.identity.edge_memY u

theorem level_pos {x : E} (hx : x ∈ X.U \ interior X.U) : 0 < X.levelRate x :=
  X.identity.defining.transverse hx.1 hx.2 X.center

theorem level_lower : ∃ b > 0, ∀ u : Dir E, ∀ t ∈ Icc (0:ℝ) 1,
    b*t ≤ X.F (X.rayPoint u t) := by
  let H := X.identity.defining
  obtain ⟨a,ha,hl⟩ := H.speed_min
  obtain ⟨b,hb,hm⟩ := X.identity.normalized_def.depth_lower X.center H.normalized_eq
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro u t ht
  have hx : X.rayPoint u t ∈ X.U := line_mem (s := X.identity.model) X.center u ht
  have hw : b*t ≤ X.F (X.rayPoint u t) / X.identity.model.speed X.F (X.rayPoint u t) :=
    (hm u).2 t ht |>.trans_eq (H.normalized_eq _ hx)
  rw [mul_assoc,mul_comm a]
  exact (mul_le_mul_of_nonneg_left (hl _ hx) (mul_nonneg hb.le ht.1)).trans
    ((le_div_iff₀ (H.speed_pos hx)).mp hw)

theorem level_slope (u : Dir E) :
    Tendsto (fun t => X.F (X.rayPoint u t)/t) (𝓝[>] 0) (𝓝 (X.levelRate (X.tip u))) := by
  have hx := X.tip_mem u
  exact inward_quotient (U := interior X.U)
    (X.smooth.differentiable (by norm_num) _).hasFDerivAt.hasFDerivWithinAt
    (X.zero _ hx.1 hx.2) (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one)
      fun t ht => line_in (s := X.identity.model) X.center u ht)

theorem distance_lower : ∃ b > 0, ∀ u : Dir E, ∀ t ∈ Icc (0:ℝ) 1,
    b*t ≤ depth (interior X.U) (X.rayPoint u t) := by
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds X.center)
  refine ⟨b,hb,?_⟩
  intro u t ht
  have hz := X.tip_mem u
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    change 0 ≤ depth (interior X.U) (line X.identity.model X.o u 0)
    rw [line_zero]
    exact (depth_zero (X.frontier_int.symm ▸ hz : X.tip u ∈ frontier (interior X.U))).ge
  have hy : X.rayPoint u t ∈ interior X.U :=
    line_in (s := X.identity.model) X.center u (show t ∈ Ioc (0:ℝ) 1 from ⟨hp,ht.2⟩)
  let y := X.rayPoint u t
  rw [depth_inside hy,infDist_eq_iInf]
  have : Nonempty (↥((interior X.U)ᶜ : Set E)) := ⟨⟨_,hz.2⟩⟩
  apply le_ciInf
  intro z
  by_contra! h
  let w := X.o + t⁻¹ • (z.val-y)
  have hw : w ∈ interior X.U := by
    apply hs
    rw [mem_ball,dist_eq_norm,show w-X.o = _ from add_sub_cancel_left _ _,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp,← dist_eq_norm,dist_comm,
      mul_comm]
    exact h
  apply z.property
  have he : X.tip u + t • (w-X.tip u) = z.val := by
    rw [show w-X.tip u = (X.o-X.tip u) + t⁻¹ • (z.val-y) by unfold w; abel,
      smul_add,smul_inv_smul₀ hp.ne',← add_assoc]
    exact add_sub_cancel _ _
  exact he ▸ X.convex.add_smul_sub_mem_interior hz.1 hw ⟨hp,ht.2⟩

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

set_option maxHeartbeats 800000 in
theorem thin_limit {D g : E → ℝ} {φ : ℝ → ℝ} {A : Dir E → ℝ}
    (hd : Continuous D) (hg : ContinuousOn g X.U) (hc : Continuous φ)
    (hb : ∀ s, 0 ≤ s → ‖φ s‖ ≤ 1) (hz : ∀ s, 1 ≤ s → φ s = 0)
    (hl : ∃ b > 0, ∀ u : Dir E, ∀ t ∈ Icc (0:ℝ) 1, b*t ≤ D (X.rayPoint u t))
    (hp : ∀ u, 0 < A u)
    (ht : ∀ u, Tendsto (fun t => D (X.rayPoint u t)/t) (𝓝[>] 0) (𝓝 (A u))) :
    Tendsto (fun h => (∫ x in X.U, g x * φ (D x/h))/h) (𝓝[>] 0)
      (𝓝 ((∫ t, φ t ∂ν) * surface X.identity.model X.o (fun u => g (X.tip u)/A u))) := by
  obtain ⟨b,hb',hl⟩ := hl
  let s := X.identity.model
  let R := fun u => radius s X.o u ^ finrank ℝ E
  let σ := (volume : Measure E).toSphere
  let J := fun h x => g (X.r x) * φ (D x/h)
  let W := sample s X.o J
  have hR : Continuous R := (radius_cont X.center).pow _
  have hj (h : ℝ) : Continuous (J h) :=
    (hg.comp_continuous X.cr X.rm).mul (hc.comp (hd.div_const h))
  have hw (h : ℝ) : Measurable (uncurry (W h)) := by
    have hu := edge_cont (s := s) X.center
    have hv := hj h
    unfold W sample uncurry line
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  obtain ⟨K,hK⟩ := X.compact.exists_bound_of_continuousOn hg
  let M := (Icc (0:ℝ) b⁻¹).indicator (fun _ => |K|)
  have hm : Integrable M ν :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hdom {h : ℝ} (hh : 0 < h) (u : Dir E) :
      ∀ᵐ t ∂ν, ‖W h u t‖ ≤ M t := by
    filter_upwards [ray_pos] with t htp
    have hn : 0 ≤ M t := indicator_nonneg (fun _ _ => abs_nonneg _) _
    unfold W sample
    split
    next hlt =>
      have hm' : h*t ∈ Icc (0:ℝ) 1 := ⟨(mul_pos hh htp).le,hlt.le⟩
      let x := X.rayPoint u (h*t)
      have he : b*t ≤ D x / h := (le_div_iff₀ hh).mpr (by
        rw [mul_assoc,mul_comm t]; exact hl _ _ hm')
      change ‖_ * J h x‖ ≤ _
      by_cases hi : t ≤ b⁻¹
      · rw [show M t = |K| from indicator_of_mem (mem_Icc.mpr ⟨htp.le,hi⟩) _,norm_mul,
          Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hlt.le) _)]
        apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
          (sub_nonneg.mpr hlt.le) (sub_le_self _ hm'.1) : (1-h*t)^(finrank ℝ E-1) ≤ 1))
        exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (hb _ ((mul_pos hb' htp).le.trans he))).trans ((hK _ (X.rm x)).trans (le_abs_self _)))
      have hk : 1 ≤ b*t := by
        rw [mul_comm,← div_le_iff₀ hb',one_div]
        exact (lt_of_not_ge hi).le
      rw [show J h x = 0 by simp [J,hz _ (hk.trans he)],mul_zero,norm_zero]
      exact hn
    rwa [norm_zero]
  have hlim (u : Dir E) :
      Tendsto (fun h => ∫ t, W h u t ∂ν) (𝓝[>] 0) (𝓝 ((∫ t, φ t ∂ν)*(g (X.tip u)/A u))) := by
    rw [show (∫ t, φ t ∂ν)*(g (X.tip u)/A u) = g (X.tip u)*((∫ t, φ t ∂ν)/A u) by ring,
      ray_scale φ (hp u),← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hm ?_
    · exact .of_forall fun h => ((hw h).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.mono self_mem_nhdsWithin fun _ hh => hdom hh u
    filter_upwards [ray_pos] with t ht'
    have h₁ := X.identity.ray_tendsto u t
    have h₂ := (hg.comp_continuous X.cr X.rm).continuousAt.tendsto.comp h₁
    simp only [comp_apply,X.re _ (X.tip_mem u).1] at h₂
    have h₃ : Tendsto (fun h => D (X.rayPoint u (h*t))/h) (𝓝[>] 0) (𝓝 (A u*t)) := by
      apply (((ht u).comp (small_mul ht')).mul_const t).congr'
      filter_upwards with h
      rw [comp_apply,div_mul_eq_div_div,div_mul_cancel₀ _ ht'.ne']
    have h₄ := ((Slice.small.mul_const t).const_sub 1).pow (finrank ℝ E-1)
    simp only [zero_mul,sub_zero,one_pow] at h₄
    have h₅ := h₄.mul (h₂.mul (hc.continuousAt.tendsto.comp h₃))
    rw [one_mul] at h₅
    apply h₅.congr'
    filter_upwards [(small_mul ht').eventually (Ioo_mem_nhdsGT zero_lt_one)] with h hh
    unfold W
    rw [sample,ite_eq_left hh.2]
    rfl
  have hmain : Tendsto (fun h => ∫ u, R u * (∫ t, W h u t ∂ν) ∂σ)
      (𝓝[>] 0) (𝓝 ((∫ t, φ t ∂ν)*surface s X.o (fun u => g (X.tip u)/A u))) := by
    rw [surface,← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖R u‖ * (∫ t, M t ∂ν)) ?_ ?_ ((compact_int hR.norm).mul_const _) ?_
    · exact .of_forall fun h => hR.aestronglyMeasurable.mul
        (hw h).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards with u
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hm (hdom hh u)) (norm_nonneg _)
    filter_upwards with u
    rw [mul_left_comm]
    exact (hlim u).const_mul _
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have he : (∫ x in X.U, g x * φ (D x/h)) = ∫ x in s.U, J h x := by
    apply setIntegral_congr_fun X.compact.measurableSet
    intro x hx
    simp [J,X.re _ hx]
  rw [he,integrate X.center _ (hj h),← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_div_assoc,ray_scale _ hh]
  rfl

end NonAffineSinkhorn.Body
