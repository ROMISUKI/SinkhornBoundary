module

public import Formalization.NonAffineSinkhorn.Normalize
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Convex.Gauge

/-! A global change of variables for a compact convex body, based at an
arbitrary interior point. `R(θ)^d dθ` is the cone measure (with factor d).
The remaining coordinate is the inward fraction of the radius. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
abbrev Dir (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

section
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
theorem polar {f : E → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ u : Dir E, ∫ r in Ioi (0:ℝ),
      r^(finrank ℝ E-1)*f (r • u.val) ∂volume ∂(volume : Measure E).toSphere := by
  let e := homeomorphUnitSphereProd E
  let g := fun q : Dir E × Ioi (0:ℝ) => f (q.2.val • q.1.val)
  have he : g ∘ e = f ∘ Subtype.val := by
    funext x
    change f ((e x).2.val • (e x).1.val) = _
    rw [← homeomorphUnitSphereProd_symm_apply_coe]
    exact congrArg (fun y => f y.val) (e.symm_apply_apply x)
  have hp := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hi : Integrable g ((volume : Measure E).toSphere.prod (.volumeIoiPow (finrank ℝ E-1))) := by
    rw [← hp.integrable_comp_emb e.measurableEmbedding,he,← integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton _).compl]
    exact hf.integrableOn
  have hm := hp.integral_comp e.measurableEmbedding g
  have he' : (fun x => g (homeomorphUnitSphereProd E x)) = fun x => f x.val := he
  rw [he',integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton,
    integral_prod _ hi] at hm
  refine hm.trans (integral_congr_ae ?_)
  filter_upwards with u
  simp only [g,Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^(finrank ℝ E-1)) •
      f (r • u.val))]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _),smul_eq_mul]
  exact (measurable_subtype_coe.pow_const _).real_toNNReal
end

variable {s : Model E}

def shifted (s : Model E) (c : E) := (fun y => c+y) ⁻¹' s.U
def radius (s : Model E) (c : E) (u : Dir E) := (gauge (shifted s c) u.val)⁻¹
def edge (s : Model E) (c : E) (u : Dir E) := c + radius s c u • u.val
def line (s : Model E) (c : E) (u : Dir E) (t : ℝ) :=
  edge s c u + t • (c-edge s c u)

variable {c : E} (hc : c ∈ interior s.U)
include hc

theorem shifted_nhds : shifted s c ∈ 𝓝 (0:E) :=
  (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (by simpa using hc))

theorem gauge_pos_dir (u : Dir E) : 0 < gauge (shifted s c) u.val := by
  have h : IsCompact (shifted s c) := (Homeomorph.addLeft c).isCompact_preimage.mpr s.compact
  apply (gauge_pos (absorbent_nhds_zero (shifted_nhds hc))
    (NormedSpace.isVonNBounded_of_isBounded _ h.isBounded)).mpr
  exact ne_zero_of_mem_sphere one_ne_zero u

theorem radius_pos (u : Dir E) : 0 < radius s c u := inv_pos.mpr (gauge_pos_dir hc u)

theorem radius_cont : Continuous (radius s c) :=
  ((continuous_gauge (s.convex.translate_preimage_right c)
    (shifted_nhds hc)).comp continuous_subtype_val).inv₀
      fun u => (gauge_pos_dir hc u).ne'

theorem edge_cont : Continuous (edge s c) :=
  continuous_const.add ((radius_cont hc).smul continuous_subtype_val)

theorem edge_mem (u : Dir E) : edge s c u ∈ s.U ∧ edge s c u ∉ interior s.U := by
  have hv : Convex ℝ (shifted s c) := s.convex.translate_preimage_right c
  have he : gauge (shifted s c) (radius s c u • u.val) = 1 := by
    rw [gauge_smul_of_nonneg (radius_pos hc u).le,smul_eq_mul,radius,
      inv_mul_cancel₀ (gauge_pos_dir hc u).ne']
  have h := (gauge_eq_one_iff_mem_frontier hv (shifted_nhds hc)).mp he
  change _ ∈ frontier ((Homeomorph.addLeft c) ⁻¹' s.U) at h
  rw [← Homeomorph.preimage_frontier,mem_preimage,frontier,s.compact.isClosed.closure_eq] at h
  exact h

theorem line_in (u : Dir E) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    line s c u t ∈ interior s.U :=
  s.convex.add_smul_sub_mem_interior (edge_mem hc u).1 hc ht

theorem radial_iff (u : Dir E) {r : ℝ} (hr : 0 < r) :
    c + (radius s c u*r) • u.val ∈ s.U ↔ r ≤ 1 := by
  have hv : Convex ℝ (shifted s c) := s.convex.translate_preimage_right c
  have h := gauge_le_one_iff_mem_closure (x := (radius s c u*r) • u.val) hv (shifted_nhds hc)
  have hs : IsCompact (shifted s c) := (Homeomorph.addLeft c).isCompact_preimage.mpr s.compact
  rw [hs.isClosed.closure_eq,gauge_smul_of_nonneg (mul_pos (radius_pos hc u) hr).le,
    smul_eq_mul,mul_right_comm,radius,inv_mul_cancel₀ (gauge_pos_dir hc u).ne',one_mul] at h
  exact h.symm

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem radial_integral (u : Dir E) (f : E → ℝ) :
    (∫ r in Ioi (0:ℝ), r^(finrank ℝ E-1)*s.U.indicator f (c+r • u.val)) =
      radius s c u ^ finrank ℝ E * ∫ t, (if t < 1 then
        (1-t)^(finrank ℝ E-1)*f (line s c u t) else 0) ∂ν := by
  let R := radius s c u
  let g := fun r : ℝ => r^(finrank ℝ E-1)*s.U.indicator f (c+r • u.val)
  have he := integral_comp_mul_left_Ioi' g 0 (radius_pos hc u)
  rw [mul_zero,smul_eq_mul] at he
  change (∫ r in Ioi 0, g r) = _
  rw [← he,← integral_const_mul,ν,ray,← integral_const_mul,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ici,← integral_sub_left_eq_self _ volume (1:ℝ)]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t < 1
  · rw [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr ht))]
    have hr := radial_iff hc u (sub_pos.mpr ht)
    rw [sub_le_self_iff] at hr
    by_cases hp : 0 ≤ t
    · unfold g
      rw [indicator_of_mem (mem_Ici.mpr hp),indicator_of_mem (hr.mpr hp),ite_eq_left ht,mul_pow,
        show c + (radius s c u * (1-t)) • u.val = line s c u t by unfold line edge; module,
        show radius s c u ^ finrank ℝ E = radius s c u * radius s c u^(finrank ℝ E-1) by
          rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ finrank ℝ E from finrank_pos)]]
      ring
    unfold g
    rw [indicator_of_notMem (show t ∉ Ici (0:ℝ) from hp),indicator_of_notMem (mt hr.mp hp)]
    ring
  rw [indicator_of_notMem (show 1-t ∉ Ioi (0:ℝ) from mt sub_pos.mp ht)]
  by_cases hp : t ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hp,ite_eq_right ht,mul_zero]
  rw [indicator_of_notMem hp]

theorem integrate (f : E → ℝ) (hf : Continuous f) :
    (∫ x in s.U, f x) = ∫ u : Dir E, radius s c u ^ finrank ℝ E *
      (∫ t, (if t < 1 then (1-t)^(finrank ℝ E-1)*f (line s c u t) else 0) ∂ν)
        ∂(volume : Measure E).toSphere := by
  have hi : Integrable (s.U.indicator f) :=
    (hf.continuousOn.integrableOn_compact s.compact).integrable_indicator
    s.compact.measurableSet
  rw [← integral_indicator s.compact.measurableSet,← integral_add_left_eq_self _ c,
    polar (hi.comp_add_left c)]
  exact integral_congr_ae (ae_of_all _ (fun u => radial_integral hc u f))

end NonAffineSinkhorn.Cone
