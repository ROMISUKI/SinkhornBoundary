module
public import Formalization.SinkhornBoundary.Supplement.NormalArea

/-! Euclidean normalization of the area measure. The trace integral is
the inner Minkowski content with continuous weights. Surface measure is
finite and has full support on the boundary, without connectedness. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {U A : Set E} {k : ℕ} {r t a b : ℝ} {p : E} {F : E → ℝ}

def cylinder (U : Set E) (b : ℝ) := (area U).prod (volume.restrict (Ioo 0 b))

namespace Tube
variable (u : Tube k U r)
include u

theorem area_pos (hp : p ∈ frontier U) (ha : IsOpen A) (ha' : p ∈ A) :
    0 < area U A := by
  have hr := inner_subset u.pos (half_lt_self u.pos).le
  have hm := slab_meas U (I := Ioo 0 (r/2)) measurableSet_Ioo
  have hφ : foot U ⁻¹' A ∈ 𝓝 p := (foot_cont hp).preimage_mem_nhds
    (ha.mem_nhds (by rwa [foot_eq hp]))
  have hd : depth U ⁻¹' Iio (r/2) ∈ 𝓝 p :=
    (depth_cont U).continuousAt.preimage_mem_nhds (gt_mem_nhds
      (by rw [depth_zero hp]; exact half_pos u.pos))
  obtain ⟨W,hsub,hw,hp'⟩ := _root_.mem_nhds_iff.mp (inter_mem hφ hd)
  have hn := mem_closure_iff.mp hp.1 W hw hp'
  have hpos := (hw.inter u.opened).measure_pos volume hn
  have hl : W ∩ U ⊆ column U A (Ioo 0 (r/2)) := fun _ hx ↦
    ⟨(hsub hx.1).1,(depth_pos u.opened u.ne).mpr hx.2,(hsub hx.1).2⟩
  have hpos' := hpos.trans_le (measure_mono hl)
  have hc : ContinuousOn (weight U) (slab U (Ioo 0 (r/2))) :=
    fun _ hx ↦ (u.weight_cont (abs_lt.mpr (hr hx))).continuousWithinAt
  have hab : volume.restrict (slab U (Ioo 0 (r/2))) ≪
      (flatVolume U).restrict (slab U (Ioo 0 (r/2))) := by
    rw [flatVolume,restrict_withDensity hm]
    refine withDensity_absolutelyContinuous' (hc.aemeasurable hm).ennreal_ofReal ?_
    exact (ae_restrict_mem hm).mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr
      (u.weight_pos (abs_lt.mpr (hr hx)))).ne'
  by_contra! h
  have hz := u.flat_column ha.measurableSet measurableSet_Ioo hr
  rw [nonpos_iff_eq_zero.mp h,zero_mul] at hz
  have h₀ := hab (s := foot U ⁻¹' A) (by rw [Measure.restrict_apply' hm]; exact hz)
  rw [Measure.restrict_apply' hm] at h₀
  exact hpos'.ne' h₀

theorem area_int (hf : ContinuousOn F (frontier U)) : Integrable F (area U) := by
  let := u.area_finite
  have hi : IntegrableOn F (frontier U) (area U) := hf.integrableOn_compact u.compact
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem u.area_ae] at hi

theorem cylinder_ae (b : ℝ) :
    ∀ᵐ z ∂cylinder U b, z ∈ frontier U ×ˢ Ioo (0:ℝ) b := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (isClosed_frontier.measurableSet.prod
    measurableSet_Ioo)).mpr
  filter_upwards [u.area_ae] with p hp
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ⟨hp,ht⟩

theorem cylinder_int {G : E × ℝ → ℝ} (hg : ContinuousOn G (frontier U ×ˢ Icc 0 a))
    (hb : b ≤ a) : Integrable G (cylinder U b) := by
  let := u.area_finite
  let : IsFiniteMeasure (cylinder U b) := by unfold cylinder; infer_instance
  have hi : IntegrableOn G (frontier U ×ˢ Icc 0 a) (cylinder U b) :=
    hg.integrableOn_compact (u.compact.prod isCompact_Icc)
  have ht : ∀ᵐ z ∂cylinder U b, z ∈ frontier U ×ˢ Icc (0:ℝ) a :=
    (u.cylinder_ae b).mono fun _ hz ↦ ⟨hz.1,hz.2.1.le,hz.2.2.le.trans hb⟩
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ht] at hi

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem along_mem (hp : p ∈ frontier U) (ht : 0 ≤ t) (ht' : t < r) :
    along U p t ∈ closure U := by
  rcases ht.eq_or_lt with rfl|h
  · simpa only [along,zero_smul,sub_zero] using hp.1
  apply subset_closure
  rw [← depth_pos u.opened u.ne,(u.inverse p hp t (by rwa [abs_of_pos h])).2]
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
theorem layer_cont (ha : a < r) (hf : ContinuousOn F (closure U)) :
    ContinuousOn (fun z : E × ℝ ↦ jac U z.1 z.2 * F (along U z.1 z.2))
      (frontier U ×ˢ Icc 0 a) := by
  have hn := (normal_smooth u.opened u.regular).continuousOn
  have hg : ContinuousOn (fun z : E × ℝ ↦ along U z.1 z.2) (frontier U ×ˢ Icc 0 a) :=
    continuousOn_fst.sub (continuousOn_snd.smul (hn.comp continuousOn_fst (fun _ hz ↦ hz.1)))
  refine ContinuousOn.mul (fun z hz ↦ ?_) (hf.comp hg (fun _ hz ↦
    u.along_mem hz.1 hz.2.1 (hz.2.2.trans_lt ha)))
  exact (u.jac_cont (x := z.1) (by rw [depth_zero hz.1,abs_zero]; exact u.pos) z.2).continuousWithinAt

theorem layer_integral (hb : b < r) (hf : ContinuousOn F (closure U)) :
    (∫ x in slab U (Ioo 0 b), F x) =
      ∫ p, ∫ t in Ioo 0 b, jac U p t * F (along U p t) ∂volume ∂area U := by
  let := u.area_finite
  have hi := u.cylinder_int (u.layer_cont hb hf) le_rfl
  rw [u.normal_integral hb F hi.aestronglyMeasurable]
  exact integral_prod _ hi

theorem cylinder_average {G : E × ℝ → ℝ} (ha : 0 < a)
    (hg : ContinuousOn G (frontier U ×ˢ Icc 0 a)) :
    Tendsto (fun b ↦ (∫ z, G z ∂cylinder U b)/b) (𝓝[>] 0)
      (𝓝 (∫ p, G (p,0) ∂area U)) := by
  let := u.area_finite
  let M := (area U).real univ
  have hm : 0 ≤ M := measureReal_nonneg
  let g := fun p ↦ G (p,0)
  have hc : ContinuousOn (fun z : E × ℝ ↦ g z.1) (frontier U ×ˢ Icc 0 a) :=
    hg.comp (continuousOn_fst.prodMk continuousOn_const)
      (fun _ hz ↦ ⟨hz.1,left_mem_Icc.mpr ha.le⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he : 0 < ε / (M+1) := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((u.compact.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) (ε/(M+1)) he
  filter_upwards [Ioo_mem_nhdsGT (lt_min ha hδ)] with b hb
  have hb' := hb.1
  have ⟨hba,hbd⟩ := lt_min_iff.mp hb.2
  let : IsFiniteMeasure (cylinder U b) := by unfold cylinder; infer_instance
  have hvol : (volume.restrict (Ioo 0 b)).real univ = b := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal hb'.le]
  have hmass : (cylinder U b).real univ = M*b := by
    rw [cylinder,← univ_prod_univ,measureReal_prod_prod,hvol]
  have h₁ : (∫ z, g z.1 ∂cylinder U b) = b * ∫ p, G (p,0) ∂area U := by
    rw [cylinder,integral_fun_fst,hvol,smul_eq_mul]
  have hs : ‖∫ z, G z - g z.1 ∂cylinder U b‖ ≤ ε/(M+1) * (cylinder U b).real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [u.cylinder_ae b] with z hz
    have ht : dist z (z.1,(0:ℝ)) < δ := by
      rw [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_pos hz.2.1]
      exact max_lt hδ (hz.2.2.trans hbd)
    rw [← dist_eq_norm]
    exact (hd z ⟨hz.1,hz.2.1.le,hz.2.2.le.trans hba.le⟩
      (z.1,0) ⟨hz.1,left_mem_Icc.mpr ha.le⟩ ht).le
  rw [integral_sub (u.cylinder_int hg hba.le) (u.cylinder_int hc hba.le),h₁,hmass] at hs
  rw [dist_eq_norm,div_sub' hb'.ne',norm_div,Real.norm_eq_abs b,abs_of_pos hb',div_lt_iff₀ hb']
  apply lt_of_le_of_lt hs
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < M+1)]
  linarith only [mul_pos hε hb']

theorem minkowski (hf : ContinuousOn F (closure U)) :
    Tendsto (fun b ↦ (∫ x in {x ∈ U | infDist x Uᶜ < b}, F x)/b) (𝓝[>] 0)
      (𝓝 (∫ p, F p ∂area U)) := by
  have ht := u.cylinder_average (half_pos u.pos) (u.layer_cont (half_lt_self u.pos) hf)
  simp only [jac_zero,along,zero_smul,sub_zero,one_mul] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT u.pos] with b hb
  have he : {x ∈ U | infDist x Uᶜ < b} = slab U (Ioo 0 b) := by
    ext x
    change x ∈ U ∧ infDist x Uᶜ < b ↔ 0 < depth U x ∧ depth U x < b
    rw [depth_pos u.opened u.ne]
    exact and_congr_right fun hx ↦ by rw [depth_inside hx]
  rw [he,u.normal_integral hb.2 F (u.cylinder_int (u.layer_cont hb.2 hf) le_rfl).aestronglyMeasurable]
  rfl

end Tube
end SinkhornBoundary.Collar
