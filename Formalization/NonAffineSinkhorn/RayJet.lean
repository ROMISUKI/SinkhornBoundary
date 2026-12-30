module

public import Formalization.NonAffineSinkhorn.Transverse

/-! The two Taylor terms that enter the logarithmic part of the cost:
the density including the polar Jacobian, and the normalized depth. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Moving Slice

theorem small_mul {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h : ℝ => h*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using small.mul_const t,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact mul_pos hh ht

theorem log_difference {m : ℝ → ℝ} (hm : IsProfile m) {x : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hx : Tendsto x (𝓝[>] 0) (𝓝 a))
    (hv : Tendsto (fun h => (x h - a)/h) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun h => (log (m (x h)) - log (m a))/h) (𝓝[>] 0) (𝓝 (b * -flux m a)) := by
  have hd := (profile_strict hm ha).log (hm.pos a ha.le).ne'
  rw [slopeAt,mul_div_cancel_right₀ _ (hm.pos a ha.le).ne'] at hd
  simp only [div_eq_inv_mul,← smul_eq_mul] at hv
  have h := Moving.first (h := id) (x := fun _ => a) hd.hasStrictFDerivAt
    tendsto_const_nhds hx
    (Eventually.mono self_mem_nhdsWithin fun i hi => (show 0 < i from hi).ne') hv
  simpa only [id_eq,smul_eq_mul,div_eq_inv_mul,ContinuousLinearMap.toSpanSingleton_apply] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {F f : E → ℝ} {c : E}
namespace Cone

def jac (s : Model E) (f : E → ℝ) (c : E) (u : Dir E) (t : ℝ) :=
  (1-t)^(finrank ℝ E-1) * f (line s c u t)

def jacSlope (s : Model E) (f : E → ℝ) (c : E) (u : Dir E) :=
  fderivWithin ℝ f s.U (edge s c u) (c-edge s c u) -
    ((finrank ℝ E-1:ℕ):ℝ)*f (edge s c u)

theorem jac_zero (s : Model E) (f : E → ℝ) (c : E) (u : Dir E) :
    jac s f c u 0 = f (edge s c u) := by simp [jac,line_zero]

variable (hc : c ∈ interior s.U) (hf : ContDiffOn ℝ 1 f s.U)
include hc hf

theorem jac_deriv (u : Dir E) : HasDerivWithinAt (jac s f c u)
    (jacSlope s f c u) (Ici 0) 0 := by
  have hl : HasDerivAt (line s c u) (c-edge s c u) 0 := by
    unfold line
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (c-edge s c u)).const_add (edge s c u))
  have hd := (hf.differentiableOn one_ne_zero _ (edge_mem hc u).1).hasFDerivWithinAt
  have ht := hd.comp_hasDerivWithinAt_of_eq 0 hl.hasDerivWithinAt
    (fun _ ht => line_mem hc u ht) (line_zero s c u).symm
  have hp := (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow (finrank ℝ E-1))
  have h := (hp.hasDerivWithinAt.mul ht).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE zero_lt_one)
  convert! h using 1
  simp [jacSlope,line_zero]
  ring

theorem jac_limit (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => (jac s f c u (h*t)-f (edge s c u))/h) (𝓝[>] 0)
      (𝓝 (jacSlope s f c u*t)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (jac_deriv hc hf u)
  rw [Ici_sdiff_left] at h
  apply ((h.comp (small_mul ht)).mul_const t).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [comp_apply,slope_def_field,sub_zero,jac_zero]
  field_simp

theorem jac_bounds : ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Dir E,
    |f (edge s c u)| ≤ A ∧ ∀ t ∈ Icc (0:ℝ) 1,
    |jac s f c u t| ≤ A ∧ |jac s f c u t-f (edge s c u)| ≤ B*t := by
  obtain ⟨A,hA⟩ := s.compact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_const (y := c) |>.sub (edge_cont hc)).continuousOn
  let K := s.U ×ˢ Icc (0:ℝ) 1
  let g := fun q : E × ℝ => (1-q.2)^(finrank ℝ E-1) * f q.1
  have hg : ContDiffOn ℝ 1 g K :=
    ((contDiffOn_const.sub contDiffOn_snd).pow _).mul
      (hf.comp contDiffOn_fst fun _ h => h.1)
  obtain ⟨L,hL⟩ := hg.exists_lipschitzOnWith one_ne_zero (s.convex.prod (convex_Icc _ _))
    (s.compact.prod isCompact_Icc)
  refine ⟨|A|,by positivity,L*(|D|+1),by positivity,?_⟩
  intro u
  have hz := (edge_mem hc u).1
  have hb (x : E) (hx : x ∈ s.U) : |f x| ≤ |A| :=
    (hA x hx).trans (le_abs_self _)
  refine ⟨hb _ hz,?_⟩
  intro t ht
  have hy := line_mem hc u ht
  constructor
  · rw [jac,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))).trans (hb _ hy)
  have hs := hL.dist_le_mul (line s c u t,t) ⟨hy,ht⟩ (edge s c u,0)
    ⟨hz,left_mem_Icc.mpr zero_le_one⟩
  have he : g (edge s c u,0) = f (edge s c u) := by simp [g]
  rw [Real.dist_eq,he,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1,dist_eq_norm,
    line,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at hs
  apply hs.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  apply max_le
  · rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right (((hD u trivial).trans (le_abs_self D)).trans
      (le_add_of_nonneg_right zero_le_one)) ht.1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (a := (1:ℝ)) (abs_nonneg D)) ht.1

end Cone
open Cone
namespace Model.Defining
variable (H : s.Defining F) (hc : c ∈ interior s.U)
  (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
include H hc he

theorem depth_accel (u : Dir E) :
    Tendsto (fun t => (s.R (line s c u t)-rate s F c u*t)/t^2)
      (𝓝[>] 0) (𝓝 (accel s F c u)) := by
  let z := edge s c u
  obtain ⟨hz,hi⟩ := edge_mem hc u
  have hv : Tendsto (fun t : ℝ => t⁻¹ • (line s c u t-z)) (𝓝[>] 0) (𝓝 (c-z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change c-z = t⁻¹ • (z+t • (c-z)-z)
    rw [add_sub_cancel_left,inv_smul_smul₀ (show 0 < t from ht).ne']
  have hy : Tendsto (line s c u) (𝓝[>] 0) (𝓝 z) := Local.move z (c-z)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), id t ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun t ht => (show 0 < t from ht).ne'
  have h₁ := Moving.second (x := fun _ => z) H.smooth tendsto_const_nhds hy hh hv
  have h₂ := Moving.first (x := fun _ => z) ((H.speed_at hz).hasStrictFDerivAt_fderiv one_ne_zero)
    tendsto_const_nhds hy hh hv
  have h₃ := (H.speed_at hz).continuousAt.tendsto.comp hy
  apply ((h₁.sub (h₂.const_mul (rate s F c u))).div h₃ (H.speed_pos hz).ne').congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have ht' := ht.1
  have hy' := line_mem hc u ⟨ht.1.le,ht.2⟩
  have hp := H.speed_pos hy'
  have hq := H.speed_pos hz
  rw [Pi.div_apply,he _ hy',H.zero z hz hi,show line s c u t-z = t • (c-z) from
    add_sub_cancel_left _ _,map_smul]
  simp only [comp_apply,smul_eq_mul,id_eq,rate,z]
  field_simp
  ring

theorem depth_slope (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => (s.R (line s c u (h*t))/h - rate s F c u*t)/h)
      (𝓝[>] 0) (𝓝 (accel s F c u*t^2)) := by
  apply (((H.depth_accel hc he u).comp (small_mul ht)).mul_const (t^2)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [comp_apply]
  field_simp

theorem depth_scale (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => s.R (line s c u (h*t))/h) (𝓝[>] 0) (𝓝 (rate s F c u*t)) := by
  have h := ((H.depth_slope hc he u ht).mul small).add_const (rate s F c u*t)
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [div_mul_cancel₀ _ (show 0 < r from hr).ne',sub_add_cancel]

end Model.Defining
end NonAffineSinkhorn
