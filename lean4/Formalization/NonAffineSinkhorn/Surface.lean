module

public import Formalization.NonAffineSinkhorn.Polar

/-! A two-term integration lemma in the polar chart. The error is
dominated on the full half-line, including the part beyond the centre. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Cone

theorem ray_scale (g : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t, g t ∂ν)/h = ∫ t, g (h*t) ∂ν := by
  unfold ν ray
  rw [integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,
    integral_comp_mul_left_Ioi _ 0 hh,mul_zero,smul_eq_mul,div_eq_inv_mul]

theorem ray_pos : ∀ᵐ t ∂ν, 0 < t := by
  rw [ν,ray,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact ae_restrict_mem measurableSet_Ioi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {c : E}

def sample (s : Model E) (c : E) (J : ℝ → E → ℝ) (h : ℝ) (u : Dir E) (t : ℝ) :=
  if h*t < 1 then (1-h*t)^(finrank ℝ E-1)*J h (line s c u (h*t)) else 0

def error (s : Model E) (c : E) (J : ℝ → E → ℝ) (L : Dir E → ℝ → ℝ)
    (h : ℝ) (u : Dir E) (t : ℝ) :=
  (sample s c J h u t - L u t)/h

variable [MeasurableSpace E] [BorelSpace E]

def surface (s : Model E) (c : E) (A : Dir E → ℝ) :=
  ∫ u : Dir E, radius s c u ^ finrank ℝ E * A u ∂(volume : Measure E).toSphere

theorem error_meas (hc : c ∈ interior s.U) {J : ℝ → E → ℝ} {L : Dir E → ℝ → ℝ} {h : ℝ}
    (hj : Continuous (J h)) (hl : Continuous (uncurry L)) :
    Measurable (uncurry (error s c J L h)) := by
  have hu := edge_cont hc
  unfold error sample line uncurry
  exact ((Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    (by fun_prop) measurable_const).sub hl.measurable).div_const _

theorem integrate_limit [Nontrivial E] (hc : c ∈ interior s.U)
    {J : ℝ → E → ℝ} {L B : Dir E → ℝ → ℝ} {A : Dir E → ℝ} {M : ℝ → ℝ}
    (hj : ∀ h, 0 < h → Continuous (J h)) (hl : Continuous (uncurry L))
    (ha : Continuous A) (hi : ∀ u, Integrable (L u) ν)
    (he : ∀ u, (∫ t, L u t ∂ν) = A u) (hm : Integrable M ν)
    (hd : ∀ h, 0 < h → ∀ u, ∀ t : ℝ, 0 < t → |error s c J L h u t| ≤ M t)
    (ht : ∀ᵐ u ∂(volume : Measure E).toSphere, ∀ t : ℝ, 0 < t →
      Tendsto (fun h => error s c J L h u t) (𝓝[>] 0) (𝓝 (B u t))) :
    Tendsto (fun h => ((∫ x in s.U, J h x)-h*surface s c A)/h^2)
      (𝓝[>] 0) (𝓝 (surface s c (fun u => ∫ t, B u t ∂ν))) := by
  let σ := (volume : Measure E).toSphere
  let R := fun u => radius s c u ^ finrank ℝ E
  let D := fun h u => ∫ t, error s c J L h u t ∂ν
  have hR : Continuous R := (radius_cont hc).pow _
  have h₁ {h : ℝ} (hh : 0 < h) (u : Dir E) :
      AEStronglyMeasurable (error s c J L h u) ν :=
    ((error_meas hc (hj h hh) hl).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h₂ {h : ℝ} (hh : 0 < h) (u : Dir E) :
      ∀ᵐ t ∂ν, ‖error s c J L h u t‖ ≤ M t := ray_pos.mono fun t h' => hd h hh u t h'
  have h₃ {h : ℝ} (hh : 0 < h) : AEStronglyMeasurable (fun u => R u * D h u) σ :=
    hR.aestronglyMeasurable.mul
      (error_meas hc (hj h hh) hl).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have h₄ {h : ℝ} (hh : 0 < h) : ∀ᵐ u ∂σ, ‖R u * D h u‖ ≤ ‖R u‖ * (∫ t, M t ∂ν) := by
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hm (h₂ hh u)) (norm_nonneg _)
  have h₅ : Integrable (fun u => ‖R u‖ * (∫ t, M t ∂ν)) σ :=
    (compact_int hR.norm).mul_const _
  have hlim : Tendsto (fun h => ∫ u, R u * D h u ∂σ) (𝓝[>] 0)
      (𝓝 (surface s c (fun u => ∫ t, B u t ∂ν))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ h₅
    · filter_upwards [ht] with u hu
      apply Tendsto.const_mul
      apply tendsto_integral_filter_of_dominated_convergence _ _ _ hm
      · exact ray_pos.mono fun t hp => hu t hp
      · exact Eventually.mono self_mem_nhdsWithin fun h hh => h₁ hh u
      exact Eventually.mono self_mem_nhdsWithin fun h hh => h₂ hh u
    · exact Eventually.mono self_mem_nhdsWithin fun h hh => h₃ hh
    exact Eventually.mono self_mem_nhdsWithin fun h hh => h₄ hh
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have hu (u : Dir E) : (∫ t, (if t < 1 then
      (1-t)^(finrank ℝ E-1)*J h (line s c u t) else 0) ∂ν) =
      h*(h*D h u + A u) := by
    have hi' := hm.mono' (h₁ hp u) (h₂ hp u)
    rw [mul_comm h (h*D h u + A u),← div_eq_iff hp.ne',ray_scale _ hp,← he u]
    unfold D
    rw [← integral_const_mul,← integral_add (hi'.const_mul _) (hi u)]
    apply integral_congr_ae
    filter_upwards with t
    rw [error,mul_div_cancel₀ _ hp.ne',sub_add_cancel]
    rfl
  rw [integrate hc _ (hj h hp)]
  have hq (u : Dir E) : R u * (h*(h*D h u + A u)) =
      h^2 * (R u*D h u) + h * (R u*A u) := by ring
  simp_rw [hu]
  change _ = ((∫ u, R u * (h*(h*D h u+A u)) ∂σ)-h*(∫ u, R u*A u ∂σ))/h^2
  simp_rw [hq]
  have hw : Integrable (fun u => R u*A u) σ := compact_int (hR.mul ha)
  rw [integral_add ((h₅.mono' (h₃ hp) (h₄ hp)).const_mul _)
    (hw.const_mul _),integral_const_mul,integral_const_mul,
    add_sub_cancel_right,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne')]

end NonAffineSinkhorn.Cone
