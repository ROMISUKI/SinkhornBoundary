module

public import Formalization.NonAffineSinkhorn.Exit
public import Formalization.NonAffineSinkhorn.Window
public import Formalization.NonAffineSinkhorn.Infimum

/-! A geometric criterion in the original coordinates: a Lipschitz depth
vanishing on the boundary, normalized to first order in the metric there.
It gives exponential localization of the row defect, and suffices for
the interior expansion of the actual entropy-regularized value. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Filter
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Frame
open Model Local Chart Slice
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : Model E} (p : Frame d)

structure Depth : Prop where
  zero : ∀ y ∈ d.U, y ∉ interior d.U → d.R y = 0
  lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ d.U, ∀ y ∈ d.U, d.R x - d.R y ≤ L * ‖y-x‖
  plane : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ interior d.U, ∃ n : E, ‖n‖ = 1 ∧
    ∀ y ∈ d.U, |d.R x - ⟪n,p.A x (y-x)⟫ - d.R y| ≤ D*‖y-x‖*(d.R x + ‖y-x‖)

theorem mid_lower (x : d.U) {y : E} (hy : y ∈ d.U) :
    ‖y-x.val‖ ≤ (√d.c)⁻¹ * ‖p.mid x y‖ := by
  rw [le_inv_mul_iff₀ (sqrt_pos.mpr d.cpos)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, sq_sqrt d.cpos.le]
  apply (d.lower _ x.property _ hy).trans
  rw [chord_identity (p.pair _ x.property)]
  exact sub_le_self _ (sq_nonneg _)

theorem mid_error {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ x ∈ d.U, ∀ y ∈ d.U, ‖p.k x y‖ ≤ B*‖y-x‖^2) (x : d.U)
    {n : E} (hn : ‖n‖ = 1)
    (he : ∀ y ∈ d.U, |d.R x - ⟪n,p.A x (y-x.val)⟫ - d.R y| ≤
      D*‖y-x.val‖*(d.R x + ‖y-x.val‖)) {y : E} (hy : y ∈ d.U) :
    let b := (√d.c)⁻¹
    |d.R x - ⟪n,p.mid x y⟫ - d.R y| ≤
      (D*b + (D+B)*b^2) * ‖p.mid x y‖ * (d.R x + ‖p.mid x y‖) := by
  intro b
  have hm : p.mid x y = p.A x (y-x.val) + p.k x y := by
    unfold mid coord k delta
    module
  have hr := d.rn x
  have hc := d.cpos
  have hp : 0 ≤ b := by unfold b; positivity
  have hk := abs_real_inner_le_norm n (p.k x y)
  rw [hn, one_mul] at hk
  have h₁ := p.mid_lower x hy
  change ‖y-x.val‖ ≤ b*‖p.mid x y‖ at h₁
  rw [show d.R x - ⟪n,p.mid x y⟫ - d.R y =
      (d.R x - ⟪n,p.A x (y-x.val)⟫ - d.R y) - ⟪n,p.k x y⟫ by
    rw [hm,inner_add_right]; ring]
  apply ((abs_sub _ _).trans (add_le_add (he _ hy) (hk.trans (hb _ x.property y hy)))).trans
  calc
    _ ≤ D*(b*‖p.mid x y‖)*(d.R x+b*‖p.mid x y‖) + B*(b*‖p.mid x y‖)^2 := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ D*b*‖p.mid x y‖^2 by positivity,
        show 0 ≤ (D+B)*b^2*‖p.mid x y‖*d.R x by positivity]

theorem control_at (H : p.Depth) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ x : d.U, x.val ∈ interior d.U →
      ∀ n : E, ‖n‖ = 1 → (∀ y ∈ d.U, |d.R x - ⟪n,p.A x (y-x.val)⟫ - d.R y| ≤
        D*‖y-x.val‖*(d.R x + ‖y-x.val‖)) →
      ∀ h : ℝ, 0 < h → Control n (p.region x h) (p.height x h) (d.R x/h) h K L := by
  obtain ⟨M,hM,hl⟩ := H.lip
  obtain ⟨B,hB,hb⟩ := p.delta_bound
  let b := (√d.c)⁻¹
  have hc := d.cpos
  have hp : 0 < b := by unfold b; positivity
  let K := D*b + (D+B)*b^2
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,1+M*b,by linarith [mul_nonneg hM hp.le],?_⟩
  intro x hx n hn he h hh
  apply control_of_exit hn (div_nonneg (d.rn _) hh.le) hh hK
    (by linarith [mul_nonneg hM hp.le]) _ _ _ _ (p.exits H.zero x hx h)
  · intro r
    apply indicator_nonneg
    exact fun _ _ => div_nonneg (d.rn _) hh.le
  · exact fun r hr => indicator_of_notMem hr _
  · rintro r ⟨y,hy,eq⟩
    have hm := p.mid_lower x hy
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hm
    have hu := (hl _ x.property _ hy).trans (mul_le_mul_of_nonneg_left hm hM)
    rw [p.height_eq x hy eq]
    change _ ≤ M*(b*(h*‖r‖)) at hu
    field_simp
    linarith only [hu, mul_nonneg hh.le (norm_nonneg r)]
  · rintro r ⟨y,hy,eq⟩
    have hm := p.mid_error hD hB hb x hn he hy
    change |d.R x - ⟪n,p.mid x y⟫ - d.R y| ≤
      K * ‖p.mid x y‖ * (d.R x + ‖p.mid x y‖) at hm
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hh, real_inner_smul_right] at hm
    rw [p.height_eq x hy eq, show d.R x/h-⟪n,r⟫-d.R y/h =
      (d.R x-h*⟪n,r⟫-d.R y)/h by field_simp, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hm.trans_eq (by field_simp)

theorem controls (H : p.Depth) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ x : d.U, x.val ∈ interior d.U →
      ∃ n, ∀ h : ℝ, 0 < h → Control n (p.region x h) (p.height x h) (d.R x/h) h K L := by
  obtain ⟨D,hD,hd⟩ := H.plane
  obtain ⟨K,hK,L,hL,h⟩ := p.control_at H hD
  refine ⟨K,hK,L,hL,?_⟩
  intro x hx
  obtain ⟨n,hn,he⟩ := hd _ hx
  exact ⟨n,h x hx n hn he⟩

variable [MeasurableSpace E] [BorelSpace E]
variable {h : ℝ}

theorem region_meas (x : d.U) (h : ℝ) : MeasurableSet (p.region x h) :=
  (d.compact.image (p.mid_smooth x).continuous).measurableSet.preimage (by fun_prop)

theorem height_meas (x : d.U) (h : ℝ) : Measurable (p.height x h) := by
  classical
  have hi := p.inv_continuous x
  have hs : ContinuousOn (fun r : E => h • r) (p.region x h) := by fun_prop
  have hc : ContinuousOn (fun r => d.R (invFunOn (p.mid x) d.U (h • r))/h) (p.region x h) :=
    (d.cr.comp_continuousOn (hi.comp hs (fun _ h => h))).div_const _
  exact hc.measurable_piecewise continuousOn_const (p.region_meas x h)

theorem deficit_eq (x : d.U) (hh : 0 < h) :
    residual d.μ (p.chartP h) x =
      deficit d.m (p.region x h) (p.height x h) (d.R x/h) := by
  rw [residual, p.image_row hh, ← show p.mid x = coord (p.A x) (p.B x) d.T x from rfl,
    deficit, div_mul_eq_mul_div, scale, ← div_div,
    mul_div_assoc, scaled_integral (d.compact.image (p.mid_smooth x).continuous).measurableSet 0 _ hh]
  congr 3
  apply integral_congr_ae
  filter_upwards with r
  rw [zero_add]
  by_cases hr : r ∈ p.region x h
  · rw [indicator_of_mem (show h • r ∈ p.mid x '' d.U from hr), indicator_of_mem hr, height,
      indicator_of_mem hr, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow, neg_div,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]
    rfl
  rw [indicator_of_notMem (show h • r ∉ p.mid x '' d.U from hr), indicator_of_notMem hr, zero_mul]

variable [IsProbabilityMeasure d.μ]

theorem chart_decay (H : p.Depth) :
    ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x : d.U,
      |residual d.μ (p.chartP h) x / h| ≤ B * exp (-c*(d.R x/h)) := by
  let _ : CompactSpace d.U := isCompact_iff_compactSpace.mp d.compact
  obtain ⟨K,hK,L,hL,hc⟩ := p.controls H
  obtain ⟨c,hc',B,hB,he⟩ := deficit_bound E d.profile hK hL
  refine ⟨c,hc',B,hB,?_⟩
  intro h hh
  let S := {x : d.U | x.val ∈ interior d.U}
  have hu (x : d.U) : x ∈ closure S := by
    obtain ⟨z,hz,_⟩ := d.ae_interior.exists
    rw [closure_subtype]
    apply closure_mono (show interior d.U ⊆ Subtype.val '' S from fun y hy =>
      ⟨⟨y,interior_subset hy⟩,hy,rfl⟩)
    rw [d.convex.closure_interior_eq_closure_of_nonempty_interior ⟨_,hz⟩]
    exact subset_closure x.property
  have hi := ((residual_cont d.μ (p.chartP_cont hh)).div_const h).abs
  have hj : Continuous (fun x : d.U => B * exp (-c*(d.R x/h))) := by
    have := d.cr
    fun_prop
  refine fun x => closure_minimal (s := S) ?_ (isClosed_le hi hj) (hu x)
  intro y hy
  obtain ⟨n,hn⟩ := hc _ hy
  change |residual d.μ (p.chartP h) y / h| ≤ _
  rw [p.deficit_eq y hh]
  exact he (div_nonneg (d.rn _) hh.le) hh (p.region_meas _ _) (p.height_meas _ _) (hn h hh)

theorem value_interior [Fintype ι] (b : OrthonormalBasis ι ℝ E) (H : p.Depth) :
    Tendsto (fun h : ℝ => (d.value h - p.layer h)/h^2) (𝓝[>] 0)
      (𝓝 (∫ x in d.U, p.integrand b x)) := by
  obtain ⟨c,hc,B,hB,he⟩ := p.chart_decay H
  apply p.infimum_limit b hB
  filter_upwards [self_mem_nhdsWithin] with h hh
  intro x
  have hi : 0 < h := hh
  have ht := he h hi x
  rw [abs_div, abs_of_pos hi, div_le_iff₀ hi] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (div_nonneg (d.rn _) hi.le)))) hi.le)

end NonAffineSinkhorn.Frame
