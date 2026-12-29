module

public import Formalization.NonAffineSinkhorn.Trace
public import Formalization.NonAffineSinkhorn.Chord

/-! The logarithmic layer with an actual depth cutoff. Allows first-order
normal traces along a sequence, including nondifferentiable data. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Trace

def zeroth (m : ℝ → ℝ) := ∫ s, log (m s) ∂ν

def normalLog (m A : ℝ → ℝ) (h : ℝ) := ∫ t, A t * log (m (t/h)) ∂ν

def quotient (m A : ℝ → ℝ) (h : ℝ) :=
  (normalLog m A h / h - A 0 * zeroth m)/h

theorem normal_scale (m A : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    normalLog m A h / h = ∫ s, A (h*s) * log (m s) ∂ν := by
  unfold normalLog ν ray
  have e := integral_comp_mul_left_Ioi (fun t => A t * log (m (t/h))) 0 hh
  simp only [mul_zero, mul_div_cancel_left₀ _ hh.ne', smul_eq_mul] at e
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, div_eq_inv_mul]
  exact e.symm

theorem quotient_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {m A : ℝ → ℝ} (hm : IsProfile m) (hA : Measurable A) {D : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |A t - A 0| ≤ D*t) {u : α → ℝ}
    (hu : ∀ᶠ n in l, 0 < u n) {a : ℝ}
    (hd : ∀ s : ℝ, 0 < s → Tendsto (fun n => (A (u n*s) - A 0)/(u n*s)) l (𝓝 a)) :
    Tendsto (fun n => quotient m A (u n)) l (𝓝 (a * moment m)) := by
  let F := fun h s : ℝ => (A (h*s) - A 0)/h * log (m s)
  have hi : Integrable (fun s => s * log (m s)) ν := by
    simpa [ν,ray,IntegrableOn] using hm.log_moment_integrable 1
  have hme (h : ℝ) : AEStronglyMeasurable (F h) ν :=
    (((hA.comp (measurable_const.mul measurable_id)).sub measurable_const).div_const h).aestronglyMeasurable.mul
      hm.log_int.aestronglyMeasurable
  have hdom {h : ℝ} (hh : 0 < h) : ∀ᵐ s ∂ν, ‖F h s‖ ≤ D * ‖s * log (m s)‖ := by
    filter_upwards [ae_ray] with s hs
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_le_iff₀ hh]
    linarith only [hb _ (mul_nonneg hh.le hs)]
  have eq {h : ℝ} (hh : 0 < h) : (∫ s, F h s ∂ν) = quotient m A h := by
    have i := (hi.norm.const_mul D).mono' (hme h) (hdom hh)
    have j := hm.log_int.const_mul (A 0)
    have e (s : ℝ) : A (h*s) * log (m s) = h * F h s + A 0 * log (m s) := by
      unfold F
      field_simp
      ring
    rw [quotient, normal_scale m A hh, zeroth]
    simp_rw [e]
    erw [integral_add (i.const_mul h) j, integral_const_mul, integral_const_mul]
    field_simp
    ring
  unfold moment
  rw [← integral_const_mul]
  have hl : ∀ᵐ s ∂ν, Tendsto (fun n => F (u n) s) l (𝓝 (a * (s * log (m s)))) := by
    filter_upwards [ae_ray] with s hs
    rcases hs.eq_or_lt with he|hs
    · simp [← he, F]
      exact tendsto_const_nhds
    apply ((hd s hs).mul_const (s * log (m s))).congr'
    filter_upwards [hu] with n hn
    unfold F
    field_simp
  exact (tendsto_integral_filter_of_dominated_convergence (F := fun n => F (u n))
    (fun s => D * ‖s * log (m s)‖) (.of_forall fun _ => hme _) (hu.mono fun _ h => hdom h)
    (hi.norm.const_mul D) hl).congr' (hu.mono fun _ h => eq h)

theorem smooth_quotient {m A : ℝ → ℝ} (hm : IsProfile m) (hA : Measurable A) {D : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → |A t - A 0| ≤ D*t) {a : ℝ}
    (hd : HasDerivWithinAt A a (Ici 0) 0) :
    Tendsto (quotient m A) (𝓝[>] 0) (𝓝 (a * moment m)) := by
  apply quotient_limit (l := 𝓝[>] (0:ℝ)) (u := id) hm hA hb self_mem_nhdsWithin
  intro s hs
  have ht : Tendsto (fun h : ℝ => id h * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const s
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hh hs
  have hder := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Ici_sdiff_left] at hder
  simpa only [Function.comp_def, slope_def_field, sub_zero] using hder.comp ht

end NonAffineSinkhorn.Trace
