module

public import Formalization.NonAffineSinkhorn.Moving

/-! Strict differentiability in the open half-line. Both arguments of
the profile move when the plane of comparison depends on the base point. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Slice

variable {m : ℝ → ℝ}

theorem row_deriv_cont (hm : IsProfile m) : Continuous (row ν Gd m) := by
  obtain ⟨B,hB⟩ := hm.abs_bound
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : Integrable (fun y => 4 * (2 * exp 1 * gaussian (2*2) x y) * B) ν :=
    (((int_gaussian (by norm_num : (0:ℝ)<2*2) x).const_mul (2 * exp 1)).const_mul
      4 |>.mul_const B).integrableOn
  apply tendsto_integral_filter_of_dominated_convergence (F := fun z y => Gd z y * m y)
    _ (.of_forall fun z => (Gd_int_mul hm.cont hB z).aestronglyMeasurable) _ hi
  · filter_upwards with y
    exact ((Gd_cont.comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).tendsto x
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<2)] with z hz
  filter_upwards [ae_ray] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  rw [mem_ball,Real.dist_eq] at hz
  have h := (Gd_bound z y).trans
    (mul_le_mul_of_nonneg_left (gaussian_dom (by norm_num) hz.le y) (by norm_num))
  exact mul_le_mul h (hB _ hy) (abs_nonneg _) ((abs_nonneg _).trans h)

def slopeAt (m : ℝ → ℝ) (z : ℝ) := -flux m z * m z

theorem profile_strict (hm : IsProfile m) {z : ℝ} (hz : 0 < z) :
    HasStrictDerivAt m (slopeAt m z) z := by
  have h : ContinuousAt m z := hm.cont.continuousAt (Ici_mem_nhds hz)
  apply hasStrictDerivAt_of_hasDerivAt_of_continuousAt
  · filter_upwards [lt_mem_nhds hz] with x hx
    exact (hm.hasDeriv x (le_of_lt hx)).hasDerivAt (Ici_mem_nhds hx)
  exact ((h.mul (row_deriv_cont hm).continuousAt).neg.mul h)

theorem profile_difference (hm : IsProfile m) {a b : ℝ → ℝ} {z t : ℝ} (hz : 0 < z)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 z)) (hb : Tendsto b (𝓝[>] 0) (𝓝 z))
    (ht : Tendsto (fun h => (a h - b h)/h) (𝓝[>] 0) (𝓝 t)) :
    Tendsto (fun h => (m (a h) - m (b h))/h) (𝓝[>] 0) (𝓝 (t * slopeAt m z)) := by
  simp only [div_eq_inv_mul,← smul_eq_mul] at ht
  have hd := Moving.first (h := id) (profile_strict hm hz).hasStrictFDerivAt hb ha
    (Eventually.mono self_mem_nhdsWithin fun x h => (show 0 < x from h).ne') ht
  simpa only [id_eq,smul_eq_mul,div_eq_inv_mul,ContinuousLinearMap.toSpanSingleton_apply] using hd

theorem plane_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : E} (hn : ‖n‖ = 1) (s : ℝ) :
    ∀ᵐ r : E, ⟪n,r⟫ ≠ s := by
  let V : AffineSubspace ℝ E :=
    ⟨{r | ⟪n,r⟫ = s},by
      intro c x y z hx hy hz
      simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add,inner_add_right,inner_sub_right,
        real_inner_smul_right] at *
      rw [hx,hy,hz]
      ring⟩
  have hV : V ≠ ⊤ := by
    intro he
    have h : ⟪n,(s+1) • n⟫ = s := (show (s+1) • n ∈ V by rw [he]; trivial)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at h
    linarith
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_affineSubspace volume V hV

end NonAffineSinkhorn.Slice
