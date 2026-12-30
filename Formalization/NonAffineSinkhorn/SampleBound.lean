module

public import Formalization.NonAffineSinkhorn.SampleScale

/-! A quantitative sampling bound for the true bias. Each term is compared
after normalization, so no bound on the normalized remainder is needed. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Asymptotics SinkhornBoundary
open scoped Topology ENNReal
namespace NonAffineSinkhorn

theorem sample_leading_bound (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let s := sample (sampleIndex ε)
    |A * (s^(3/2:ℝ)/s^2 - ε^(3/2:ℝ)/ε^2)| ≤ |A| * ε^2 := by
  intro s
  have hs : 0 < s := sample_pos _
  have hle : s ≤ ε := (sample_mesh hε).1
  have hn : 0 ≤ (3/2:ℝ) := by norm_num
  have hr : ε^(3/2:ℝ) ≤ (ε/s)^2 * s^(3/2:ℝ) := by
    calc
      ε^(3/2:ℝ) = (ε/s * s)^(3/2:ℝ) := by rw [div_mul_cancel₀ _ hs.ne']
      _ = (ε/s)^(3/2:ℝ) * s^(3/2:ℝ) := mul_rpow (by positivity) hs.le
      _ ≤ (ε/s)^2 * s^(3/2:ℝ) := by
        rw [← Real.rpow_two (ε/s)]
        exact mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le ((one_le_div hs).mpr hle) (by norm_num)) (by positivity)
  have hb := sample_normalized_bound hε (rpow_nonneg hs.le _) (rpow_le_rpow hs.le hle hn) hr
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_of_le_one_left (sq_nonneg ε)
    (rpow_le_one hs.le (sample_le_one _) hn))) (abs_nonneg A)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g : E → ℝ}

theorem open_cost_scale (hf : DomainDensity U f) (hg : DomainDensity V g)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    let F := fun ε => (euclideanCost ε (law volume U f) (law volume V g)).toReal
    F s ≤ F t ∧ F t ≤ t/s * F s := by
  intro F
  let μ := law volume U f
  let ν := law volume V g
  have ht := hs.trans_le hst
  have hl := euclideanCost_le_scale μ ν ht s
  rw [max_eq_left ((div_le_one ht).mpr hst),ENNReal.ofReal_one,one_mul] at hl
  have hu := euclideanCost_le_scale μ ν hs t
  rw [max_eq_right ((one_le_div hs).mpr hst)] at hu
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (open_costs hf hg s).1) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hr
  exact ⟨ENNReal.toReal_mono (open_costs hf hg t).1 hl,hr⟩

theorem sample_cost_bound (hf : DomainDensity U f) (hg : DomainDensity V g)
    {ε : ℝ} (hε : 0 < ε) :
    let F := fun t => (euclideanCost t (law volume U f) (law volume V g)).toReal
    let s := sample (sampleIndex ε)
    |F s / s^2 - F ε / ε^2| ≤ F 1 * ε^2 := by
  intro F s
  have hs : 0 < s := sample_pos _
  have hle : s ≤ ε := (sample_mesh hε).1
  have hx : 0 ≤ F s := ENNReal.toReal_nonneg
  obtain ⟨h₁,h₂⟩ := open_cost_scale hf hg hs hle
  have h₃ := (open_cost_scale hf hg hs (sample_le_one _)).1
  refine (sample_normalized_bound hε hx h₁ ?_).trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg ε))
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ ((one_le_div hs).mpr hle) (by norm_num)) hx)

def sampleConstant (U V : Set E) (f g : E → ℝ) (M : E → E →L[ℝ] E) :=
  let μ := law volume U f
  let ν := law volume V g
  (euclideanCost 1 μ ν).toReal + (euclideanCost 1 μ μ).toReal/2 +
    (euclideanCost 1 ν ν).toReal/2 + (euclideanW2Sq μ ν).toReal + |surfaceCoefficient U f M|

variable (hf : DomainDensity U f) (hg : DomainDensity V g) (M : E → E →L[ℝ] E)
include hf hg

/-- The error is bounded at every positive scale, without regularity
assumptions on the map or on the boundaries. -/
theorem sample_error_bound {ε : ℝ} (hε : 0 < ε) :
    |surfaceRatio U V f g M (sample (sampleIndex ε)) - surfaceRatio U V f g M ε| ≤
      sampleConstant U V f g M * ε^2 := by
  have hr := (one_le_div (sample_pos _)).mpr (sample_mesh hε).1
  have hw := sample_normalized_bound
    (x := (euclideanW2Sq (law volume U f) (law volume V g)).toReal)
    hε ENNReal.toReal_nonneg le_rfl (le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ hr))
  have hc := sample_cost_bound hf hg hε
  have hx := sample_cost_bound hf hf hε
  have hy := sample_cost_bound hg hg hε
  have ha := sample_leading_bound (surfaceCoefficient U f M) hε
  rw [surfaceRatio,surfaceRatio,euclideanBias,euclideanBias,sampleConstant,abs_le]
  constructor
  · linear_combination (abs_le.mp hc).1 + (abs_le.mp hx).2 / 2 + (abs_le.mp hy).2 / 2 +
      (abs_le.mp hw).2 + (abs_le.mp ha).2
  · linear_combination (abs_le.mp hc).2 + (abs_le.mp hx).1 / 2 + (abs_le.mp hy).1 / 2 +
      (abs_le.mp hw).1 + (abs_le.mp ha).1

theorem sample_error :
    (fun ε => surfaceRatio U V f g M (sample (sampleIndex ε)) - surfaceRatio U V f g M ε)
      =O[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  apply IsBigO.of_bound (sampleConstant U V f g M)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
  exact sample_error_bound hf hg M hε

theorem sample_error_tendsto :
    Tendsto (fun ε => surfaceRatio U V f g M (sample (sampleIndex ε)) - surfaceRatio U V f g M ε)
      (𝓝[>] 0) (𝓝 0) := by
  apply (sample_error hf hg M).trans_tendsto
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).pow 2

end NonAffineSinkhorn
