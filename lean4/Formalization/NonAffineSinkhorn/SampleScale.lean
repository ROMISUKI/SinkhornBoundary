module

public import Formalization.NonAffineSinkhorn.Cluster

/-! A fixed sequence of scales. Taking the first integer strictly above
the reciprocal fourth power gives a smaller scale with controlled error. -/
@[expose] public noncomputable section
open Real Set Filter Function
open scoped Topology
namespace NonAffineSinkhorn

def sample (n : ℕ) : ℝ := 1 / √(√((n:ℝ) + 1))

def sampleIndex (ε : ℝ) : ℕ := ⌊1/ε^4⌋₊

theorem sample_pos (n : ℕ) : 0 < sample n := by
  unfold sample
  positivity

theorem sample_strictAnti : StrictAnti sample := by
  intro m n h
  unfold sample
  exact one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt (by positivity)
    (sqrt_lt_sqrt (by positivity) (add_lt_add_left (Nat.cast_lt.mpr h) 1)))

theorem sample_le_one (n : ℕ) : sample n ≤ 1 := by
  simpa [sample] using sample_strictAnti.antitone (Nat.zero_le n)

theorem sample_tendsto : Tendsto sample atTop (𝓝[>] 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_nhdsWithin_iff.mpr ⟨(tendsto_sqrt_atTop.comp
    (tendsto_sqrt_atTop.comp ht)).const_div_atTop 1,.of_forall sample_pos⟩

theorem sample_fourth (n : ℕ) : sample n ^ 4 = 1 / ((n:ℝ) + 1) := by
  rw [sample,div_pow,one_pow,show (4:ℕ) = 2*2 from rfl,pow_mul,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]

theorem sampleIndex_tendsto : Tendsto sampleIndex (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun ε : ℝ => 1/ε^4) (𝓝[>] 0) atTop := by
    simpa only [comp_def,one_div,inv_pow] using
      (tendsto_pow_atTop (n := 4) (by norm_num)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  exact tendsto_nat_floor_atTop.comp ht

theorem sample_mesh {ε : ℝ} (hε : 0 < ε) :
    sample (sampleIndex ε) ≤ ε ∧ (ε / sample (sampleIndex ε))^2 ≤ 1 + ε^4 := by
  let n := sampleIndex ε
  have hs := sample_pos n
  have he : (ε / sample n)^4 = ε^4 * ((n:ℝ) + 1) := by
    rw [div_pow,sample_fourth,one_div,div_inv_eq_mul]
  have h₁ : 1 ≤ ε / sample n := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [one_pow,he]
    exact (div_le_iff₀' (pow_pos hε 4)).mp (Nat.lt_floor_add_one _).le
  refine ⟨(one_le_div hs).mp h₁,(pow_le_pow_right₀ h₁ (by norm_num : (2:ℕ) ≤ 4)).trans ?_⟩
  rw [he,mul_add,mul_one]
  exact add_le_add_left ((le_div_iff₀' (pow_pos hε 4)).mp (Nat.floor_le (by positivity))) _

theorem sample_relative {ε : ℝ} (hε : 0 < ε) :
    |sample (sampleIndex ε) / ε - 1| ≤ ε^4 := by
  let s := sample (sampleIndex ε)
  have hs : 0 < s := sample_pos _
  obtain ⟨hle,hr⟩ := sample_mesh hε
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hε).mpr hle)),neg_sub]
  calc
    1 - s/ε = (ε-s)/ε := by rw [sub_div,div_self hε.ne']
    _ ≤ (ε-s)/s := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hs hle
    _ = ε/s - 1 := by rw [sub_div,div_self hs.ne']
    _ ≤ ε^4 := by
      have h := (le_self_pow₀ ((one_le_div hs).mpr hle) (by norm_num : (2:ℕ) ≠ 0)).trans hr
      linarith only [h]

/-- For a nonnegative quantity increasing at most quadratically between
the two scales, the error after division by the squared scale is small. -/
theorem sample_normalized_bound {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ (ε / sample (sampleIndex ε))^2 * x) :
    |x / sample (sampleIndex ε)^2 - y / ε^2| ≤ x * ε^2 := by
  let s := sample (sampleIndex ε)
  have hs : 0 < s := sample_pos _
  have he : x/s^2 - y/ε^2 = ((ε/s)^2 * x - y)/ε^2 := by field_simp
  rw [he,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hy) (sq_nonneg ε)),
    div_le_iff₀ (pow_pos hε 2)]
  linarith only [hxy,mul_le_mul_of_nonneg_right (sample_mesh hε).2 hx]

end NonAffineSinkhorn
