module

public import Formalization.NonAffineSinkhorn.AmbientIteration
public import Formalization.NonAffineSinkhorn.TwoScale
public import Formalization.NonAffineSinkhorn.Sample

/-! Recover the full second remainder using only the two laws. The input J
can be any approximation of the debiased value with a cubic absolute error.
Extrapolation at the two finer scales removes the constant and surface terms. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn
namespace Recovery

def offset (J : ℝ → ℝ) (t : ℝ) := (8*J t - J (4*t))/7
def leading (J : ℝ → ℝ) (t : ℝ) := (J (4*t) - J t)/(7*t^(3/2:ℝ))
def second (J : ℝ → ℝ) (t : ℝ) :=
  (J t - offset J (t^3) - leading J (t^3)*t^(3/2:ℝ))/t^2
def residual (J : ℝ → ℝ) (w a t : ℝ) := (J t - w - a*t^(3/2:ℝ))/t^2

def sequence (J : ℝ → ℝ) (n : ℕ) := second J (sample n)

variable {F J : ℝ → ℝ} {w a H t : ℝ}

theorem four_power (ht : 0 < t) : (4*t)^(3/2:ℝ) = 8*t^(3/2:ℝ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht.le,
    (epsilon_powers (by norm_num : (0:ℝ) ≤ 4)).1,
    show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
  norm_num

theorem decompose (J : ℝ → ℝ) (w a : ℝ) (ht : 0 < t) :
    offset J t - w = t^2 * ((8*residual J w a t - 16*residual J w a (4*t))/7) ∧
    leading J t - a = √t * ((16*residual J w a (4*t) - residual J w a t)/7) := by
  unfold offset leading residual
  rw [four_power ht]
  constructor
  · field_simp
    ring
  have he : t^2 = √t * t^(3/2:ℝ) := by
    rw [(epsilon_powers ht.le).1,(epsilon_powers ht.le).2.1]
    ring
  have hn : 0 < t^(3/2:ℝ) := by positivity
  have hr : √t = t^2/t^(3/2:ℝ) := (eq_div_iff hn.ne').mpr he.symm
  rw [hr]
  field_simp
  ring

theorem second_identity (J : ℝ → ℝ) (w a : ℝ) (ht : 0 < t) :
    second J t = residual J w a t +
      t * (((1-8*t^3)*residual J w a (t^3) +
        16*(t^3-1)*residual J w a (4*t^3))/7) := by
  obtain ⟨h₁,h₂⟩ := decompose J w a (pow_pos ht 3)
  have he : t^(3/2:ℝ) = √(t^3) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul ht.le]
    norm_num
  rw [second,sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,
    show residual J w a t = (J t - w - a*t^(3/2:ℝ))/t^2 from rfl,he,add_mul,
    mul_right_comm (√(t^3)) _ (√(t^3)),Real.mul_self_sqrt (pow_nonneg ht.le 3)]
  field_simp
  ring

theorem perturbation (a : ℝ) (ht : 0 < t) (hc : |F t + w - J t| ≤ H*t^3) :
    |residual F 0 a t - residual J w a t| ≤ H*t := by
  rw [residual,residual,sub_zero,← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos (pow_pos ht 2),div_le_iff₀ (pow_pos ht 2),
    show F t - (J t-w) = F t+w-J t by ring]
  exact hc.trans_eq (by ring)

theorem bounded (hs : (fun t => F t - a*t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
    (hc : ∀ t > 0, |F t + w - J t| ≤ H*t^3) :
    ∃ C ≥ 0, ∀ᶠ t : ℝ in 𝓝[>] 0, |residual J w a t| ≤ C := by
  obtain ⟨A,hA⟩ := isBigO_iff.mp hs
  refine ⟨|A|+|H|,by positivity,?_⟩
  filter_upwards [hA,self_mem_nhdsWithin,
    (eventually_le_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with t h ht h₁
  have hp : 0 < t := ht
  have h₂ : |residual F 0 a t| ≤ |A| := by
    rw [residual,sub_zero,abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
    rw [norm_eq_abs,norm_eq_abs,abs_of_pos (pow_pos hp 2)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have h₃ := (perturbation a hp (hc t hp)).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self H) hp.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) h₁))
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h₃]

theorem lower_orders (hs : (fun t => F t - a*t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
    (hc : ∀ t > 0, |F t + w - J t| ≤ H*t^3) :
    (fun t => offset J t - w) =O[𝓝[>] (0:ℝ)] (fun t => t^2) ∧
    (fun t => leading J t - a) =O[𝓝[>] (0:ℝ)] Real.sqrt := by
  obtain ⟨C,hC,hq⟩ := bounded hs hc
  have hh := (Richardson.scale_right (by norm_num : (0:ℝ) < 4)).eventually hq
  constructor
  · apply IsBigO.of_bound (4*C)
    filter_upwards [hq,hh,self_mem_nhdsWithin] with t h₁ h₂ ht
    rw [(decompose J w a ht).1,norm_mul,mul_comm (4*C)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_eq_abs,abs_le]
    constructor <;> linarith only [hC,abs_le.mp h₁,abs_le.mp h₂]
  apply IsBigO.of_bound (3*C)
  filter_upwards [hq,hh,self_mem_nhdsWithin] with t h₁ h₂ ht
  rw [(decompose J w a ht).2,norm_mul,mul_comm (3*C)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_eq_abs,abs_le]
  constructor <;> linarith only [hC,abs_le.mp h₁,abs_le.mp h₂]

theorem second_bound (hs : (fun t => F t - a*t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
    (hc : ∀ t > 0, |F t + w - J t| ≤ H*t^3) :
    (fun t => residual F 0 a t - second J t) =O[𝓝[>] (0:ℝ)] (fun t => t) := by
  obtain ⟨C,hC,hq⟩ := bounded hs hc
  have hh := (Richardson.scale_right (by norm_num : (0:ℝ) < 4)).comp cube_right
  apply IsBigO.of_bound (H+4*C)
  filter_upwards [cube_right.eventually hq,hh.eventually hq,self_mem_nhdsWithin,
    (eventually_le_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with t h₁ h₂ ht hle
  have hp : 0 < t := ht
  have hr := pow_le_one₀ hp.le hle (n := 3)
  have h₃ : |1-8*t^3| ≤ 7 := abs_le.mpr (by constructor <;> linarith [pow_pos hp 3])
  have h₄ : |t^3-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [pow_pos hp 3])
  have h₅ := mul_le_mul h₃ h₁ (abs_nonneg _) (by norm_num)
  have h₆ := mul_le_mul h₄ h₂ (abs_nonneg _) zero_le_one
  simp only [comp_apply] at h₆
  rw [← abs_mul] at h₅ h₆
  rw [second_identity J w a hp,norm_eq_abs,norm_eq_abs,abs_of_pos hp,
    ← sub_sub,add_mul]
  refine (abs_sub _ _).trans (add_le_add (perturbation a hp (hc t hp)) ?_)
  rw [abs_mul,abs_of_pos hp,mul_comm (4*C)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [abs_le]
  constructor <;> linarith only [hC,abs_le.mp h₅,abs_le.mp h₆]

theorem second_error (hs : (fun t => F t - a*t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
    (hc : ∀ t > 0, |F t + w - J t| ≤ H*t^3) :
    Tendsto (fun t => residual F 0 a t - second J t) (𝓝[>] 0) (𝓝 0) :=
  (second_bound hs hc).trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)

end Recovery
end NonAffineSinkhorn
