module

public import Formalization.NonAffineSinkhorn.LogLayer
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Oscillating traces in an actual Euclidean ball. The power of the
radius is retained, including its contribution at second order. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Module SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Trace

def radial (n : ℕ) (f : ℝ → ℝ) (t : ℝ) := if t < 1 then (1-t)^n * f t else 0
def perturb (χ : ℝ → ℝ) (a t : ℝ) := 1 + a * χ t * osc t
def shell (n : ℕ) (χ : ℝ → ℝ) (a b t : ℝ) := b * radial n (perturb χ a) (b*t)

@[simp] theorem shell_zero (n : ℕ) (χ : ℝ → ℝ) (a b : ℝ) : shell n χ a b 0 = b := by
  simp [shell, radial, perturb, osc]

variable {χ m : ℝ → ℝ} {a b : ℝ}

theorem shell_measurable (hχ : Continuous χ) (n : ℕ) (a b : ℝ) :
    Measurable (shell n χ a b) := by
  unfold shell radial perturb osc phase
  apply Measurable.const_mul
  apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) _ measurable_const
  fun_prop

theorem radial_bound (n : ℕ) (hχ : ∀ t, |χ t| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    |radial n (perturb χ a) s - 1| ≤ (1 + |a| + n)*s := by
  unfold radial
  split_ifs with h
  · have hn : 0 ≤ (1-s)^n := pow_nonneg (by linarith) _
    have hu : (1-s)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hl : 1 - (n:ℝ)*s ≤ (1-s)^n := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -s by linarith) n
    have he : |(1-s)^n * (a * χ s * osc s)| ≤ |a| * s := by
      rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_mul]
      apply (mul_le_of_le_one_left (by positivity) hu).trans
      exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hχ s)) (osc_bound hs)
        (abs_nonneg _) (abs_nonneg _)
    unfold perturb
    rw [abs_le]
    constructor <;> linarith only [hl, hu, hs, (abs_le.mp he).1, (abs_le.mp he).2]
  · rw [zero_sub, abs_neg, abs_one]
    exact (le_of_not_gt h).trans (le_mul_of_one_le_left hs (by
      linarith [abs_nonneg a, Nat.cast_nonneg (α := ℝ) n]))

theorem shell_bound (n : ℕ) (hχ : ∀ t, |χ t| ≤ 1) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    |shell n χ a b t - shell n χ a b 0| ≤ (b^2*(1 + |a| + n))*t := by
  rw [shell_zero, shell, ← mul_sub_one, abs_mul, abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left (radial_bound n hχ (mul_nonneg hb.le ht))
    hb.le).trans_eq (by ring)

theorem shell_slope (n : ℕ) (hχ : Continuous χ) (h₀ : χ 0 = 1)
    (hb : 0 < b) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => (shell n χ a b (step θ k*s) - shell n χ a b 0)/(step θ k*s))
      atTop (𝓝 (b^2 * (a*sin θ - n))) := by
  let t := fun k => step θ k * (b*s)
  have hp (k : ℕ) : 0 < t k := mul_pos (exp_pos _) (mul_pos hb hs)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hp⟩
    simpa using ((step_zero θ).mono_right nhdsWithin_le_nhds).mul_const (b*s)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hd : HasDerivAt (fun z : ℝ => (1-z)^n) (-(n:ℝ)) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow n
  have hu : Tendsto (fun k => ((1-t k)^n-1)/t k) atTop (𝓝 (-(n:ℝ))) := by
    simpa [Function.comp_def, div_eq_inv_mul] using hd.tendsto_slope_zero_right.comp ht
  have hv := ((((ht'.const_sub 1).pow n).mul
    (((hχ.tendsto 0).comp ht').const_mul a)).mul (phase_limit θ (mul_pos hb hs)))
  simp only [h₀, sub_zero, one_pow, mul_one, one_mul] at hv
  rw [sub_eq_neg_add]
  apply ((hu.add hv).const_mul (b^2)).congr'
  filter_upwards [ht'.eventually_lt_const zero_lt_one] with k hk
  have he : b * (step θ k*s) = t k := by unfold t; ring
  rw [shell_zero]
  simp only [shell, radial, he, ite_eq_left hk, perturb, osc, Function.comp_apply]
  change b^2 * (((1-t k)^n-1)/t k + (1-t k)^n * (a*χ (t k)) * phase (t k)) = _
  rw [← he]
  have : 0 < step θ k := exp_pos _
  field_simp
  ring

theorem shell_limit (hm : IsProfile m) (n : ℕ) (hχ : Continuous χ) (h₀ : χ 0 = 1)
    (hc : ∀ t, |χ t| ≤ 1) (hb : 0 < b) (θ : ℝ) :
    Tendsto (fun k => quotient m (shell n χ a b) (step θ k)) atTop
      (𝓝 (b^2 * (a*sin θ - n) * moment m)) :=
  quotient_limit hm (shell_measurable hχ n a b) (shell_bound n hc hb)
    (.of_forall fun _ => exp_pos _) (fun _ hs => shell_slope n hχ h₀ hb θ hs)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def area := (finrank ℝ E : ℝ) * volume.real (ball (0:E) 1)

theorem area_pos : 0 < area E := by
  have h : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_pos (Nat.cast_pos.mpr finrank_pos) h

theorem ball_depth (f : ℝ → ℝ) :
    (∫ x in ball (0:E) 1, f (1-‖x‖)) =
      area E * ∫ t in Ioi (0:ℝ), radial (finrank ℝ E - 1) f t := by
  let F := fun r : ℝ => if r < 1 then f (1-r) else 0
  have eq : (ball (0:E) 1).indicator (fun x => f (1-‖x‖)) = fun x => F ‖x‖ := by
    ext x
    simp [indicator, F, mem_ball]
  rw [← integral_indicator measurableSet_ball, eq, integral_fun_norm_addHaar volume F]
  simp only [smul_eq_mul, nsmul_eq_mul, area, mul_assoc]
  congr 2
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_left_eq_self _ volume (1:ℝ)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [indicator, mem_Ioi, F, sub_pos, sub_lt_self_iff, sub_sub_cancel, radial]
  split_ifs <;> simp_all

def ballLog (m f : ℝ → ℝ) (b h : ℝ) :=
  ∫ x in ball (0:E) 1, f (1-‖x‖) * log (m (((1-‖x‖)/b)/h))

theorem ballLog_eq (m χ : ℝ → ℝ) (a h : ℝ) (hb : 0 < b) :
    ballLog E m (perturb χ a) b h =
      area E * normalLog m (shell (finrank ℝ E - 1) χ a b) h := by
  let H := fun t : ℝ => radial (finrank ℝ E - 1)
    (fun s => perturb χ a s * log (m (s/b/h))) t
  rw [ballLog, ball_depth E (fun t => perturb χ a t * log (m (t/b/h)))]
  have e := integral_comp_mul_left_Ioi' H 0 hb
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at e
  unfold normalLog ν ray
  rw [integral_Ici_eq_integral_Ioi]
  congr 1
  refine e.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  simp only [H, shell, radial, mul_div_cancel_left₀ _ hb.ne']
  split_ifs <;> ring

def ballSecond (m f : ℝ → ℝ) (b h : ℝ) :=
  (ballLog E m f b h / h - area E * b * zeroth m)/h

def ballDifference (m f : ℝ → ℝ) (b h : ℝ) :=
  ballSecond E m f b h - ballSecond E m f 1 h / 2 - ballSecond E m f (b^2) h / 2

theorem ball_limit (hm : IsProfile m) (hχ : Continuous χ) (h₀ : χ 0 = 1)
    (hc : ∀ t, |χ t| ≤ 1) (hb : 0 < b) (θ : ℝ) :
    Tendsto (fun k => ballDifference E m (perturb χ a) b (step θ k)) atTop
      (𝓝 (area E * (-(1-b^2)^2 / 2) * ((a*sin θ - (finrank ℝ E - 1 : ℕ)) * moment m))) := by
  let n := finrank ℝ E - 1
  have hl (d : ℝ) (hd : 0 < d) :
      Tendsto (fun k => ballSecond E m (perturb χ a) d (step θ k)) atTop
        (𝓝 (area E * (d^2 * (a*sin θ - n) * moment m))) := by
    apply ((shell_limit (a := a) hm n hχ h₀ hc hd θ).const_mul (area E)).congr
    intro k
    rw [quotient, ballSecond, ballLog_eq E _ _ _ _ hd, shell_zero]
    unfold n
    ring
  convert! ((hl b hb).sub ((hl 1 one_pos).div_const 2)).sub
    ((hl (b^2) (pow_pos hb 2)).div_const 2) using 2
  unfold n
  ring

theorem ball_no_limit (hm : IsProfile m) (hχ : Continuous χ) (h₀ : χ 0 = 1)
    (hc : ∀ t, |χ t| ≤ 1) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ 1) (L : ℝ) :
    ¬ Tendsto (ballDifference E m (perturb χ a) b) (𝓝[>] 0) (𝓝 L) := by
  intro hl
  have hu (θ : ℝ) := tendsto_nhds_unique (hl.comp (step_zero θ))
    (ball_limit E hm hχ h₀ hc hb θ)
  have e := (hu (π/2)).symm.trans (hu (-(π/2)))
  rw [sin_neg, sin_pi_div_two] at e
  have hm' : 0 < moment m := lt_trans (by norm_num : (0:ℝ) < 1/32) hm.strict_moments.2
  have hs : 1-b^2 ≠ 0 := by intro h; apply hne; nlinarith
  linarith only [e, mul_pos (mul_pos (mul_pos (area_pos E) (sq_pos_of_ne_zero hs)) ha) hm']

end NonAffineSinkhorn.Trace
