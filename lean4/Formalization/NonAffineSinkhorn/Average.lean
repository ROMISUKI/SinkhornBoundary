module

public import Formalization.NonAffineSinkhorn.Repair
public import Mathlib.MeasureTheory.Measure.Real

/-! Construct the averaging kernel and prove the common domination of
both its one-step and two-step terms. -/
@[expose] public noncomputable section
open MeasureTheory Metric Function Set

namespace NonAffineSinkhorn.Repair

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {h m M : ℝ}

def tent (h : ℝ) (x y : X) := max (h - dist x y) 0
def total (μ : Measure X) (h : ℝ) (x : X) := ∫ y, tent h x y ∂μ
def localAvg (μ : Measure X) (h : ℝ) (x y : X) := tent h x y / total μ h x

omit [CompactSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem tent_cont (h : ℝ) : Continuous (uncurry (tent (X := X) h)) := by
  unfold uncurry tent
  fun_prop

theorem total_cont (μ : Measure X) [IsFiniteMeasure μ] (h : ℝ) :
    Continuous (total μ h) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (μ := μ) isCompact_univ (tent_cont h).continuousOn (by simp))

theorem total_lower (μ : Measure X) [IsFiniteMeasure μ] (h : ℝ) (x : X) :
    μ.real (closedBall x (h/2)) * (h/2) ≤ total μ h x := by
  have hi : Integrable (tent h x) μ := compact_int (by unfold tent; fun_prop)
  unfold total
  rw [← smul_eq_mul, ← setIntegral_const]
  apply le_trans _ (setIntegral_le_integral (s := closedBall x (h/2)) hi
    (ae_of_all _ fun y => le_max_right _ _))
  apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
    measurableSet_closedBall
  intro y hy
  apply le_trans _ (le_max_left _ _)
  rw [dist_comm]
  linarith [Metric.mem_closedBall.mp hy]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem local_zero (μ : Measure X) {x y : X} (hy : h ≤ dist x y) : localAvg μ h x y = 0 := by
  rw [localAvg, tent, max_eq_right (sub_nonpos.mpr hy), zero_div]

theorem local_average (hh : 0 < h) (hm : 0 < m)
    (hl : ∀ x, m ≤ μ.real (closedBall x (h/2))) :
    Average μ (localAvg μ h) ∧ ∀ x y, localAvg μ h x y ≤ 2/m := by
  have hb (x : X) : m * (h/2) ≤ total μ h x :=
    (mul_le_mul_of_nonneg_right (hl x) (by positivity)).trans (total_lower μ h x)
  have hp (x : X) : 0 < total μ h x := lt_of_lt_of_le (by positivity) (hb x)
  refine ⟨⟨(tent_cont h).div ((total_cont μ h).comp continuous_fst) (fun z => (hp z.1).ne'),
    fun x _ => div_nonneg (le_max_right _ _) (hp x).le, fun x => ?_⟩, fun x y => ?_⟩
  · unfold localAvg
    rw [integral_div]
    exact div_self (hp x).ne'
  · rw [localAvg, div_le_div_iff₀ (hp x) hm]
    have ht : tent h x y ≤ h := max_le (sub_le_self _ dist_nonneg) hh.le
    linarith only [mul_le_mul_of_nonneg_right ht hm.le, hb x]

theorem local_mix_bound (hh : 0 < h) (hm : 0 < m)
    (hl : ∀ x, m ≤ μ.real (closedBall x (h/2)))
    (hu : ∀ x, μ.real (closedBall x h) ≤ M) (x y : X) :
    mix μ (localAvg μ h) (fun _ => 1) x y ≤ M * (2/m * (2/m)) := by
  obtain ⟨a, hb⟩ := local_average hh hm hl
  have hi := a.mix_int (continuous_const (y := (1:ℝ))) x y
  unfold mix
  apply le_trans _ (mul_le_mul_of_nonneg_right (hu x) (by positivity))
  rw [← smul_eq_mul, ← setIntegral_const]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x h)
    (f := fun z => 1 * localAvg μ h z x * localAvg μ h z y) (by
      intro z hz
      rw [local_zero μ (le_of_not_ge (mt Metric.mem_closedBall.mpr hz)), mul_zero, zero_mul])]
  apply setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
    measurableSet_closedBall
  intro z _
  rw [one_mul]
  exact mul_le_mul (hb _ _) (hb _ _) (a.nonneg _ _) (by positivity)

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem local_mix_zero (μ : Measure X) {x y : X} (hy : 2*h ≤ dist x y) :
    mix μ (localAvg μ h) (fun _ => 1) x y = 0 := by
  unfold mix
  apply integral_eq_zero_of_ae
  filter_upwards with z
  rw [Pi.zero_apply]
  rcases le_or_gt h (dist z x) with hx | hx
  · rw [local_zero μ hx, mul_zero, zero_mul]
  · have hz : h ≤ dist z y := by linarith [dist_triangle x z y, dist_comm z x]
    rw [local_zero μ hz, mul_zero]

theorem local_control {a b c v : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hv : 0 < v)
    (hl : ∀ x, a*v ≤ μ.real (closedBall x (h/2)))
    (hu : ∀ x, μ.real (closedBall x h) ≤ b*v)
    {P : X → X → ℝ} (hp : ∀ x y, 0 < P x y)
    (hloc : ∀ x y, dist x y ≤ 2*h → c/v ≤ P x y) :
    let k := localAvg μ h
    Average μ k ∧ ∀ x y, k x y + k y x + mix μ k (fun _ => 1) x y ≤
      ((4/a + 4*b/a^2)/c) * P x y := by
  obtain ⟨hk, hsup⟩ := local_average hh (mul_pos ha hv) hl
  refine ⟨hk, fun x y => ?_⟩
  rcases le_total (dist x y) (2*h) with hxy|hxy
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hloc x y hxy) (by positivity))
    apply (add_le_add (add_le_add (hsup _ _) (hsup _ _))
      (local_mix_bound hh (mul_pos ha hv) hl hu x y)).trans_eq
    field_simp
    ring
  · rw [local_zero μ (show h ≤ dist x y by linarith),
      local_zero μ (show h ≤ dist y x by rw [dist_comm]; linarith), local_mix_zero μ hxy,
      zero_add, zero_add]
    exact mul_nonneg (by positivity) (hp _ _).le

end NonAffineSinkhorn.Repair
