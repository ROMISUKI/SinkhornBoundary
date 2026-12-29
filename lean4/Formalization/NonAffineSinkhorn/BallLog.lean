module

public import Formalization.NonAffineSinkhorn.PolynomialMap

/-! Logarithmic layers in the original labels. Replacing the target depth
by its normal linearization needs an error estimate, even for a polynomial map. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Module Metric Filter SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
open Trace

theorem log_lip {m : ℝ → ℝ} (hm : IsProfile m) :
    ∃ c > 0, ∃ D > 0, ∀ x y a : ℝ, 0 ≤ a → a ≤ x → a ≤ y →
      |log (m x) - log (m y)| ≤ D * exp (-c*a) * |x-y| := by
  obtain ⟨c,hc,D,hD,hd⟩ := hm.derivative_decay
  refine ⟨c,hc,D,hD,?_⟩
  intro x y a ha hx hy
  have hs : Ici a ⊆ ray := Ici_subset_Ici.mpr ha
  have hb (z : ℝ) (hz : z ∈ Ici a) : ‖-flux m z‖ ≤ D * exp (-c*a) := by
    rw [norm_neg,Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hc.le))) hD.le)
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (hd z (hs hz))
  exact (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => -flux m z) (fun z hz => (hm.virial z (hs hz)).mono hs) hb hy hx

theorem log_shift {m : ℝ → ℝ} (hm : IsProfile m) :
    ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ t x y h : ℝ, 0 ≤ t → t ≤ x → t ≤ y →
      |x-y| ≤ 2*t^2 → 0 < h →
      |(log (m (x/h)) - log (m (y/h)))/h| ≤ B * exp (-c*(t/h)) := by
  obtain ⟨c,hc,D,hD,hl⟩ := log_lip hm
  refine ⟨c/2,by positivity, D*2*(2/(c/2)^2),by positivity,?_⟩
  intro t x y h ht hx hy he hh
  have h₁ := hl (x/h) (y/h) (t/h) (div_nonneg ht hh.le)
    (div_le_div_of_nonneg_right hx hh.le) (div_le_div_of_nonneg_right hy hh.le)
  rw [← sub_div,abs_div,abs_of_pos hh] at h₁
  rw [abs_div,abs_of_pos hh]
  apply (div_le_div_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he hh.le) (by positivity))) hh.le).trans
  calc
    _ = D*2*exp (-c*(t/h))*(t/h)^2 := by ring
    _ ≤ D*2*exp (-c*(t/h))*(2/(c/2)^2*exp (c/2*(t/h))) :=
      mul_le_mul_of_nonneg_left (Slice.quadratic_exp (half_pos hc) (div_nonneg ht hh.le))
        (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← exp_add,show -c*(t/h) + c/2*(t/h) = -(c/2)*(t/h) by ring]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ideal (b h : ℝ) (x : body E) := log (profile (depth x.val/b/h))
def actual (h : ℝ) (x : body E) := log (profile (depth (T x.val)/h))
def shift (h : ℝ) (x : body E) := actual h x - ideal ((2/3)^2) h x

omit [InnerProductSpace ℝ E] in
theorem ideal_cont {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    Continuous (ideal (E := E) b h) :=
  isProfile_profile.log_cont.comp_continuous
    (((depth_lip.continuous.comp continuous_subtype_val).div_const b).div_const h)
    fun _ => div_nonneg (div_nonneg (depth_nonneg _) hb.le) hh.le

theorem actual_cont {h : ℝ} (hh : 0 < h) : Continuous (actual (E := E) h) :=
  isProfile_profile.log_cont.comp_continuous
    ((depth_lip.continuous.comp (smooth_T.continuous.comp continuous_subtype_val)).div_const h)
    fun _ => div_nonneg (depth_nonneg _) hh.le

theorem depth_difference (x : body E) :
    |depth (T x.val) - depth x.val / (2/3)^2| ≤ 2 * depth x.val ^ 2 := by
  have hx : ‖x.val‖ ≤ 1 := by simpa [body] using x.property
  have h : depth (T x.val) - depth x.val / (2/3)^2 =
      -(depth x.val ^ 2 * (5/8*(2+‖x.val‖))) := by
    rw [depth_T x.property,depth_eq x.property]
    ring
  rw [h,abs_neg,abs_of_nonneg (by positivity),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem shift_decay :
    ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x : body E,
      |shift h x / h| ≤ B * exp (-c*(depth x.val/h)) := by
  obtain ⟨c,hc,B,hB,he⟩ := log_shift isProfile_profile
  refine ⟨c,hc,B,hB,?_⟩
  intro h hh x
  exact he _ _ _ _ (depth_nonneg x.val) (T_depth_lower x)
    (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < (2/3)^2)]
        linarith [depth_nonneg x.val]) (depth_difference x) hh

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
attribute [local instance] Measure.Subtype.measureSpace

def shape (a : Param) := perturb (fun _ => 1) a.val

theorem avg_ideal (a : Param) (b h : ℝ) :
    average E a (ideal b) h = ballLog E profile (shape a) b h := by
  have he : body E =ᵐ[volume] ball (0:E) 1 := by
    have he' := interior_ae_eq_of_null_frontier
      ((convex_closedBall (0:E) 1).addHaar_frontier volume)
    rw [interior_closedBall _ one_ne_zero] at he'
    exact he'.symm
  rw [ballLog,← setIntegral_congr_set he,← integral_subtype (show MeasurableSet (body E) from
    measurableSet_closedBall)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [raw,ideal,depth_eq x.property,shape,perturb,mul_one]

theorem avg_actual (a : Param) {h : ℝ} (hh : 0 < h) :
    average E a actual h = ballLog E profile (shape a) ((2/3)^2) h + average E a shift h := by
  let _ : CompactSpace (body E) := isCompact_iff_compactSpace.mp
    (show IsCompact (body E) from isCompact_closedBall _ _)
  let _ : IsFiniteMeasure (volume : Measure (body E)) :=
    ⟨by rw [Measure.Subtype.volume_univ (show MeasurableSet (body E) from
          measurableSet_closedBall).nullMeasurableSet]
        exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hc := (raw_lip (E := E) a).continuous.comp (continuous_subtype_val (p := (· ∈ body E)))
  have hd := ideal_cont (E := E) (by norm_num : (0:ℝ) < (2/3)^2) hh
  have hi : Integrable (fun x : body E => raw a x.val * ideal ((2/3)^2) h x) :=
    compact_int (hc.mul hd)
  have hj : Integrable (fun x : body E => raw a x.val * shift h x) :=
    compact_int (hc.mul ((actual_cont hh).sub hd))
  rw [← avg_ideal E,average,average,average,← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with x
  unfold shift
  ring

theorem shift_limit :
    Tendsto (fun h : ℝ => (average E wave shift h-average E flat shift h)/h^2)
      (𝓝[>] 0) (𝓝 0) :=
  compare_limit E shift (fun _ hh => (actual_cont hh).sub (ideal_cont (by norm_num) hh)) shift_decay

end NonAffineSinkhorn.Radial
