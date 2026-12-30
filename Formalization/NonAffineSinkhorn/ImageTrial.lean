module

public import Formalization.NonAffineSinkhorn.ImageControl

/-! The trial density for the target self term, its unweighted row,
and the exact change of variables to the translated image. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice Local Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient) {h : ℝ}

def target : X.U → E := P.T ∘ Subtype.val
def weightY : X.U → ℝ := P.Q ∘ Subtype.val
def gY (x : X.U) := P.Q x ^ 2
def profileY (h : ℝ) (x : X.U) := profile (P.depth x/h)
def trialY (h : ℝ) := trialP P.target P.target P.gY P.gY (P.profileY h)
  (h^2) (log (scale E h))
def flatY (h : ℝ) (z : X.U × X.U) := P.trialY h z * P.weightY z.1 / P.weightY z.2

theorem target_cont : Continuous P.target := P.smooth.continuous.comp continuous_subtype_val
theorem weight_cont : Continuous P.weightY := P.Q_cont.comp continuous_subtype_val
theorem log_gY : Continuous (fun x => log (P.gY x)) :=
  (P.weight_cont.pow 2).log (fun x => (pow_pos (P.Q_pos x) 2).ne')
theorem profile_cont (hh : 0 < h) : Continuous (P.profileY h) :=
  isProfile_profile.cont.comp_continuous ((P.depth_cont.comp continuous_subtype_val).div_const _)
    fun _ => div_nonneg (P.depth_nonneg _) hh.le
theorem profile_pos (hh : 0 < h) (x : X.U) : 0 < P.profileY h x :=
  isProfile_profile.pos _ (div_nonneg (P.depth_nonneg _) hh.le)
theorem trial_cont (hh : 0 < h) : Continuous (P.trialY h) := by
  have hg := P.log_gY
  have ha : Continuous (amplitude P.gY P.gY (P.profileY h) (log (scale E h))) :=
    (((P.profile_cont hh).log (fun x => (P.profile_pos hh x).ne')).sub
      ((hg.add hg).div_const 4)).sub continuous_const
  have := P.target_cont
  unfold trialY trialP logSym symCost
  fun_prop

theorem flat_cont (hh : 0 < h) : Continuous (P.flatY h) :=
  ((P.trial_cont hh).mul (P.weight_cont.comp continuous_fst)).div
    (P.weight_cont.comp continuous_snd) fun _ => (P.Q_pos _).ne'

theorem trial_pos (h : ℝ) (z : X.U × X.U) : 0 < P.trialY h z := exp_pos _

theorem trial_eq (hh : 0 < h) (x y : X.U) :
    P.trialY h (x,y) = P.profileY h x * P.profileY h y /
      (P.Q x * P.Q y * scale E h) * exp (-‖P.chart x y‖^2/h^2) := by
  have hx := P.Q_pos x
  have hy := P.Q_pos y
  have hs := scale_pos E hh
  have hv := P.profile_pos hh x
  have hv' := P.profile_pos hh y
  have he : symCost P.target P.target (x,y) = ‖P.chart x y‖^2 := by
    rw [symCost,real_inner_self_eq_norm_sq,norm_sub_rev]
    rfl
  rw [trialY,trialP,logSym,he,amplitude,amplitude,gY,gY,log_pow,log_pow,
    ← exp_log (div_pos (mul_pos hv hv') (mul_pos (mul_pos hx hy) hs)),
    ← exp_add,log_div (by positivity) (by positivity),log_mul hv.ne' hv'.ne',
    log_mul (by positivity) hs.ne',log_mul hx.ne' hy.ne']
  congr 1
  push_cast
  ring

theorem densityY (x : X.U) : X.f x = P.jacobian x * P.Q x ^ 2 := by
  rw [← P.density_eq x,P.Q_sq]
  exact (P.model.jac_density x).symm

theorem nearY : ∃ a > 0, ∀ h : ℝ, 0 < h → ∀ x y : X.U, dist x y ≤ 2*h →
    a/h^(finrank ℝ E) ≤ P.trialY h (x,y) := by
  obtain ⟨A,hA,_,_,ha⟩ := isProfile_profile.bounds
  obtain ⟨D,hD⟩ := X.compact.exists_bound_of_continuousOn P.Q_cont.continuousOn
  obtain ⟨K,hK⟩ := P.smooth.contDiffOn.exists_lipschitzOnWith (by norm_num) X.convex X.compact
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  let B := |D|+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A^2/(B^2*Gaussian.mass E)*exp (-((K:ℝ)*2)^2),by positivity,?_⟩
  intro h hh x y hxy
  have hi (z : X.U) : A ≤ P.profileY h z := (ha _ (div_nonneg (P.depth_nonneg _) hh.le)).1
  have hw (z : X.U) : P.Q z ≤ B := (le_abs_self _).trans ((hD _ z.property).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have he : ‖P.chart x y‖ ≤ K*(2*h) := by
    rw [chart,← dist_eq_norm,dist_comm]
    exact (hK.dist_le_mul _ x.property _ y.property).trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
  have hp : -((K:ℝ)*2)^2 ≤ -‖P.chart x y‖^2/h^2 := by
    rw [le_div_iff₀ (by positivity : 0 < h^2)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]
  rw [P.trial_eq hh,mul_div_right_comm,div_div]
  have h₁ := P.Q_pos x
  have h₂ := P.Q_pos y
  have h₃ := scale_pos E hh
  have hvx := P.profile_pos hh x
  have hvy := P.profile_pos hh y
  refine mul_le_mul ?_ (exp_le_exp.mpr hp) (exp_pos _).le (by positivity)
  rw [sq,sq]
  apply div_le_div₀ (by positivity) (mul_le_mul (hi x) (hi y) hA.le hvx.le) (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hw x) (hw y) h₂.le hB.le) h₃.le).trans_eq
  unfold scale
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem prob_int (F : X.U → ℝ) : (∫ x, F x ∂X.prob) = ∫ x : X.U, X.f x * F x :=
  weighted_integral (show Continuous (fun x : X.U => X.f x) from
    X.density.continuousOn.domRestrict).measurable (fun z => (X.positive _ z.property).le) _

theorem flat_row (hh : 0 < h) (x : X.U) :
    (∫ y, P.flatY h (x,y) ∂X.prob) =
      P.profileY h x / scale E h * ∫ z in P.chart x '' X.U,
        profile (P.depth (invFunOn (P.chart x) X.U z)/h) * exp (-‖z‖^2/h^2) := by
  have df : ∀ y ∈ X.U, HasFDerivWithinAt (P.chart x) (fderiv ℝ P.T y) X.U y :=
    fun y _ => (P.chart_deriv x y).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume X.compact.measurableSet df
    (P.chart_inj x),← integral_subtype X.compact.measurableSet,← integral_const_mul,prob_int]
  apply integral_congr_ae
  filter_upwards with y
  rw [(P.chart_inj x).leftInvOn_invFunOn y.property,smul_eq_mul,flatY,P.trial_eq hh,P.densityY]
  have hx := P.Q_pos x
  have hy := P.Q_pos y
  have hs := scale_pos E hh
  simp only [profileY,jacobian,weightY,comp_apply]
  field_simp

theorem flat_deficit (hh : 0 < h) (x : X.U) :
    residual X.prob (P.flatY h) x =
      deficit profile (P.region x h) (P.height x h) (P.depth x/h) := by
  rw [residual,P.flat_row hh,deficit,div_mul_eq_mul_div,scale,← div_div,
    mul_div_assoc,scaled_integral (X.compact.image (P.chart_cont x)).measurableSet 0 _ hh]
  congr 3
  apply integral_congr_ae
  filter_upwards with r
  rw [zero_add]
  by_cases hr : r ∈ P.region x h
  · rw [indicator_of_mem (show h • r ∈ P.chart x '' X.U from hr),indicator_of_mem hr,
      height,indicator_of_mem hr,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_pow,neg_div,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]
    rfl
  rw [indicator_of_notMem (show h • r ∉ P.chart x '' X.U from hr),indicator_of_notMem hr,zero_mul]

variable [IsProbabilityMeasure X.prob]

theorem averagesY : ∃ D > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    Repair.Average X.prob (Repair.localAvg X.prob h) ∧
    domination X.prob (Repair.localAvg X.prob h) (P.trialY h) D := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  have : IsProbabilityMeasure (weighted volume (fun x : X.U => X.f x)) := ‹IsProbabilityMeasure X.prob›
  obtain ⟨a,ha,b,hb,hv⟩ := Repair.ball_density X.compact X.convex
    (show Continuous (fun x : X.U => X.f x) from X.density.continuousOn.domRestrict)
    (fun x => X.positive _ x.property)
  obtain ⟨c,hc,hl⟩ := P.nearY
  refine ⟨(4/a+4*b/a^2)/c,by positivity,fun h hh hh' => ?_⟩
  exact Repair.local_control (μ := X.prob) (P := curry (P.trialY h)) hh ha hb hc (pow_pos hh _)
    (hv h hh hh').1 (hv h hh hh').2 (fun _ _ => P.trial_pos h _) (hl h hh)

theorem flat_decay [Nontrivial E] :
    ∃ c > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x : X.U,
      |residual X.prob (P.flatY h) x/h| ≤ B*exp (-c*(P.depth x/h)) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨K,hK,L,hL,hc⟩ := P.controlled
  obtain ⟨c,hc',B,hB,he⟩ := deficit_bound E isProfile_profile hK hL
  refine ⟨c,hc',B,hB,?_⟩
  intro h hh
  let S := {x : X.U | x.val ∈ interior X.U}
  have hu (x : X.U) : x ∈ closure S := by
    rw [closure_subtype]
    apply closure_mono (show interior X.U ⊆ Subtype.val '' S from fun y hy =>
      ⟨⟨y,interior_subset hy⟩,hy,rfl⟩)
    rw [X.convex.closure_interior_eq_closure_of_nonempty_interior ⟨_,X.center⟩]
    exact subset_closure x.property
  have hi := ((residual_cont X.prob (P.flat_cont hh)).div_const h).abs
  have hj : Continuous (fun x : X.U => B*exp (-c*(P.depth x/h))) := by
    have := P.depth_cont
    fun_prop
  refine fun x => closure_minimal (s := S) ?_ (isClosed_le hi hj) (hu x)
  intro y hy
  change |residual X.prob (P.flatY h) y/h| ≤ _
  rw [P.flat_deficit hh]
  exact he (div_nonneg (P.depth_nonneg _) hh.le) hh (P.region_meas _ _) (P.height_meas _ _)
    (hc _ hy h hh)

end NonAffineSinkhorn.Body.Gradient
