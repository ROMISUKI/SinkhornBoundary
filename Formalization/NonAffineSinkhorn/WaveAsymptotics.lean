module

public import Formalization.NonAffineSinkhorn.PhaseDrift
public import Formalization.NonAffineSinkhorn.WaveDomain
public import Formalization.NonAffineSinkhorn.Expansion

/-! Sharpness at the Lipschitz threshold. Identify the oscillating part of
the actual bias at all scales and its full interval of subsequential limits. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric SinkhornBoundary Asymptotics
open scoped Topology
namespace NonAffineSinkhorn.Radial
open Trace
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def openBias (a : Param) (ε : ℝ) := euclideanBias ε
  (SinkhornBoundary.law volume (interior (body E)) (F E a))
  (SinkhornBoundary.law volume (interior (body E)) (G E a))

def openLead (a : Param) :=
  surfaceCoefficient (interior (body E)) (F E a) (fderiv ℝ T)

def ratio (a : Param) (ε : ℝ) := (openBias E a ε - openLead E a * ε^(3/2:ℝ))/ε^2

def controlB := secondCoefficient (interior (body E)) (interior (body E))
  (F E flat) (G E flat) (fderiv ℝ T)

def centre := (fixedPart E + Z E flat * controlB E)/Z E wave
def amplitude := oscillation E / Z E wave

theorem openBias_eq (a : Param) {ε : ℝ} (hε : 0 < ε) :
    openBias E a ε = bias E a ε := by
  have hc := (unitBody E).compact
  have hv := (unitBody E).convex
  have he (f : E → ℝ) : SinkhornBoundary.law volume (interior (body E)) f = law E f :=
    (open_law hc hv _).symm
  have ht (f : E → ℝ) : Carried (law E f) := by
    refine ⟨body E,hc,?_⟩
    rw [← he,SinkhornBoundary.law]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hx => interior_subset hx)
  obtain ⟨h₁,h₂,_⟩ := ambient_push E a
  rw [openBias,he,he,← bias_eq_euclidean,extended_eq (ht _) (ht _) hε,ambient_bias]

theorem common_surface : Z E wave * openLead E wave = Z E flat * openLead E flat := by
  have hz (x : E) (hx : x ∈ frontier (interior (body E))) (a : Param) :
      Z E a * F E a x = 1 := by
    have h : ‖x‖ = 1 := by
      rw [body,interior_closedBall _ one_ne_zero,frontier_ball _ one_ne_zero] at hx
      exact mem_sphere_zero_iff_norm.mp hx
    have hi : x ∈ body E := by simp [body,h]
    have he : F E a x = raw a x/Z E a := f_eq E a ⟨x,hi⟩
    rw [he,mul_div_cancel₀ _ (Z_pos E a).ne']
    simp [raw,depth_eq hi,h,osc]
  unfold openLead surfaceCoefficient
  rw [mul_left_comm,mul_left_comm (Z E flat)]
  congr 1
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [surface_ae _] with x hx
  rw [← mul_assoc,← mul_assoc,hz x hx,hz x hx]

variable [Nontrivial E]

theorem control_limit :
    Tendsto (ratio E flat) (𝓝[>] 0) (𝓝 (controlB E)) := by
  have hc : IsCompact (body E) := (unitBody E).compact
  have hv : Convex ℝ (body E) := (unitBody E).convex
  have hi : (interior (body E)).Nonempty := ⟨_,(unitBody E).center⟩
  obtain ⟨hm,hn,ht⟩ := ambient_push E flat
  obtain ⟨h,⟨_,hf⟩,⟨_,hg⟩⟩ := density_regular E flat
  have hu := domain_of_closed hc hv hi hf.continuousOn (fun x hx => (h x hx).1) hm
  have hw := domain_of_closed hc hv hi hg.continuousOn (fun x hx => (h x hx).2) hn
  have hr : RegularBoundary (interior (body E)) := (unitBody E).boundary_reg
  obtain ⟨_,_,p⟩ := (polynomial E).gradient_map
  apply second_order_limit hu hw hr hr p (open_image E) _ (smooth_flat E).1.contDiffOn
    ⟨phi,fun _ _ => rfl,fun _ _ => smooth_phi.contDiffAt⟩
  rw [← open_law hc hv,← open_law hc hv]
  exact ht

theorem amplitude_pos : 0 < amplitude E := div_pos (oscillation_pos E) (Z_pos E _)

omit [Nontrivial E] in
theorem ratio_difference {ε : ℝ} (hε : 0 < ε) :
    Z E wave * ratio E wave ε - Z E flat * ratio E flat ε = contrast E (√ε) := by
  rw [ratio,ratio,openBias_eq E wave hε,openBias_eq E flat hε,contrast,
    show √ε ^ 4 = ε ^ 2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt hε.le],
    sq_sqrt hε.le,← mul_div_assoc,← mul_div_assoc,← sub_div,mul_sub,mul_sub,
    ← mul_assoc,← mul_assoc,common_surface]
  ring

/-- A complete modulated asymptotic for the specified pair of laws. -/
theorem wave_drift :
    Tendsto (fun ε => ratio E wave ε + amplitude E * phase (√ε))
      (𝓝[>] 0) (𝓝 (centre E)) := by
  have ht := (((contrast_drift E).comp sqrt_tends_right).add
    ((control_limit E).const_mul (Z E flat))).div_const (Z E wave)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz := Z_pos E wave
  rw [comp_apply,← ratio_difference E hε,amplitude]
  field_simp
  ring

theorem wave_bound :
    (fun ε => openBias E wave ε - openLead E wave * ε^(3/2:ℝ))
      =O[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  refine isBigO_iff.mpr ⟨|centre E| + 1 + amplitude E,?_⟩
  have ha := amplitude_pos E
  filter_upwards [self_mem_nhdsWithin,(wave_drift E).eventually
    (Metric.ball_mem_nhds _ zero_lt_one)] with ε hε he
  rw [Real.dist_eq] at he
  have hb : |amplitude E * phase (√ε)| ≤ amplitude E := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (phase_bound _)
  have hs : 0 < ε^2 := pow_pos hε 2
  rw [norm_eq_abs,norm_eq_abs,← div_le_iff₀ (abs_pos.mpr hs.ne'),← abs_div]
  change |ratio E wave ε| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_lt.mp he).1,(abs_lt.mp he).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,le_abs_self (centre E),neg_le_abs (centre E)]

theorem wave_phase (θ : ℝ) :
    Tendsto (fun n => ratio E wave (step θ n ^ 2)) atTop
      (𝓝 (centre E - amplitude E * sin θ)) := by
  have hs : Tendsto (fun n => step θ n ^ 2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,.of_forall fun n => pow_pos (exp_pos _) 2⟩
    simpa using ((step_zero θ).mono_right nhdsWithin_le_nhds).pow 2
  have h := ((wave_drift E).comp hs).sub ((phase_limit θ one_pos).const_mul (amplitude E))
  apply h.congr
  intro n
  rw [comp_apply,sqrt_sq (show 0 ≤ step θ n from (exp_pos _).le),mul_one,add_sub_cancel_right]

/-- Every point of the interval occurs, and these are all finite subsequential limits. -/
theorem wave_cluster (b : ℝ) :
    (∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) ∧ Tendsto (fun n => ratio E wave (u n)) atTop (𝓝 b)) ↔
      b ∈ Icc (centre E - amplitude E) (centre E + amplitude E) := by
  have ha := amplitude_pos E
  constructor
  · rintro ⟨u,hu,hb⟩
    have he := (((wave_drift E).comp hu).sub hb).abs
    have hl : |centre E - b| ≤ amplitude E := by
      apply le_of_tendsto he
      filter_upwards with n
      rw [comp_apply,add_sub_cancel_left,abs_mul,abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (phase_bound _)
    constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2]
  intro hb
  have hz : (centre E - b) / amplitude E ∈ Icc (-1:ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ ha]; linarith [hb.2]
    rw [div_le_iff₀ ha]; linarith [hb.1]
  obtain ⟨θ,_,he⟩ := surjOn_sin hz
  have hw := wave_phase E θ
  rw [he,mul_div_cancel₀ _ ha.ne',sub_sub_cancel] at hw
  refine ⟨fun n => step θ n ^ 2,?_,hw⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,.of_forall fun n => pow_pos (exp_pos _) 2⟩
  simpa using ((step_zero θ).mono_right nhdsWithin_le_nhds).pow 2

end NonAffineSinkhorn.Radial
