module

public import Formalization.SinkhornBoundary.NormalWeight
public import Formalization.SinkhornBoundary.SurfaceLayer
public import Formalization.SinkhornBoundary.HighValue

/-! ## Logarithmic term of the trial value, through the curvature correction -/

@[expose] public section
noncomputable section

open Set MeasureTheory Real
open scoped NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : Set E} {f σ : E → ℝ} {v : ℝ → E → ℝ} {r h : ℝ} {k : ℕ} {L : ℝ≥0}

def wallTrial (U : Set E) (b : closure U → ℝ) (v : ℝ → E → ℝ) (h : ℝ) (x : closure U) :=
  b x * v h x

def surfaceMass (U : Set E) (f : E → ℝ) := ∫ p, f p ∂surfaceMeasure U

def curvatureMass (U : Set E) (f : E → ℝ) :=
  ∫ p, curvature U p * f p ∂surfaceMeasure U

def normalMass (U : Set E) (f σ : E → ℝ) :=
  ∫ p, f p * σ p ∂surfaceMeasure U

theorem wallTrial_log {b : closure U → ℝ} (hb : ∀ x, 0 < b x) (v : ℝ → E → ℝ) (h : ℝ) :
    logValue U f (wallTrial U b v h) b = 2*(∫ x in U, f x*log (v h x)) := by
  rw [logValue,← domain_integral U (fun x => f x*log (v h x))]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [wallTrial,mul_div_cancel_left₀ _ (hb x).ne']

namespace NormalLayer

variable (l : NormalLayer U σ r v) (q : Tube U k r) (hf : DomainDensity U f)
include l q hf

theorem trial_log_bound {n : ℕ} {W : ℝ → E → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hW : ∀ h, 0 < h → Integrable (W h) (surfaceMeasure U))
    (ha : ∀ h, 0 < h → ∀ p ∈ frontier U,
      |(∫ t, normalWeight U f p t * log (profile (t/(h*σ p))) ∂dx r) - W h p| ≤ D*h^n) :
    ∃ A ≥ 0, ∀ h, 0 < h →
      |(∫ x in U, f x*log (v h x)) - (∫ p, W h p ∂surfaceMeasure U)| ≤ A*h^n := by
  obtain ⟨B,hB⟩ := hf.bounded.isCompact_closure.exists_bound_of_continuousOn hf.cont
  obtain ⟨p,hp⟩ := q.ne
  have hB₀ := (norm_nonneg _).trans (hB p hp.1)
  obtain ⟨M,hM,hm⟩ := l.log_tail q.pos n
  refine ⟨D*(surfaceMeasure U).real univ+B*M*volume.real (U \ collar U r),
    by positivity,fun h hh => ?_⟩
  have hc : ContinuousOn (fun x => f x*log (v h x)) (closure U) :=
    hf.cont.mul ((l.cont h hh).log (fun x => (l.pos hh x).ne')).continuousOn
  have h₁ (p) (hp : p ∈ frontier U) :
      |(∫ t in Icc 0 r, tubeJacobian U (t,p) * (f (normalRay U (t,p)) *
        log (v h (normalRay U (t,p))))) - W h p| ≤ D*h^n := by
    refine le_trans (le_of_eq ?_) (ha h hh p hp)
    congr 2
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [l.along q hh hp ht,normalWeight,mul_assoc]
  have h₂ (x) (hx : x ∈ U \ collar U r) : |f x*log (v h x)| ≤ B*M*h^n := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hB x (subset_closure hx.1)) (hm _ hh x hx.2) (abs_nonneg _) hB₀
  exact (q.estimate hf.bounded hc (hW h hh) h₁ h₂).trans_eq (by ring)

theorem log_first (hl : LipschitzOnWith L f (closure U)) :
    ∃ A ≥ 0, ∀ h, 0 < h →
      |(∫ x in U, f x*log (v h x)) - h*C*normalMass U f σ| ≤ A*h^2 := by
  obtain ⟨D,hD,hd⟩ := q.weight_first hf.bounded hl
  obtain ⟨S,hS⟩ := q.compact.bddAbove_image l.scale
  let M := absoluteRayMoment (fun s => log (profile s)) 1
  have hM : 0 ≤ M := absoluteRayMoment_nn _ _
  let W := fun (h : ℝ) (p : E) => h*C*(f p*σ p)
  have hi (h : ℝ) (_ : 0 < h) : Integrable (W h) (surfaceMeasure U) :=
    (surface_integrable hf q.regular ((hf.cont.mono frontier_subset_closure).mul l.scale)).const_mul _
  have he (h : ℝ) (hh : 0 < h) (p) (hp : p ∈ frontier U) :
      |(∫ t, normalWeight U f p t * log (profile (t/(h*σ p))) ∂dx r) - W h p| ≤
        D*M*S^2*h^2 := by
    have hs := l.positive _ hp
    have hh' := normal_log_moments q.pos (mul_pos hh hs) (q.weight_cont hf.cont hp) 1 (hd p hp)
    rw [mul_zero,add_zero,show h*σ p*C*f p = W h p by unfold W; ring] at hh'
    apply hh'.trans
    rw [show (1:ℕ)+1 = 2 from rfl,mul_pow,show D*M*S^2*h^2 = D*M*(h^2*S^2) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le (hS (mem_image_of_mem _ hp)) 2) (sq_nonneg _)) (mul_nonneg hD hM)
  obtain ⟨A,hA,H⟩ := l.trial_log_bound q hf (by positivity) hi he
  refine ⟨A,hA,fun h hh => ?_⟩
  rw [normalMass,← integral_const_mul]
  exact H h hh

end NormalLayer

theorem Tube.log_second (q : Tube U k r) (hf : DomainDensity U f)
    (h₂ : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) :
    ∃ A ≥ 0, ∀ h, 0 < h →
      |(∫ x in U, f x*log (profile (depth U x/h))) -
        (h*C*surfaceMass U f + h^2*C₁*(surfaceMass U (inwardDerivative U f) - curvatureMass U f))| ≤
        A*h^3 := by
  obtain ⟨D,hD,hd⟩ := q.weight_second hf.bounded h₂
  let M := absoluteRayMoment (fun s => log (profile s)) 2
  have hM : 0 ≤ M := absoluteRayMoment_nn _ _
  let W := fun (h : ℝ) (p : E) => h*C*f p + h^2*C₁*weightSlope U f p
  have h₁ := surface_integrable hf q.regular (hf.cont.mono frontier_subset_closure)
  have h₃ := surface_integrable hf q.regular (q.slope_cont h₂)
  have hi (h : ℝ) (_ : 0 < h) : Integrable (W h) (surfaceMeasure U) :=
    (h₁.const_mul _).add (h₃.const_mul _)
  have he (h : ℝ) (hh : 0 < h) (p) (hp : p ∈ frontier U) :
      |(∫ t, normalWeight U f p t * log (profile (t/(h*1))) ∂dx r) - W h p| ≤ D*M*h^3 := by
    rw [mul_one]
    exact normal_log_moments q.pos hh (q.weight_cont hf.cont hp) 2 (hd p hp)
  obtain ⟨A,hA,H⟩ := (selfLayer_spec U r).trial_log_bound q hf (by positivity) hi he
  have hk := surface_integrable hf q.regular
    ((curvature_cont q.opened q.regular).mul (hf.cont.mono frontier_subset_closure))
  have hl : Integrable (inwardDerivative U f) (surfaceMeasure U) := by
    have hu : inwardDerivative U f = weightSlope U f + curvature U * f := by
      ext x
      simp [weightSlope]
    rw [hu]; exact h₃.add hk
  refine ⟨A,hA,fun h hh => ?_⟩
  have ht := H h hh
  unfold W selfLayer at ht
  rw [integral_add (h₁.const_mul _) (h₃.const_mul _),integral_const_mul,integral_const_mul,
    show (∫ p, weightSlope U f p ∂surfaceMeasure U) =
      surfaceMass U (inwardDerivative U f) - curvatureMass U f from integral_sub hl hk] at ht
  exact ht

end SinkhornBoundary
