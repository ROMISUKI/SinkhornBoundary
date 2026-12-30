module

public import Formalization.SinkhornBoundary.SurfaceValue
public import Formalization.SinkhornBoundary.Richardson

/-! ## Theorem 1.2 and the two-scale population estimate of §6.2 -/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E}
  {c B L r : ℝ} {K D : ℝ≥0}

theorem GradientMap.coefficient_identity (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g) (hd : RegularBoundary U)
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    surfaceCoefficient U f M =
      2*C*normalMass U f (wallLength U M) - C*surfaceMass U f - C*surfaceMass V g := by
  have hn := (normal_smooth hf.opened hd).continuousOn
  have hm := ((inverse_continuousOn p.jac_cont (p.positive hf.opened hf.ne)).mono
    frontier_subset_closure).clm_apply hn
  have hc := hf.cont.mono frontier_subset_closure
  have h₁ := surface_integrable hf hd hc
  have h₂ : Integrable (fun x => f x * ‖(M x).inverse (outwardNormal U x)‖) (surfaceMeasure U) :=
    surface_integrable hf hd (hc.mul hm.norm)
  have h₃ : Integrable (fun x => f x * wallLength U M x) (surfaceMeasure U) :=
    surface_integrable hf hd (hc.mul (hn.inner hm).sqrt)
  have he (x : E) : f x * normalDefect (M x) (outwardNormal U x) =
      f x + f x * ‖(M x).inverse (outwardNormal U x)‖ - 2*(f x*wallLength U M x) := by
    rw [normalDefect,wallLength]; ring
  unfold surfaceCoefficient surfaceMass normalMass
  simp_rw [he]
  rw [integral_sub (h₁.fun_add h₂) (h₃.const_mul _),integral_add h₁ h₂,integral_const_mul,
    p.target_surface hf hg hd hv hp]
  ring

variable [Nontrivial E]

theorem GradientMap.surface_estimate (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hd : RegularBoundary U) (he : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    ∃ R ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      |euclideanBias (h^2) (law volume U f) (law volume V g) -
        surfaceCoefficient U f M*h^3| ≤ R*h^4 := by
  obtain ⟨A,hA,ha⟩ := p.cross_surface hf hg hd hl hv hp
  obtain ⟨X,hX,hx⟩ := hf.self_surface hd hl
  obtain ⟨Y,hY,hy⟩ := hg.self_surface he hj
  refine ⟨A+X/2+Y/2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hx,hy] with h hh h₁ h₂ h₃
  rw [domain_center hf hg hh,p.coefficient_identity hf hg hd hv hp,abs_le]
  have mul {a b : ℝ} (hab : a ≤ b) := mul_le_mul_of_nonneg_left hab (sq_nonneg h)
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  obtain ⟨c₁,c₂⟩ := abs_le.mp h₃
  constructor <;> linarith only [mul a₁,mul a₂,mul b₁,mul b₂,mul c₁,mul c₂]

/-- The leading coefficient, its sign and the pointwise cancellation criterion
for the actual debiased transport cost. Only the source is assumed convex. -/
theorem surface_expansion (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hd : RegularBoundary U) (he : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    (fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M*ε^((3:ℝ)/2)) =O[𝓝[>] 0] (fun ε : ℝ => ε^2) ∧
    (∀ x ∈ frontier U, 0 ≤ f x * normalDefect (M x) (outwardNormal U x)) ∧
    surfaceCoefficient U f M ≤ 0 ∧
    (surfaceCoefficient U f M = 0 ↔ ∀ x ∈ frontier U, M x (outwardNormal U x) = outwardNormal U x) := by
  obtain ⟨A,_,ha⟩ := p.surface_estimate hf hg hd he hl hj hv hp
  refine ⟨isBigO_iff.mpr ⟨A,?_⟩,p.surface_cancellation hf hd⟩
  filter_upwards [sqrt_tends_right.eventually ha,self_mem_nhdsWithin] with ε h hε
  have hp' : 0 < ε := hε
  rw [sq_sqrt hp'.le] at h
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε)]
  rw [(epsilon_powers hp'.le).1,(epsilon_powers hp'.le).2.1]
  exact h

def euclideanSinkhorn (ε : ℝ) (μ ν : Measure E) :=
  (euclideanCost ε μ ν).toReal - (euclideanCost ε μ μ).toReal/2 - (euclideanCost ε ν ν).toReal/2

theorem surface_richardson (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hd : RegularBoundary U) (he : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) (hr : 1 < r) :
    let μ := law volume U f
    let ν := law volume V g
    (fun ε => richardson r (3/2) (fun t => euclideanSinkhorn t μ ν) ε -
      (euclideanW2Sq μ ν).toReal) =O[𝓝[>] 0] (fun ε : ℝ => ε^2) := by
  have h := (surface_expansion p hf hg hd he hl hj hv hp).1
  let μ := law volume U f
  let ν := law volume V g
  have h' : (fun ε => euclideanSinkhorn ε μ ν -
      ((euclideanW2Sq μ ν).toReal + surfaceCoefficient U f M*ε^((3:ℝ)/2))) =O[𝓝[>] 0]
        (fun ε : ℝ => ε^(2:ℝ)) := by
    apply h.congr
    · intro ε
      exact sub_sub _ _ _
    intro ε
    norm_num
  simpa only [Real.rpow_two] using Richardson.one_step hr (by norm_num) h'

end SinkhornBoundary
