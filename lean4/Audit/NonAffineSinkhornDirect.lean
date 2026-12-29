import Formalization.NonAffineSinkhorn

/-!
Checks from the consumer's side of the public import. Use nonnegative
transport integrals and the three numerical scales as written in the
exposition. The last test uses a *single* partition family and a single
non-affine map for both pairs of laws, in every dimension k + 2.
-/
noncomputable section
open MeasureTheory InformationTheory Real Set Filter SinkhornBoundary Asymptotics
open scoped Topology ENNReal NNReal
namespace DirectCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E}
  {c L B : ℝ} {K D : ℝ≥0}

def cost (t : ℝ) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : Coupling μ ν γ),
    (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂γ) + ENNReal.ofReal t * klDiv γ (μ.prod ν)

def bias (μ ν : Measure E) (t : ℝ) :=
  (cost t μ ν).toReal - (cost t μ μ).toReal/2 - (cost t ν ν).toReal/2 -
    (⨅ (γ : Measure (E × E)) (_ : Coupling μ ν γ),
      ∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂γ).toReal

def statistic (J : ℝ → ℝ) (n : ℕ) :=
  let s := 1 / √(√((n : ℝ) + 1))
  (J s - 9 * J (s/4) + 8 * J (s/16)) / (120 * (s/16)^2)

open NonAffineSinkhorn

theorem same_cost (hf : DomainDensity U f) (hg : DomainDensity V g) :
    bias (law volume U f) (law volume V g) =
      fun t => euclideanBias t (law volume U f) (law volume V g) := by
  funext t
  simp only [bias,cost,euclideanBias,(open_cost_eq_lintegral hf hg t).1,
    (open_cost_eq_lintegral hf hf t).1,(open_cost_eq_lintegral hg hg t).1,
    (open_cost_eq_lintegral hf hg t).2,dist_eq_norm]

theorem same_scales (J : ℝ → ℝ) : statistic J = Recovery.comparable J := by
  funext n
  have hs : sample (Recovery.shift n) = sample n / 4 := by
    rw [eq_div_iff (by norm_num : (4:ℝ) ≠ 0),mul_comm,Recovery.shift_sample]
  have ht : sample (Recovery.shift (Recovery.shift n)) = sample n / 16 := by
    linarith only [Recovery.shift_sample (Recovery.shift n),hs]
  rw [Recovery.comparable,ht,hs]
  rfl

variable [Nontrivial E]

theorem smooth (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (p : GradientMap U Φ T M c L B) (ho : T '' U = V)
    (hp : (law volume U f).map T = law volume V g)
    (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ) :
    (fun t => bias (law volume U f) (law volume V g) t -
      surfaceCoefficient U f M * t^(3/2:ℝ) -
      (Hessian.cross U f M - euclideanTerm U f / 2 - euclideanTerm V g / 2)*t^2)
      =o[𝓝[>] (0:ℝ)] (fun t => t^2) := by
  rw [same_cost hf hg]
  exact nonaffine_expansion hf hg hu hv p ho hp hd hΦ

theorem test (p : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hu : RegularBoundary U) (hv : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (ho : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    let μ := law volume U f
    let ν := law volume V g
    (∃ a b, (fun t => bias μ ν t - a*t^(3/2:ℝ) - b*t^2) =o[𝓝[>] (0:ℝ)] (fun t => t^2)) ↔
    ∃ P, Grid.Admissible P U V ∧ CauchySeq (statistic (Grid.sums P μ ν)) := by
  intro μ ν
  have h : bias μ ν = fun t => euclideanBias t μ ν := same_cost hf hg
  rw [h]
  constructor
  · intro he
    obtain ⟨P,hP⟩ := Grid.admissible_exists hf hg
    exact ⟨P,hP,by rw [same_scales]; exact (Grid.cauchy_iff p hf hg ho hp hP hu hv hl hj).mp he⟩
  rintro ⟨P,hP,hc⟩
  rw [same_scales] at hc
  exact (Grid.cauchy_iff p hf hg ho hp hP hu hv hl hj).mpr hc

open Radial in
theorem ball (k : ℕ) :
    let X := EuclideanSpace ℝ (Fin (k+2))
    let Ω := interior (body X)
    let μ := fun a => SinkhornBoundary.law volume Ω (F X a)
    let ν := fun a => SinkhornBoundary.law volume Ω (G X a)
    (¬ ∃ (A : X →L[ℝ] X) (b : X), ∀ x ∈ closure Ω, Radial.T x = A x + b) ∧
    (μ flat).map Radial.T = ν flat ∧ (μ wave).map Radial.T = ν wave ∧
    (fun t => bias (μ flat) (ν flat) t - openLead X flat * t^(3/2:ℝ) - controlB X * t^2)
      =o[𝓝[>] (0:ℝ)] (fun t => t^2) ∧
    (∀ a b, ¬ (fun t => bias (μ wave) (ν wave) t - a*t^(3/2:ℝ) - b*t^2)
      =o[𝓝[>] (0:ℝ)] (fun t => t^2)) ∧
    ∃ P, Grid.Admissible P Ω Ω ∧
      Tendsto (statistic (Grid.sums P (μ flat) (ν flat))) atTop (𝓝 (controlB X)) ∧
      ¬ CauchySeq (statistic (Grid.sums P (μ wave) (ν wave))) := by
  intro X Ω μ ν
  obtain ⟨hΩ,hw,hw',_,_,_,_,_,hpw,hn,_,_,hno⟩ := lipschitz_obstruction X
  have hc : IsCompact (body X) := (unitBody X).compact
  have hv : Convex ℝ (body X) := (unitBody X).convex
  have hi : Ω.Nonempty := ⟨_,(unitBody X).center⟩
  obtain ⟨hm,hn',he⟩ := ambient_push X flat
  obtain ⟨hz,⟨_,hf⟩,⟨_,hg⟩⟩ := density_regular X flat
  have hu := domain_of_closed hc hv hi hf.continuousOn (fun x hx => (hz x hx).1) hm
  have ht := domain_of_closed hc hv hi hg.continuousOn (fun x hx => (hz x hx).2) hn'
  have hp : (μ flat).map Radial.T = ν flat := by
    dsimp only [μ,ν,Ω]
    rw [← open_law hc hv,← open_law hc hv]
    exact he
  obtain ⟨_,_,p⟩ := (polynomial X).gradient_map
  have hΦ : ExtendsPotential Ω phi := ⟨phi,fun _ _ => rfl,fun _ _ => smooth_phi.contDiffAt⟩
  obtain ⟨P,hP⟩ := Grid.admissible_exists hu ht
  refine ⟨hn,hp,hpw,smooth hu ht hΩ hΩ p (open_image X) hp
    (smooth_flat X).1.contDiffOn hΦ,?_,P,hP,?_,?_⟩
  · have h : bias (μ wave) (ν wave) = fun t => euclideanBias t (μ wave) (ν wave) :=
      same_cost hw hw'
    rw [h]
    exact hno
  · rw [same_scales]
    exact Grid.geometric_limit p hu ht (open_image X) hp hP hΩ hΩ
      (smooth_flat X).1.contDiffOn hΦ
  · rw [same_scales]
    exact (wave_finite_sums X hP).1

end DirectCheck

#check DirectCheck.cost
#print axioms DirectCheck.cost
#check DirectCheck.bias
#print axioms DirectCheck.bias
#check DirectCheck.statistic
#print axioms DirectCheck.statistic
#check DirectCheck.same_cost
#print axioms DirectCheck.same_cost
#check DirectCheck.same_scales
#print axioms DirectCheck.same_scales
#check DirectCheck.smooth
#print axioms DirectCheck.smooth
#check DirectCheck.test
#print axioms DirectCheck.test
#check DirectCheck.ball
#print axioms DirectCheck.ball
