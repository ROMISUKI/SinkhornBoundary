module

public import Formalization.NonAffineSinkhorn.RoundCount
public import Formalization.NonAffineSinkhorn.Cluster

/-! A formula by finitely many exact kernel integrals at each scale.
The two self terms use Euclidean distances. The cross term is pulled
back to the source and uses the directed Bregman cost, without the
unregularized offset. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric SinkhornBoundary Asymptotics
open scoped Topology ENNReal NNReal
namespace NonAffineSinkhorn
open Iteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B ε : ℝ}

def kernelBias (U V : Set E) (f g Φ : E → ℝ) (T : E → E) (ε : ℝ) :=
  let n := rounds ε
  estimate (liftedLaw U f) (directed U Φ T) ε n -
    estimate (liftedLaw U f) squaredDist ε n / 2 -
    estimate (liftedLaw V g) squaredDist ε n / 2

def kernelRatio (U V : Set E) (f g Φ : E → ℝ) (T : E → E) (M : E → E →L[ℝ] E) (ε : ℝ) :=
  (kernelBias U V f g Φ T ε - surfaceCoefficient U f M * ε^(3/2:ℝ)) / ε^2

def budget (U V : Set E) (L : ℝ) :=
  16*(L*diam (closure U)^2)^2 + 8*(diam (closure U)^2)^2 + 8*(diam (closure V)^2)^2

theorem self_error (hf : DomainDensity U f) (hε : 0 < ε) :
    let d := (euclideanCost ε (law volume U f) (law volume U f)).toReal -
      estimate (liftedLaw U f) squaredDist ε (rounds ε)
    0 ≤ d ∧ d ≤ 16*(diam (closure U)^2)^2*ε^3 := by
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  let := hf.prob
  dsimp only
  rw [hf.self_pull.2]
  apply error_at_rounds _ (by fun_prop) (fun _ => sq_nonneg _)
    (sq_nonneg _) _ hε
  intro z
  exact pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hf.bounded.isCompact_closure.isBounded
    z.1.property z.2.property) _

section
variable (p : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hp : (law volume U f).map T = law volume V g)
include p hf hp

theorem cross_error (hε : 0 < ε) :
    let μ := law volume U f
    let ν := law volume V g
    let d := (euclideanCost ε μ ν).toReal - (euclideanW2Sq μ ν).toReal -
      estimate (liftedLaw U f) (directed U Φ T) ε (rounds ε)
    0 ≤ d ∧ d ≤ 16*(L*diam (closure U)^2)^2*ε^3 := by
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  let := hf.prob
  obtain ⟨hw,he⟩ := p.reduction hf hp
  have hfin : euclideanW2Sq (law volume U f) (law volume V g) ≠ ∞ := hw ▸ ENNReal.ofReal_ne_top
  dsimp only
  rw [he,ENNReal.toReal_add hfin (cost_finite _ _ _),add_sub_cancel_left]
  apply error_at_rounds _ p.cubic.cont p.cubic.nonneg (mul_nonneg p.lpos.le (sq_nonneg _)) _ hε
  intro z
  exact (p.cubic.upper z.1 z.2).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hf.bounded.isCompact_closure.isBounded
      z.1.property z.2.property) _) p.lpos.le)

include hg

/-- This bound holds for every positive ε. The finite formula uses no
transport infimum, optimizing potentials, or derivative of either density. -/
theorem kernel_error (hε : 0 < ε) :
    |euclideanBias ε (law volume U f) (law volume V g) - kernelBias U V f g Φ T ε| ≤
      budget U V L * ε^3 := by
  obtain ⟨h₁,h₂⟩ := cross_error p hf hp hε
  obtain ⟨h₃,h₄⟩ := self_error hf hε
  obtain ⟨h₅,h₆⟩ := self_error hg hε
  unfold euclideanBias kernelBias budget
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem kernel_ratio_bound (hε : 0 < ε) :
    |surfaceRatio U V f g M ε - kernelRatio U V f g Φ T M ε| ≤ budget U V L * ε := by
  unfold surfaceRatio kernelRatio
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (pow_pos hε 2),
    div_le_iff₀ (pow_pos hε 2)]
  linarith only [kernel_error p hf hg hp hε]

theorem kernel_ratio_error :
    Tendsto (fun ε => surfaceRatio U V f g M ε - kernelRatio U V f g Φ T M ε)
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => budget U V L * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).const_mul
      (budget U V L)
  have hl := h.neg
  rw [neg_zero] at hl
  apply hl.squeeze' h
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (abs_le.mp (kernel_ratio_bound p hf hg hp he)).1
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (abs_le.mp (kernel_ratio_bound p hf hg hp he)).2

theorem kernel_limit_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) (b : ℝ) :
    Tendsto (fun i => kernelRatio U V f g Φ T M (u i)) l (𝓝 b) ↔
      Tendsto (fun i => surfaceRatio U V f g M (u i)) l (𝓝 b) := by
  have h := (kernel_ratio_error p hf hg hp).comp hu
  constructor
  · intro ht
    simpa only [comp_def,sub_add_cancel,zero_add] using h.add ht
  intro ht
  simpa only [comp_def,sub_sub_cancel,sub_zero] using ht.sub h

theorem kernel_criterion (b : ℝ) :
    ((fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ) - b*ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ↔
      Tendsto (kernelRatio U V f g Φ T M) (𝓝[>] 0) (𝓝 b) := by
  rw [second_remainder_iff]
  exact (kernel_limit_iff p hf hg hp tendsto_id b).symm

theorem smooth_kernel_limit [Nontrivial E] (hu : RegularBoundary U) (hv : RegularBoundary V)
    (ho : T '' U = V) (hd : ContDiffOn ℝ 1 f (closure U)) (hΦ : ExtendsPotential U Φ) :
    Tendsto (kernelRatio U V f g Φ T M) (𝓝[>] 0) (𝓝 (secondCoefficient U V f g M)) :=
  (kernel_criterion p hf hg hp _).mp (nonaffine_expansion hf hg hu hv p ho hp hd hΦ)

end
end NonAffineSinkhorn
