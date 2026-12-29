module

public import Formalization.NonAffineSinkhorn.KernelCriterion

/-! Eliminate the surface coefficient without knowing its value. The
second, smaller regularization parameter makes the unknown bounded
second remainder negligible, even when that remainder oscillates. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn

theorem cube_right : Tendsto (fun ε : ℝ => ε^3) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.pow 3,
    eventually_mem_nhdsWithin.mono fun _ hx => pow_pos hx 3⟩

theorem eliminate_lead (J : ℝ → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (ε^3 * J ε - J (ε^3)) / ε^5 =
      (J ε - a*ε^(3/2:ℝ))/ε^2 - ε*((J (ε^3)-a*(ε^3)^(3/2:ℝ))/(ε^3)^2) := by
  have hp : (ε^3)^(3/2:ℝ) = ε^3 * ε^(3/2:ℝ) := by
    rw [← Real.rpow_natCast_mul hε.le,← Real.rpow_natCast ε 3,
      ← Real.rpow_add hε]
    norm_num
  rw [hp]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ} {K D : ℝ≥0}

/-- This expression needs neither a boundary integral nor a coupling.
Each occurrence of `kernelBias` uses the prescribed finite round count
at its own scale. -/
def twoScale (U V : Set E) (f g Φ : E → ℝ) (T : E → E) (ε : ℝ) :=
  (ε^3 * kernelBias U V f g Φ T ε - kernelBias U V f g Φ T (ε^3)) / ε^5

section
variable [Nontrivial E] (p : GradientMap U Φ T M c L B)
  (hf : DomainDensity U f) (hg : DomainDensity V g)
  (hd : RegularBoundary U) (he : RegularBoundary V)
  (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
  (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
include p hf hg hd he hl hj hv hp

theorem two_scale_bound :
    ∃ C ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |surfaceRatio U V f g M ε - twoScale U V f g Φ T ε| ≤ C * ε := by
  obtain ⟨A,hA⟩ := isBigO_iff.mp (surface_expansion p hf hg hd he hl hj hv hp).1
  let q := surfaceRatio U V f g M
  let r := kernelRatio U V f g Φ T M
  let H := budget U V L
  have hH : 0 ≤ H := by unfold H budget; positivity
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, |q t| ≤ |A| := by
    filter_upwards [hA,self_mem_nhdsWithin] with t h ht
    have h₂ : 0 < t^2 := pow_pos ht _
    rw [norm_eq_abs,norm_eq_abs,abs_of_pos h₂] at h
    unfold q
    rw [surfaceRatio,abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) h₂.le)
  refine ⟨H+(|A|+H),by positivity,?_⟩
  filter_upwards [cube_right.eventually hq,self_mem_nhdsWithin,
    (eventually_le_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with ε h hε h₁
  have ht : 0 < ε := hε
  have h₂ : |q (ε^3) - r (ε^3)| ≤ H :=
    (kernel_ratio_bound p hf hg hp (pow_pos ht 3)).trans
      (mul_le_of_le_one_right hH (pow_le_one₀ ht.le h₁))
  have hr : |r (ε^3)| ≤ |A| + H := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₂,abs_le.mp h]
  have heq : twoScale U V f g Φ T ε = r ε - ε*r (ε^3) :=
    eliminate_lead (kernelBias U V f g Φ T) (surfaceCoefficient U f M) ht
  rw [heq,show ∀ a b c : ℝ, a-(b-c) = a-b+c by intros; ring,add_mul,mul_comm (|A|+H)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos ht]
  exact add_le_add (kernel_ratio_bound p hf hg hp ht) (mul_le_mul_of_nonneg_left hr ht.le)

/-- The coefficient in this expansion varies with scale. In particular
the cubic bound does not require a constant second-order limit. -/
theorem modulated_expansion :
    (fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      surfaceCoefficient U f M * ε^(3/2:ℝ) - twoScale U V f g Φ T ε * ε^2)
      =O[𝓝[>] (0:ℝ)] (fun ε => ε^3) := by
  obtain ⟨C,_,h⟩ := two_scale_bound p hf hg hd he hl hj hv hp
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε hb hε
  have ht : 0 < ε := hε
  have h₂ := pow_pos ht 2
  rw [surfaceRatio,div_sub' h₂.ne',abs_div,abs_of_pos h₂,div_le_iff₀ h₂] at hb
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos (pow_pos ht 3)]
  rw [mul_comm (twoScale U V f g Φ T ε)]
  exact hb.trans_eq (by ring)

theorem two_scale_error :
    Tendsto (fun ε => surfaceRatio U V f g M ε - twoScale U V f g Φ T ε)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,h⟩ := two_scale_bound p hf hg hd he hl hj hv hp
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by simpa using ht.const_mul C
  exact squeeze_zero_norm' (h.mono fun _ he => by rwa [norm_eq_abs]) hh

theorem two_scale_limit_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] 0)) (b : ℝ) :
    Tendsto (fun i => twoScale U V f g Φ T (u i)) l (𝓝 b) ↔
      Tendsto (fun i => surfaceRatio U V f g M (u i)) l (𝓝 b) := by
  have h := (two_scale_error p hf hg hd he hl hj hv hp).comp hu
  constructor
  · intro ht
    simpa only [comp_def,sub_add_cancel,zero_add] using h.add ht
  intro ht
  simpa only [comp_def,sub_sub_cancel,sub_zero] using ht.sub h

/-- A criterion under exactly the original Lipschitz hypotheses. -/
theorem two_scale_criterion (a b : ℝ) :
    ((fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      a * ε^(3/2:ℝ) - b*ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ↔
      a = surfaceCoefficient U f M ∧ Tendsto (twoScale U V f g Φ T) (𝓝[>] 0) (𝓝 b) := by
  rw [second_remainder_iff]
  have h := two_scale_limit_iff p hf hg hd he hl hj hv hp tendsto_id b
  constructor
  · intro ht
    have ha := leading_of_second_limit (u := id)
      (surface_expansion p hf hg hd he hl hj hv hp).1 tendsto_id ht
    subst a
    exact ⟨rfl,h.mpr ht⟩
  rintro ⟨rfl,ht⟩
  exact h.mp ht

end
end NonAffineSinkhorn
