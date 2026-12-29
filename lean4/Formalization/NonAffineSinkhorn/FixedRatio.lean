module

public import Formalization.NonAffineSinkhorn.TwoScale

/-! A second criterion uses only the two comparable scales ε and 4ε.
Its converse uses boundedness at the origin: a discrepancy that grows
by a factor of two on each smaller scale cannot persist. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary Asymptotics
open scoped Topology NNReal
namespace NonAffineSinkhorn

theorem doubling_iff {q : ℝ → ℝ} {b : ℝ}
    (hb : ∃ C, ∀ᶠ ε : ℝ in 𝓝[>] 0, |q ε| ≤ C) :
    Tendsto (fun ε => 2*q (4*ε) - q ε) (𝓝[>] (0:ℝ)) (𝓝 b) ↔
      Tendsto q (𝓝[>] 0) (𝓝 b) := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hb
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨s,hs,hr⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
      (hC.and (Metric.tendsto_nhds.mp h (δ/2) (half_pos hδ)))
    let S := (fun t => |q t-b|) '' Ioo 0 s
    have hu : BddAbove S := by
      refine ⟨C+|b|,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact (abs_sub _ _).trans (add_le_add_left (hr ht).1 _)
    have hn : S.Nonempty := (nonempty_Ioo.mpr hs).image _
    have hd : sSup S ≤ (sSup S + δ/2)/2 := by
      apply csSup_le hn
      rintro _ ⟨t,ht,rfl⟩
      have hi : t/4 ∈ Ioo (0:ℝ) s := ⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩
      have hk := (hr hi).2
      rw [Real.dist_eq,show 4*(t/4) = t by ring] at hk
      have h₀ : |q (t/4)-b| ≤ sSup S := le_csSup hu ⟨t/4,hi,rfl⟩
      rw [abs_le]
      constructor <;> linarith only [abs_lt.mp hk,abs_le.mp h₀]
    refine (nhdsGT_basis (0:ℝ)).eventually_iff.mpr ⟨s,hs,?_⟩
    intro t ht
    rw [Real.dist_eq]
    exact (le_csSup hu (show |q t-b| ∈ S from ⟨t,ht,rfl⟩)).trans_lt (by linarith)
  intro ht
  have h := ((ht.comp (Richardson.scale_right (by norm_num : (0:ℝ) < 4))).const_mul 2).sub ht
  rwa [show 2*b-b = b by ring] at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g Φ : E → ℝ}
  {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ} {K D : ℝ≥0}

def fixedRatio (U V : Set E) (f g Φ : E → ℝ) (T : E → E) (ε : ℝ) :=
  (kernelBias U V f g Φ T (4*ε) - 8*kernelBias U V f g Φ T ε) / (8*ε^2)

theorem fixed_ratio_eq (U V : Set E) (f g Φ : E → ℝ) (T : E → E)
    (M : E → E →L[ℝ] E) {ε : ℝ} (hε : 0 < ε) :
    fixedRatio U V f g Φ T ε =
      2*kernelRatio U V f g Φ T M (4*ε) - kernelRatio U V f g Φ T M ε := by
  have h₄ : (4:ℝ)^(3/2:ℝ) = 8 := by
    rw [(epsilon_powers (by norm_num : (0:ℝ) ≤ 4)).1,show √(4:ℝ) = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num]
    norm_num
  unfold fixedRatio kernelRatio
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hε.le,h₄]
  field_simp
  ring

theorem fixed_ratio_criterion [Nontrivial E] (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g)
    (hd : RegularBoundary U) (he : RegularBoundary V)
    (hl : LipschitzOnWith K f (closure U)) (hj : LipschitzOnWith D g (closure V))
    (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) (a b : ℝ) :
    ((fun ε => euclideanBias ε (law volume U f) (law volume V g) -
      a * ε^(3/2:ℝ) - b*ε^2) =o[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ↔
      a = surfaceCoefficient U f M ∧ Tendsto (fixedRatio U V f g Φ T) (𝓝[>] 0) (𝓝 b) := by
  let q := kernelRatio U V f g Φ T M
  have hb : ∃ C, ∀ᶠ ε : ℝ in 𝓝[>] 0, |q ε| ≤ C := by
    obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := surfaceRatio_bounded p hf hg hd he hl hj hv hp
    refine ⟨|A|+|B|+1,?_⟩
    have hr := Metric.tendsto_nhds.mp (kernel_ratio_error p hf hg hp) 1 zero_lt_one
    have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, surfaceRatio U V f g M ε ≤ A := hA
    have hl' : ∀ᶠ ε : ℝ in 𝓝[>] 0, B ≤ surfaceRatio U V f g M ε := hB
    filter_upwards [hr,hu,hl'] with ε h h₁ h₂
    rw [Real.dist_eq,sub_zero] at h
    unfold q
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp h,h₁,h₂,le_abs_self A,neg_le_abs B,
      abs_nonneg A,abs_nonneg B]
  have heq : fixedRatio U V f g Φ T =ᶠ[𝓝[>] 0] (fun ε => 2*q (4*ε) - q ε) :=
    eventually_mem_nhdsWithin.mono fun _ hε => fixed_ratio_eq U V f g Φ T M hε
  rw [tendsto_congr' heq,doubling_iff hb,two_scale_criterion p hf hg hd he hl hj hv hp]
  refine and_congr_right fun _ => ?_
  exact (two_scale_limit_iff p hf hg hd he hl hj hv hp tendsto_id b).trans
    (kernel_limit_iff p hf hg hp tendsto_id b).symm

end NonAffineSinkhorn
