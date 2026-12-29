module

public import Formalization.SinkhornBoundary.Cross
public import Formalization.SinkhornBoundary.Coefficients

/-! ## The two-term expansion and sign for positive C² interval densities -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped Topology

namespace SinkhornBoundary

variable {L R : ℝ} {f g : ℝ → ℝ} {X Y : ℝ ≃o ℝ}

theorem sqrt_tends_right : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sqrt_pos.mpr hx

theorem epsilon_powers {ε : ℝ} (he : 0 ≤ ε) :
    ε^((3:ℝ)/2) = (√ε)^3 ∧ ε^2 = (√ε)^4 ∧ ε^((5:ℝ)/2) = (√ε)^5 := by
  rw [rpow_div_two_eq_sqrt _ he,rpow_div_two_eq_sqrt _ he]
  norm_num
  rw [show (√ε)^4 = ((√ε)^2)^2 by ring, sq_sqrt he]

namespace Quantile

variable (q : Quantile L f X) (r : Quantile R g Y)
include q r

theorem interval_estimate :
    ∃ K ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ a b : ℝ,
      |intervalBias (h^2) L R f g a b -
        (-C * endpointA (traceDensity f X) (traceDensity g Y) * h^3 +
          coefficientB (traceDensity f X) (traceDensity g Y)*h^4)| ≤ K*h^5 := by
  obtain ⟨M,ρ,p,Z,c⟩ := common_exists q r
  obtain ⟨K₁,h₁,u₁⟩ := self_estimate q.length q.density q.smooth
  obtain ⟨K₂,h₂,u₂⟩ := self_estimate r.length r.density r.smooth
  obtain ⟨K₃,h₃,u₃⟩ := self_estimate c.quant.length c.quant.density c.quant.smooth
  obtain ⟨K₄,h₄,u₄⟩ := skew_estimate (c.aligned q r 0 0) c.quant.density c.quant.smooth c.smooth
  refine ⟨K₁/2+K₂/2+K₃+K₄,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min q.length zero_lt_one),
    Ioc_mem_nhdsGT (lt_min r.length zero_lt_one),Ioc_mem_nhdsGT
      (lt_min c.quant.length zero_lt_one)] with h hf hg hm
  intro a b
  have hh := hf.1
  have ht₁ := abs_le.mp (u₁ h hh hf.2)
  have ht₂ := abs_le.mp (u₂ h hh hg.2)
  have ht₃ := abs_le.mp (u₃ h hh hm.2)
  have ht₄ := abs_le.mp (u₄ h hh hm.2)
  have he := (c.endpoints q r).1
  rw [bias_center q.density r.density hh,show crossCost h L R f g a b =
    skewGap M h ρ p + selfCost h M ρ by linarith only [c.gap q r a b h],
    c.second q r]
  have hj : endpointA (traceDensity f X) (traceDensity g Y) =
      -(2*endpointSum M ρ - endpointSum L f - endpointSum R g) := by linarith only [he]
  rw [hj,abs_le]
  have mul {a b : ℝ} (hab : a ≤ b) := mul_le_mul_of_nonneg_left hab (sq_nonneg h)
  constructor <;> linarith only [mul ht₁.1,mul ht₁.2,mul ht₂.1,mul ht₂.2,
    mul ht₃.1,mul ht₃.2,mul ht₄.1,mul ht₄.2]

theorem expansion (a b : ℝ) :
    (fun ε => intervalBias ε L R f g a b -
      (-C * endpointA (traceDensity f X) (traceDensity g Y) * ε^((3:ℝ)/2) +
        coefficientB (traceDensity f X) (traceDensity g Y)*ε^2)) =O[𝓝[>] 0]
          (fun ε : ℝ => ε^((5:ℝ)/2)) := by
  obtain ⟨K,_,hk⟩ := q.interval_estimate r
  refine isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [sqrt_tends_right.eventually hk,self_mem_nhdsWithin] with ε he hε
  have hp : 0 < ε := hε
  have ht := he a b
  rw [sq_sqrt hp.le] at ht
  obtain ⟨h₁,h₂,h₃⟩ := epsilon_powers hp.le
  simp only [Real.norm_eq_abs,h₁,h₂,h₃,abs_of_pos (pow_pos (sqrt_pos.mpr hp) 5)]
  exact ht

theorem limit (a b : ℝ) :
    Tendsto (fun ε : ℝ => intervalBias ε L R f g a b / ε^((3:ℝ)/2)) (𝓝[>] 0)
      (𝓝 (-C * endpointA (traceDensity f X) (traceDensity g Y))) := by
  let A := -C * endpointA (traceDensity f X) (traceDensity g Y)
  let B := coefficientB (traceDensity f X) (traceDensity g Y)
  obtain ⟨K,_,hk⟩ := q.interval_estimate r
  have h₀ : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := sqrt_tends_right.mono_right nhdsWithin_le_nhds
  have ht (k : ℝ) : Tendsto (fun ε => A + B*√ε + k*(√ε)^2) (𝓝[>] (0:ℝ)) (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A) |>.add (h₀.const_mul B)).add ((h₀.pow 2).const_mul k)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      A + B*√ε + (-K)*(√ε)^2 ≤ intervalBias ε L R f g a b / ε^((3:ℝ)/2) ∧
      intervalBias ε L R f g a b / ε^((3:ℝ)/2) ≤ A + B*√ε + K*(√ε)^2 := by
    filter_upwards [sqrt_tends_right.eventually hk,self_mem_nhdsWithin] with ε ht' hε
    have hp : 0 < ε := hε
    have hj := abs_le.mp (ht' a b)
    rw [sq_sqrt hp.le] at hj
    rw [(epsilon_powers hp.le).1,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    unfold A B
    constructor <;> linarith only [hj]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (-K)) (ht K) (he.mono fun _ hz => hz.1)
    (he.mono fun _ hz => hz.2)

theorem endpoint_iff : endpointA (traceDensity f X) (traceDensity g Y) = 0 ↔
    f 0 = g 0 ∧ f L = g R := by
  rw [endpointA,q.trace_left,r.trace_left,q.trace_right,r.trace_right]
  have h₀ := left_mem_Icc.mpr q.length.le
  have h₁ := left_mem_Icc.mpr r.length.le
  have h₂ := right_mem_Icc.mpr q.length.le
  have h₃ := right_mem_Icc.mpr r.length.le
  constructor
  · intro he
    have hp : √(f 0) = √(g 0) := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith only [he,sq_nonneg (√(f L)-√(g R)),sq_nonneg (√(f 0)-√(g 0))]))
    have ht : √(f L) = √(g R) := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith only [he,sq_nonneg (√(f L)-√(g R)),sq_nonneg (√(f 0)-√(g 0))]))
    constructor
    · rw [← sq_sqrt (q.cdf.pos 0 h₀).le,hp,sq_sqrt (r.cdf.pos 0 h₁).le]
    · rw [← sq_sqrt (q.cdf.pos L h₂).le,ht,sq_sqrt (r.cdf.pos R h₃).le]
  · rintro ⟨h,k⟩
    simp [h,k]

theorem cancellation (a b : ℝ) :
    (fun ε => intervalBias ε L R f g a b) =o[𝓝[>] 0] (fun ε : ℝ => ε^((3:ℝ)/2)) ↔
      f 0 = g 0 ∧ f L = g R := by
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^((3:ℝ)/2) = 0 → intervalBias ε L R f g a b = 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε he
    exact False.elim ((rpow_pos_of_pos (show 0 < ε from hε) _).ne' he)
  rw [isLittleO_iff_tendsto' (f := fun ε => intervalBias ε L R f g a b)
    (g := fun ε : ℝ => ε^((3:ℝ)/2)) hne, ← q.endpoint_iff r]
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  constructor
  · intro he
    exact (mul_eq_zero.mp (tendsto_nhds_unique (q.limit r a b) he)).resolve_left (neg_ne_zero.mpr hc.ne')
  intro he
  simpa only [he,mul_zero] using q.limit r a b

theorem underestimate (a b : ℝ) (hne : ¬ (f 0 = g 0 ∧ f L = g R)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      sinkhorn ε (shiftedLaw L f a) (shiftedLaw R g b) <
        (wassersteinSq (shiftedLaw L f a) (shiftedLaw R g b)).toReal := by
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  have ha : 0 < endpointA (traceDensity f X) (traceDensity g Y) :=
    lt_of_le_of_ne (by unfold endpointA; positivity) (Ne.symm (mt (q.endpoint_iff r).mp hne))
  filter_upwards [(q.limit r a b).eventually (gt_mem_nhds
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) ha)),self_mem_nhdsWithin] with ε he hε
  have hp : 0 < ε := hε
  have ht := (div_lt_iff₀ (rpow_pos_of_pos hp ((3:ℝ)/2))).mp he
  rw [zero_mul] at ht
  exact sub_neg.mp ht

end Quantile

/-- No parametrization or family of optimizers is assumed. Both offsets
are arbitrary; `f` and `g` are in coordinates relative to the left ends. -/
theorem interval_expansion (hL : 0 < L) (hR : 0 < R)
    (hf : Density volume (seg L) f) (hg : Density volume (seg R) g)
    (hdf : ContDiffOn ℝ 2 f (seg L)) (hdg : ContDiffOn ℝ 2 g (seg R)) :
    ∃ X Y, Quantile L f X ∧ Quantile R g Y ∧ ∀ a b : ℝ,
      ((fun ε => intervalBias ε L R f g a b -
        (-C * endpointA (traceDensity f X) (traceDensity g Y) * ε^((3:ℝ)/2) +
          coefficientB (traceDensity f X) (traceDensity g Y)*ε^2)) =O[𝓝[>] 0]
            (fun ε : ℝ => ε^((5:ℝ)/2))) ∧
      ((fun ε => intervalBias ε L R f g a b) =o[𝓝[>] 0] (fun ε : ℝ => ε^((3:ℝ)/2)) ↔
        f 0 = g 0 ∧ f L = g R) ∧
      (¬ (f 0 = g 0 ∧ f L = g R) → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        sinkhorn ε (shiftedLaw L f a) (shiftedLaw R g b) <
          (wassersteinSq (shiftedLaw L f a) (shiftedLaw R g b)).toReal) := by
  obtain ⟨X,q⟩ := quantile_exists hL hf hdf
  obtain ⟨Y,r⟩ := quantile_exists hR hg hdg
  exact ⟨X,Y,q,r,fun a b => ⟨q.expansion r a b,q.cancellation r a b,q.underestimate r a b⟩⟩

end SinkhornBoundary
