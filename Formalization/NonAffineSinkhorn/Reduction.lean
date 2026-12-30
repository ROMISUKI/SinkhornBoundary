module

public import Formalization.NonAffineSinkhorn.Transport
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact affine reduction at the level of the two infima, and
the one-dimensional specialization of the proposed coefficients. -/
@[expose] public noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace

namespace NonAffineSinkhorn

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem values_swap {p : X → E} {q : Y → E} {ε : ℝ} :
    values μ ν (sqCost p q) ε ⊆ values ν μ (sqCost q p) ε := by
  let e : X × Y ≃ᵐ Y × X := MeasurableEquiv.prodComm
  have hs : sqCost q p ∘ e = sqCost p q := by
    funext z
    change ‖q z.2 - p z.1‖^2 = ‖p z.1 - q z.2‖^2
    rw [norm_sub_rev]
  rintro _ ⟨γ, h, rfl⟩
  change FinitePlan _ _ _ γ at h
  have hp := h.toMargins.prob
  have h₁ : Margins ν μ (γ.map e) := by
    constructor
    · rw [Measure.map_map measurable_fst e.measurable]
      exact h.snd
    · rw [Measure.map_map measurable_snd e.measurable]
      exact h.fst
  have he : (μ.prod ν).map e = ν.prod μ := Measure.prod_swap
  have h₂ := kl_equiv (α := γ) (β := μ.prod ν) e
  rw [he] at h₂
  refine ⟨_, (show FinitePlan ν μ (sqCost q p) (γ.map e) from
    ⟨h₁, (integrable_map_equiv _ _).mpr (hs.symm ▸ h.int), by rw [h₂]; exact h.kl⟩), ?_⟩
  unfold objective
  rw [h₂, integral_map_equiv]
  exact congrArg (· + _) (integral_congr_ae (Filter.Eventually.of_forall (congrFun hs)))

theorem cost_swap (p : X → E) (q : Y → E) (ε : ℝ) :
    cost μ ν (sqCost p q) ε = cost ν μ (sqCost q p) ε :=
  congrArg sInf (Set.Subset.antisymm values_swap values_swap)

theorem sinkhorn_pullback (T : X ≃ᵐ Y) (hT : μ.map T = ν)
    (p : X → E) (q : Y → E) (ε : ℝ) :
    sinkhorn μ ν p q ε = sinkhorn μ μ p (q ∘ T) ε := by
  have h (r : X → E) : cost μ ν (sqCost r q) ε = cost μ μ (sqCost r (q ∘ T)) ε :=
    cost_pullback T hT _ _
  have h' : cost ν ν (sqCost q q) ε = cost ν μ (sqCost q (q ∘ T)) ε :=
    cost_pullback T hT _ _
  rw [sinkhorn, h', cost_swap q (q ∘ T), h, h]
  rfl

theorem sq_values_lower (μ : Measure X) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (p q : X → E) : BddBelow (values μ μ (sqCost p q) ε) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hε.le ENNReal.toReal_nonneg)

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  {c d : X × X → ℝ} {l r : X → ℝ} [InnerProductSpace ℝ E]

theorem separate_cost (hc : Continuous c) (hd : Continuous d) (hl : Continuous l)
    (hr : Continuous r) (he : ∀ z : X × X, c z = l z.1 + r z.2 + d z) {ε : ℝ}
    (bc : BddBelow (values μ μ c ε)) (bd : BddBelow (values μ μ d ε)) :
    cost μ μ c ε - ((∫ x, l x ∂μ) + ∫ x, r x ∂μ) = cost μ μ d ε := by
  have e (γ : Measure (X × X)) (hm : Margins μ μ γ) :
      objective μ μ c ε γ = (∫ x, l x ∂μ) + (∫ x, r x ∂μ) + objective μ μ d ε γ := by
    have hp := hm.prob
    have i : Integrable (fun z : X × X => l z.1) γ := compact_int (hl.comp continuous_fst)
    have j : Integrable (fun z : X × X => r z.2) γ := compact_int (hr.comp continuous_snd)
    have k := compact_int (μ := γ) hd
    unfold objective
    simp_rw [he]
    erw [integral_add (i.add j) k, integral_add i j,
      ← integral_map measurable_fst.aemeasurable hl.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hr.aestronglyMeasurable, hm.fst, hm.snd]
    ring
  apply le_antisymm
  · apply le_csInf (values_nonempty (compact_int hd) ε)
    rintro _ ⟨γ, h, rfl⟩
    change FinitePlan _ _ _ γ at h
    have hp := h.toMargins.prob
    have h' : FinitePlan μ μ c γ := ⟨h.toMargins, compact_int hc, h.kl⟩
    have b := csInf_le bc (show objective μ μ c ε γ ∈ values μ μ c ε from ⟨γ, h', rfl⟩)
    rw [e γ h.toMargins] at b
    exact sub_le_iff_le_add'.mpr b
  · apply le_sub_iff_add_le'.mpr
    apply le_csInf (values_nonempty (compact_int hc) ε)
    rintro _ ⟨γ, h, rfl⟩
    change FinitePlan _ _ _ γ at h
    have hp := h.toMargins.prob
    have h' : FinitePlan μ μ d γ := ⟨h.toMargins, compact_int hd, h.kl⟩
    rw [e γ h.toMargins]
    exact add_le_add le_rfl (csInf_le bd ⟨γ, h', rfl⟩)

/-- The hypotheses allow any linear factor A with AᵀA=M. The translated
target and the intermediate space retain their original source labels. -/
theorem affine_cost (μ : Measure X) [IsProbabilityMeasure μ] {p : X → E}
    (hp : Continuous p) (M A : E →L[ℝ] E) (b : E) (hA : ∀ u v, ⟪u,M v⟫ = ⟪A u,A v⟫)
    {ε : ℝ} (hε : 0 < ε) :
    let t := fun x => M (p x) + b
    cost μ μ (sqCost p t) ε - transport μ μ (sqCost p t) = cost μ μ (sqCost (A ∘ p) (A ∘ p)) ε := by
  intro t
  let φ := fun x => ‖A (p x)‖^2/2 + ⟪p x,b⟫
  let l := leftPot p φ
  let r := rightPot p t φ
  let d := sqCost (A ∘ p) (A ∘ p)
  have hl : Continuous l := by unfold l leftPot φ; fun_prop
  have hr : Continuous r := by unfold r rightPot φ t; fun_prop
  have hc : Continuous (sqCost p t) := by unfold sqCost t; fun_prop
  have hd : Continuous d := by unfold d sqCost; fun_prop
  have he (z : X × X) : sqCost p t z = l z.1 + r z.2 + d z := by
    rw [cost_split p t φ]
    congr 1
    unfold bregman φ t d sqCost
    simp only [Function.comp_apply, norm_sub_sq_real, inner_add_right, inner_sub_left, hA, map_sub,
      real_inner_self_eq_norm_sq]
    ring
  rw [transport_cert hc hl hr (by intro z; rw [he]; exact le_add_of_nonneg_right (sq_nonneg _))
    (by intro x; rw [he]; simp [d, sqCost])]
  exact separate_cost hc hd hl hr he (sq_values_lower μ hε _ _) (sq_values_lower μ hε _ _)

theorem affine_sinkhorn (T : X ≃ᵐ Y) (hT : μ.map T = ν) {p : X → E} (hp : Continuous p)
    (q : Y → E) (M A : E →L[ℝ] E) (b : E) (hA : ∀ u v, ⟪u,M v⟫ = ⟪A u,A v⟫)
    (ht : ∀ x, q (T x) = M (p x) + b) {ε : ℝ} (hε : 0 < ε) :
    sinkhorn μ ν p q ε - transport μ ν (sqCost p q) =
      cost μ μ (sqCost (A ∘ p) (A ∘ p)) ε - cost μ μ (sqCost p p) ε/2 -
        cost μ μ (sqCost (M ∘ p) (M ∘ p)) ε/2 := by
  have h : q ∘ T = fun x => M (p x) + b := funext ht
  have he : sqCost (fun x => M (p x) + b) (fun x => M (p x) + b) =
      sqCost (M ∘ p) (M ∘ p) := by funext z; simp [sqCost]
  have ec : sqCost p q ∘ right X T = sqCost p (q ∘ T) := rfl
  rw [sinkhorn_pullback T hT, transport_pullback μ T hT, ec, h, sinkhorn, he,
    ← affine_cost μ hp M A b hA hε]
  ring

namespace Interval

def bulk (u v du dv : ℝ) :=
  ((v/(3*u)-1/2)*du^2 + (u/(3*v)-1/2)*dv^2 + du*dv/3)/16

theorem quantile_bulk {u v : ℝ → ℝ} {x du dv : ℝ}
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) (hp : 0 < u x) (hq : 0 < v x) :
    let w := fun s => √(u s * v s)
    let M := fun s => u s / v s
    let a := w x * deriv (fun s => log (M s)) x
    (deriv w x)^2/16 + a^2/48 - a^2/64 - du^2/32 - dv^2/32 = bulk (u x) (v x) du dv := by
  intro w M a
  have h := mul_pos hp hq
  have d : HasDerivAt w ((du*v x + u x*dv)/(2*w x)) x := (hu.mul hv).sqrt h.ne'
  have d' := ((hu.div hv hq.ne').log (div_pos hp hq).ne').deriv
  simp only [Pi.div_apply] at d'
  have hs : w x ^ 2 = u x * v x := Real.sq_sqrt h.le
  unfold a M bulk
  rw [d.deriv, d']
  simp only [mul_pow, div_pow, hs]
  field_simp
  ring

theorem quantile_boundary {u v : ℝ → ℝ} {x du dv : ℝ}
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) (hp : 0 < u x) (hq : 0 < v x)
    (C₁ sign : ℝ) :
    let w := fun s => √(u s * v s)
    2*C₁*sign*(w x * deriv w x - u x*du/2 - v x*dv/2) =
      -C₁*(u x-v x)*(sign * deriv (fun s => u s - v s) x) := by
  intro w
  have h := mul_pos hp hq
  have d : HasDerivAt w ((du*v x + u x*dv)/(2*w x)) x := (hu.mul hv).sqrt h.ne'
  have hw : 0 < w x := sqrt_pos.mpr h
  erw [d.deriv, (hu.sub hv).deriv]
  field_simp
  ring

theorem quantile_surface {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2 * √(u*v) - u - v = -(√u-√v)^2 := by
  rw [sqrt_mul hu.le, sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  ring

end Interval
end NonAffineSinkhorn
