module

public import Formalization.SinkhornBoundary.Trial

/-! ## Fixed-kernel existence and uniqueness for compact supports

The positive fixed-kernel assertion of Lemma 2.1 holds for any nonzero
finite Borel measure on a compact metric space, even without symmetry.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace SinkhornBoundary

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [Nonempty X] {K : X → X → ℝ} {ρ : X → ℝ}

theorem compact_scaling (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (hK : Continuous (fun z : X × X => K z.1 z.2)) (hk : ∀ x y, 0 < K x y)
    (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) :
    ∃! a, Scales μ K ρ a := by
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hK.continuousOn
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hK.continuousOn
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hρ.continuousOn
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hρ.continuousOn
  let k := K z.1 z.2
  let U := K w.1 w.2
  have hlo (x y : X) : k ≤ K x y := hz (mem_univ (x,y))
  have hhi (x y : X) : K x y ≤ U := hw (mem_univ (x,y))
  have hk₀ : 0 < k := hk _ _
  have hU : 0 < U := hk _ _
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hi (x : X) : Integrable (K x) μ :=
    (hK.comp ((continuous_const (y := x)).prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let p : Overlap μ K := {
    nonneg := fun x y => (hk x y).le
    int := hi
    cont := by
      intro a ha _
      have hc : Continuous (Function.uncurry fun x y => K x y * a y) :=
        hK.mul (ha.comp continuous_snd)
      unfold row
      simpa only [setIntegral_univ] using
        (continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ)
    U := μ.real univ * U
    Upos := mul_pos hm hU
    upper := by
      intro x
      simpa only [integral_const, smul_eq_mul] using
        integral_mono (hi x) (integrable_const U) (hhi x)
    P := fun _ => univ
    meas := fun _ => MeasurableSet.univ
    finite := fun _ => measure_ne_top _ _
    m := μ.real univ
    mpos := hm
    mass := fun _ => rfl
    k := k
    kpos := hk₀
    lower := fun _ x _ y _ => hlo x y }
  obtain ⟨ε, he, hs⟩ := uniform_scaling (X := X) (mul_pos hk₀ hm) (hp u) (ρ v) p.U
  obtain ⟨A, _, B, _, h⟩ := hs (k/U) (div_pos hk₀ hU)
  have ht : TightRows μ K ε (k/U) := by
    intro x
    refine ⟨univ, MeasurableSet.univ, by simpa using he.le, fun y _ t _ => ?_⟩
    apply le_trans _ (hlo _ _)
    exact (mul_le_mul_of_nonneg_left (hhi x t) (div_pos hk₀ hU).le).trans_eq
      (div_mul_cancel₀ k hU.ne')
  obtain ⟨a, ha, hbox⟩ := h μ K ρ p le_rfl le_rfl ht hρ
    (fun x => hu (mem_univ x)) (fun x => hv (mem_univ x))
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hb.cont.continuousOn
  exact p.unique hρ (hp u) (fun x => hu (mem_univ x)) hb ha
    ⟨b t, fun x => ht (mem_univ x)⟩ ⟨B, fun x => (hbox x).2⟩

end SinkhornBoundary
