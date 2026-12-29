module

public import Formalization.SinkhornBoundary.Geometry
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! ## Positive-speed interval parametrizations

We extend the speed by its endpoint values. The resulting primitive
is a global order isomorphism, so all inverse maps are measurable and
the inverse derivative at the endpoints follows from the usual theorem.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

structure Parametrization (L R : ℝ) (f : ℝ → ℝ) (X : ℝ ≃o ℝ) : Prop where
  length : 0 < L
  left : X 0 = 0
  right : X L = R
  pos : ∀ x ∈ seg L, 0 < f x
  deriv : ∀ x ∈ seg L, HasDerivAt X (f x) x

variable {L R : ℝ} {f : ℝ → ℝ} {X : ℝ ≃o ℝ}

theorem primitive_iso (hL : 0 < L) (hc : ContinuousOn f (seg L))
    (hp : ∀ x ∈ seg L, 0 < f x) :
    ∃ X : ℝ ≃o ℝ, Parametrization L (∫ x, f x ∂dx L) f X := by
  let p := fun t : ℝ => min L (max 0 t)
  have hmem (t : ℝ) : p t ∈ seg L := ⟨le_min hL.le (le_max_left _ _), min_le_left _ _⟩
  let F := fun t => f (p t)
  let Z := fun t => ∫ s in (0:ℝ)..t, F s
  have he (t : ℝ) (ht : t ∈ seg L) : F t = f t := by
    unfold F p
    rw [max_eq_right ht.1, min_eq_right ht.2]
  have hf : Continuous F := hc.comp_continuous (show Continuous p by unfold p; fun_prop) hmem
  have hd (t : ℝ) : HasDerivAt Z (F t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMono Z := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]; exact hp _ (hmem _)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hc
  have h₀ := hp x hx
  have h₁ (t : ℝ) : f x ≤ F t := hmin (hmem t)
  have hs : Function.Surjective Z := by
    intro t
    let a := min 0 (t/f x)
    let b := max 0 (t/f x)
    have ha : a ≤ 0 := min_le_left _ _
    have hb : 0 ≤ b := le_max_left _ _
    have hl : Z a ≤ t := by
      have h := intervalIntegral.integral_mono_on ha
        (intervalIntegrable_const (μ := volume) (c := f x)) (hf.intervalIntegrable _ _) (fun y _ => h₁ y)
      rw [intervalIntegral.integral_const,smul_eq_mul,zero_sub,neg_mul] at h
      have h' : a*f x ≤ t := (le_div_iff₀ h₀).mp (min_le_right _ _)
      rw [show Z a = -(∫ y in a..0, F y) from intervalIntegral.integral_symm _ _]
      linarith
    have hr : t ≤ Z b := by
      have h := intervalIntegral.integral_mono_on hb
        (intervalIntegrable_const (μ := volume) (c := f x)) (hf.intervalIntegrable _ _) (fun y _ => h₁ y)
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
      exact ((div_le_iff₀ h₀).mp (show t/f x ≤ b from le_max_right _ _)).trans h
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc (ha.trans hb) hz.continuousOn (show t ∈ Icc (Z a) (Z b)
      from ⟨hl,hr⟩)
    exact ⟨u,hu⟩
  refine ⟨hm.orderIsoOfSurjective Z hs, hL, ?_, ?_, hp, ?_⟩
  · change Z 0 = 0
    simp [Z]
  · change (∫ x in (0:ℝ)..L, F x) = _
    rw [dx,seg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le]
    exact intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact he)
  · intro t ht
    rw [← he t ht]
    exact hd t

namespace Parametrization

variable (u : Parametrization L R f X)
include u

theorem range_pos : 0 < R := by rw [← u.left, ← u.right]; exact X.strictMono u.length

theorem image : X '' seg L = seg R := by rw [seg,X.image_Icc,u.left,u.right]

theorem maps : MapsTo X (seg L) (seg R) := fun _ hx => u.image ▸ mem_image_of_mem _ hx

theorem back : MapsTo X.symm (seg R) (seg L) := by
  intro y hy
  rw [← u.image] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rwa [X.symm_apply_apply]

theorem inverse : Parametrization R L (fun y => (f (X.symm y))⁻¹) X.symm := by
  refine ⟨u.range_pos, X.symm_apply_eq.mpr u.left.symm, X.symm_apply_eq.mpr u.right.symm,
    fun _ hy => inv_pos.mpr (u.pos _ (u.back hy)), fun y hy => ?_⟩
  exact HasDerivAt.of_local_left_inverse X.symm.continuous.continuousAt (u.deriv _ (u.back hy))
    (u.pos _ (u.back hy)).ne' (.of_forall fun z => X.apply_symm_apply z)

theorem integral (g : ℝ → ℝ) :
    (∫ x, g x ∂dx R) = ∫ t, f t * g (X t) ∂dx L := by
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
    (fun t ht => (u.deriv t ht).hasDerivWithinAt) (X.monotone.monotoneOn _) g
  rw [u.image] at he
  simpa only [smul_eq_mul] using he

theorem smooth_one (hc : ContinuousOn f (seg L)) : ContDiffOn ℝ 1 X (seg L) := by
  have hu := uniqueDiffOn_Icc u.length
  refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun x hx =>
    (u.deriv x hx).differentiableAt.differentiableWithinAt, hc.congr ?_⟩
  exact fun x hx => (u.deriv x hx).hasDerivWithinAt.derivWithin (hu x hx)

theorem smooth (hf : ContDiffOn ℝ 1 f (seg L)) : ContDiffOn ℝ 2 X (seg L) := by
  have hu := uniqueDiffOn_Icc u.length
  apply (contDiffOn_succ_iff_derivWithin (n := 1) hu).mpr
  refine ⟨fun x hx => (u.deriv x hx).differentiableAt.differentiableWithinAt, by simp, hf.congr ?_⟩
  exact fun x hx => (u.deriv x hx).hasDerivWithinAt.derivWithin (hu x hx)

theorem inverse_smooth (hf : ContDiffOn ℝ 1 f (seg L)) : ContDiffOn ℝ 2 X.symm (seg R) := by
  have hne (y : ℝ) (hy : y ∈ seg R) : (f ∘ X.symm) y ≠ 0 := (u.pos _ (u.back hy)).ne'
  have h₁ := u.inverse.smooth_one
    ((hf.continuousOn.comp X.symm.continuous.continuousOn u.back).inv₀ hne)
  exact u.inverse.smooth ((hf.comp h₁ u.back).inv hne)

end Parametrization
end SinkhornBoundary
