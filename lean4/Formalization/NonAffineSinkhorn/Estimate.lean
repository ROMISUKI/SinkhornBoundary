module

public import Formalization.NonAffineSinkhorn.Bulk

/-! A quantitative estimate on the centered *infimum*. Terms with proved
vanishing limit are grouped separately from the two remaining energies. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory Function Module
open scoped Topology
namespace NonAffineSinkhorn

namespace Model
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : Model E) [IsProbabilityMeasure s.μ]

def value (h : ℝ) := centered s.μ s.μ (Subtype.val : s.U → E) (s.T ∘ Subtype.val)
  s.f s.g (h^2) ((finrank ℝ E:ℝ)*log (h*√π))

def quad (h : ℝ) := quadraticValue s.μ (s.P h) (s.V h) s.w (s.v h)

theorem value_bound : ∃ D > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (J : s.U × s.U → ℝ) (A B : ℝ), 0 ≤ A →
      Continuous J → (∀ x, (∫ y, J (x,y) ∂s.μ) = 0) → (∀ x, (∫ y, J (y,x) ∂s.μ) = 0) →
      (∀ x, |residual s.μ (s.P h) x| ≤ A*h) → (∀ z, |J z| ≤ B*h*s.P h z) →
      (A*D+B)*h ≤ 1/2 →
      |s.value h - s.quad h| ≤ errorBudget s.μ (s.P h) J (s.V h) D ((A*D+B)*h) := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  obtain ⟨D,hD,hd⟩ := s.averages
  refine ⟨D,hD,?_⟩
  intro h hh hh' J A B hA hJ hr hc he hj hδ
  obtain ⟨hk,hp⟩ := hd h hh hh'
  have hv (z) : |variation s.μ (Repair.localAvg s.μ h) (s.P h) J z| ≤ (A*D+B)*h := by
    exact (variation_small hk (s.cp hh) (s.pp h) hp (mul_nonneg hA hh.le) he hj z).trans_eq
      (by ring)
  rw [value, ← scale_log E hh]
  exact centered_bound (p := Subtype.val) (t := s.T ∘ Subtype.val)
    (φ := s.φ ∘ Subtype.val) (j := s.j ∘ Subtype.val)
    continuous_subtype_val (s.smooth.continuous.comp continuous_subtype_val)
    (s.potential.continuous.comp continuous_subtype_val) s.supporting
    (s.cj.comp continuous_subtype_val) (s.cf.log (fun x => (s.fp x).ne'))
    (s.cg.log (fun x => (s.gp x).ne')) ((s.cv hh).log (fun x => (s.vp hh x).ne'))
    s.cw s.wp (pow_pos hh 2) hk hD hp hJ hr hc hv hδ

end Model

namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Model E} (p : Frame s) [IsProbabilityMeasure s.μ]

def remainder (C h : ℝ) :=
  |(s.quad h - p.layer h)/h^2 - p.bulk| +
    4*C^3*h*(∫ z, s.P h z ∂s.μ.prod s.μ) + 2*(expError s.μ (s.P h) (s.V h)/h^2)

theorem remainder_limit (C : ℝ) :
    Tendsto (p.remainder C) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0)))
  have he := (((p.bulk_limit.sub_const p.bulk).abs).add
    ((ht.const_mul (4*C^3)).mul s.mass_limit)).add (s.exp_error_limit.const_mul 2)
  rw [sub_self, abs_zero, mul_zero, zero_mul, mul_zero, zero_add, add_zero] at he
  exact he

theorem cost_estimate : ∃ D > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ (J : s.U × s.U → ℝ) (A B : ℝ), 0 ≤ A →
      Continuous J → (∀ x, (∫ y, J (x,y) ∂s.μ) = 0) → (∀ x, (∫ y, J (y,x) ∂s.μ) = 0) →
      (∀ x, |residual s.μ (s.P h) x| ≤ A*h) → (∀ z, |J z| ≤ B*h*s.P h z) →
      (A*D+B)*h ≤ 1/2 →
      |(s.value h - p.layer h)/h^2 - p.bulk| ≤
        3*D*((∫ x, residual s.μ (s.P h) x^2 ∂s.μ)/h^2) +
        mismatch s.μ (s.P h) J (s.V h)/h^2 + p.remainder (A*D+B) h := by
  obtain ⟨D,hD,hd⟩ := s.value_bound
  refine ⟨D,hD,?_⟩
  intro h hh hh' J A B hA hJ hr hc he hj hδ
  have hv := hd h hh hh' J A B hA hJ hr hc he hj hδ
  rw [show (s.value h - p.layer h)/h^2 - p.bulk =
    (s.value h-s.quad h)/h^2 + ((s.quad h-p.layer h)/h^2-p.bulk) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (pow_pos hh 2)]
  apply (add_le_add (div_le_div_of_nonneg_right hv (sq_nonneg h)) le_rfl).trans_eq
  unfold errorBudget remainder
  field_simp
  ring

end Frame
end NonAffineSinkhorn
