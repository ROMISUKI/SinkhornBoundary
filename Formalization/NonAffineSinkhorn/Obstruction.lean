module

public import Formalization.NonAffineSinkhorn.BallComparison

/-! The contrast of the two biases has distinct phase limits, even after
allowing an arbitrary leading term for each of the two data sets. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn.Radial
open Trace
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def oscillation := 25/162 * area E * moment profile

theorem oscillation_pos : 0 < oscillation E := by
  have ha := area_pos E
  have hm : 0 < moment profile := lt_trans (by norm_num : (0:ℝ) < 1/32)
    isProfile_profile.strict_moments.2
  unfold oscillation
  positivity

theorem contrast_phase (θ : ℝ) :
    Tendsto (fun k => contrast E (step θ k)) atTop
      (𝓝 (fixedPart E - oscillation E * sin θ)) := by
  have h (a : Param) := ball_limit E (a := a.val) (χ := fun _ => 1) isProfile_profile
    continuous_const rfl (by simp) (by norm_num : (0:ℝ) < 2/3) θ
  have hl := ((contrast_limit E).comp (step_zero θ)).add
    (((h wave).sub (h flat)).const_mul 2)
  simp only [comp_apply,shape,sub_add_cancel] at hl
  convert! hl using 2
  unfold oscillation wave flat
  ring

theorem contrast_no_limit (L : ℝ) : ¬ Tendsto (contrast E) (𝓝[>] 0) (𝓝 L) := by
  intro hl
  have hu (θ : ℝ) := tendsto_nhds_unique (hl.comp (step_zero θ)) (contrast_phase E θ)
  have he := (hu (π/2)).symm.trans (hu (-(π/2)))
  rw [sin_neg,sin_pi_div_two] at he
  linarith only [he,oscillation_pos E]

theorem contrast_no_leading (A L : ℝ) :
    ¬ Tendsto (fun h => contrast E h - A/h) (𝓝[>] 0) (𝓝 L) := by
  intro hl
  have hs := step_zero 0
  have ht := (contrast_phase E 0).sub (hl.comp hs)
  have hu := ht.mul (hs.mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at hu
  have hv : Tendsto (fun _ : ℕ => A) atTop (𝓝 0) := by
    apply hu.congr
    intro n
    simp only [comp_apply,sub_sub_cancel]
    exact div_mul_cancel₀ _ (exp_pos _).ne'
  have he := tendsto_nhds_unique tendsto_const_nhds hv
  simp only [he,zero_div,sub_zero] at hl
  exact contrast_no_limit E L hl

def second (a : Param) (A ε : ℝ) :=
  (bias E a ε - A * ε ^ (3/2:ℝ))/ε^2

omit [Nontrivial E] in
theorem second_sq (a : Param) (A : ℝ) {h : ℝ} (hh : 0 < h) :
    second E a A (h^2) = (bias E a (h^2)-A*h^3)/h^4 := by
  rw [second,rpow_div_two_eq_sqrt _ (sq_nonneg h),sqrt_sq hh.le,rpow_ofNat]
  ring

theorem incompatible (A B L M : ℝ)
    (hw : Tendsto (second E wave A) (𝓝[>] 0) (𝓝 L))
    (hf : Tendsto (second E flat B) (𝓝[>] 0) (𝓝 M)) : False := by
  have ht : Tendsto (fun h : ℝ => h^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.mono self_mem_nhdsWithin fun _ hh => pow_pos hh 2⟩
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).pow 2
  have hu := ((hw.comp ht).const_mul (Z E wave)).sub ((hf.comp ht).const_mul (Z E flat))
  apply contrast_no_leading E (Z E wave*A - Z E flat*B) (Z E wave*L - Z E flat*M)
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [comp_apply,comp_apply,second_sq E wave _ hp,second_sq E flat _ hp,contrast]
  field_simp
  ring

/-- At least one pair fails to have a second coefficient. `Wave.lean`
identifies which pair by proving the expansion for the constant control. -/
theorem no_universal_second :
    ∃ a : Param, (a = flat ∨ a = wave) ∧ ∀ A L : ℝ,
      ¬ Tendsto (second E a A) (𝓝[>] 0) (𝓝 L) := by
  by_cases h : ∃ B M : ℝ, Tendsto (second E flat B) (𝓝[>] 0) (𝓝 M)
  · obtain ⟨B,M,hf⟩ := h
    exact ⟨wave,Or.inr rfl,fun A L hw => incompatible E A B L M hw hf⟩
  exact ⟨flat,Or.inl rfl,fun A L h' => h ⟨A,L,h'⟩⟩

end NonAffineSinkhorn.Radial
