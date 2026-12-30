module

public import Formalization.NonAffineSinkhorn.Tangential

/-! Integrate the two parts of the moving-wall variation together. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : E} {m : ℝ → ℝ}

theorem split_integrable (hn : ‖n‖ = 1) {F : E → ℝ}
    (hf : Integrable (fun x => F x * weight x)) :
    (∫ x, F x * weight x) = ∫ z : ℝ, (∫ x, F (point n x z) * weight x) * G z := by
  let H := fun q : E × ℝ => F q.1 * weight q.1 * weight q.2
  have hi : Integrable H (volume.prod volume) := hf.mul_prod weight_int
  have he := exchange_volume hn
  let e : E × ℝ ≃ᵐ E × ℝ :=
    ⟨⟨exchange n, exchange n, exchange_twice hn, exchange_twice hn⟩,he.measurable,he.measurable⟩
  have hl : (∫ v, (H ∘ exchange n) v ∂volume.prod volume) =
      (∫ v, H v ∂volume.prod volume) :=
    he.integral_comp (show MeasurableEmbedding (exchange n) from e.measurableEmbedding) H
  have hk := he.integrable_comp_of_integrable hi
  apply mul_right_cancel₀ (show √π ≠ 0 by positivity)
  rw [← weight_line,← integral_prod_mul,← hl,integral_prod_symm _ hk,weight_line,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_assoc,G,div_mul_cancel₀ _ (by positivity),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  change F (point n x z) * weight (point n x z) * weight ⟪n,x⟫ = _
  simp only [weight,Real.norm_eq_abs,sq_abs,mul_assoc,← exp_add]
  rw [← neg_add,energy hn,neg_add]

def extSlope (m : ℝ → ℝ) := (Ioi (0:ℝ)).indicator (slopeAt m)

theorem regular_integral (hm : IsProfile m) (hn : ‖n‖ = 1) (s : ℝ)
    {B : E → ℝ} (hi : Integrable (fun x => B x * weight x)) :
    (∫ x, regularPart m n s B x) =
      ∫ u, (∫ x, B (point n x (s-u)) * weight x) * slopeAt m u * G (s-u) ∂ν := by
  let F := fun x => B x * extSlope m (s-⟪n,x⟫)
  have he : regularPart m n s B = fun x => F x * weight x := by
    funext x
    simp only [regularPart,F,extSlope,indicator,mem_Ioi,sub_pos]
    split <;> simp
  obtain ⟨D,hD,hb⟩ := slope_bound hm
  have hc : Measurable (extSlope m) :=
    ((slope_cont hm).mono Ioi_subset_Ici_self).measurable_piecewise continuousOn_const measurableSet_Ioi
  have hj : Integrable (fun x => F x * weight x) := by
    have hv : Integrable (fun x => B x * weight x * extSlope m (s-⟪n,x⟫)) :=
      hi.mul_bdd (c := D) (hc.comp (by fun_prop)).aestronglyMeasurable (by
        filter_upwards with x
        change ‖extSlope m (s-⟪n,x⟫)‖ ≤ D
        rw [Real.norm_eq_abs,extSlope,indicator]
        split
        next h => exact hb _ (le_of_lt h)
        rw [abs_zero]; exact hD.le)
    apply hv.congr
    filter_upwards with x
    exact mul_right_comm _ _ _
  rw [he,split_integrable hn hj,← integral_sub_left_eq_self _ volume s,ν,ray,
    integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with u
  simp only [F,projection hn,sub_sub_cancel,extSlope,indicator]
  split
  · simp_rw [mul_right_comm (B _) (slopeAt m u) (weight _),integral_mul_const]
  simp

theorem polynomial_row (hm : IsProfile m) (hn : ‖n‖ = 1)
    (D : Quad E) (L : E →ₗ[ℝ] ℝ) (hl : L n = 2*D n n) (s : ℝ) :
    Approach.variation m n s (polynomial n D L s) =
      tangentTrace n D / 2 * flux m s + D n n * normalRow m s := by
  let a := tangentTrace n D / 2 + D n n * s^2
  have hi : Integrable (fun t => slopeAt m t*G (s-t)) ν := by
    simpa using slope_kernel hm s 0
  have hj := slope_kernel hm s 2
  have hr : (∫ r, regularPart m n s (polynomial n D L s) r) =
      Gaussian.mass E * a * (∫ u, slopeAt m u*G (s-u) ∂ν) -
        Gaussian.mass E * D n n * folded m s := by
    rw [regular_integral hm hn s (polynomial_int n D L s),folded,← integral_const_mul,
      ← integral_const_mul,← integral_sub (hi.const_mul _) (hj.const_mul _)]
    apply integral_congr_ae
    filter_upwards with u
    rw [plane_average hn D L hl,sub_sub_cancel]
    unfold a
    ring
  have hp : Gaussian.mass E ≠ 0 := by unfold Gaussian.mass; positivity
  unfold Approach.variation normalRow
  rw [hr,integral_mul_const,plane_average hn D L hl,sub_self,zero_pow (by decide : 2 ≠ 0),
    sub_zero,mul_div_assoc _ (exp (-s^2)) (√π),show exp (-s^2)/√π = G s from rfl,
    eq_sub_of_add_eq (jump_identity hm s)]
  unfold a flux
  field_simp
  ring

theorem variation_moment (hn : ‖n‖ = 1)
    (D : Quad E) (L : E →ₗ[ℝ] ℝ) (hl : L n = 2*D n n) :
    let V := fun s => Approach.variation profile n s (polynomial n D L s)
    Integrable V ν ∧ (∫ s, V s ∂ν) = tangentTrace n D / 4 + 4*C₁*D n n := by
  dsimp only
  simp_rw [polynomial_row isProfile_profile hn D L hl]
  have hi := isProfile_profile.flux_int.const_mul (tangentTrace n D/2)
  have hj := normal_moment.1.const_mul (D n n)
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,
    isProfile_profile.integral_flux,normal_moment.2]
  ring

end NonAffineSinkhorn.Slice
