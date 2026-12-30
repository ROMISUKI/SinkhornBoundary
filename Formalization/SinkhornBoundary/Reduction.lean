module

public import Formalization.SinkhornBoundary.Coordinates

/-! ## Removing the separable part of the squared cost

The same change of variables is used for the entropic problem and
for the unregularized problem. The diagonal plan identifies the latter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {μ σ τ : Measure ℝ} {Q : Measure (ℝ × ℝ)} {x y : ℝ → ℝ}
  {S : Set ℝ} {D : ℝ × ℝ → ℝ}

theorem cost_zero (μ σ : Measure ℝ) : entropicCost 0 μ σ = wassersteinSq μ σ := by
  simp only [entropicCost, transportCost, wassersteinSq, objective, ENNReal.ofReal_zero,
    zero_mul, add_zero]

theorem Coupling.support (hQ : Coupling μ μ Q) (hμ : ∀ᵐ z ∂μ, z ∈ S) :
    ∀ᵐ z ∂Q, z ∈ S ×ˢ S :=
  (hQ.left.quasiMeasurePreserving.ae hμ).and (hQ.right.quasiMeasurePreserving.ae hμ)

theorem diagonal_zero [IsProbabilityMeasure μ] (hs : IsCompact S) (hμ : ∀ᵐ z ∂μ, z ∈ S)
    (hc : ContinuousOn D (S ×ˢ S)) (hz : ∀ z ∈ S, D (z,z) = 0) :
    transportCost 0 D μ μ = 0 := by
  have hQ := Coupling.diagonal μ
  let := hQ.prob
  have hi := integrable_compact_ae (hs.prod hs) hc (hQ.support hμ)
  have hm : Measurable (fun z : ℝ => (z,z)) := measurable_id.prodMk measurable_id
  apply le_antisymm (iInf₂_le_of_le _ hQ ?_) bot_le
  have hzero : ∫ z, D (z,z) ∂μ = 0 := integral_eq_zero_of_ae (hμ.mono hz)
  rw [objective, integral_map hm.aemeasurable hi.aestronglyMeasurable, hzero]
  simp

theorem Reversible.reduction [IsProbabilityMeasure μ] (hx : Reversible μ σ x)
    (hy : Reversible μ τ y) (hs : IsCompact S) (hμ : ∀ᵐ z ∂μ, z ∈ S)
    (hc : ContinuousOn D (S ×ˢ S)) (hd : ∀ z ∈ S ×ˢ S, 0 ≤ D z)
    (hz : ∀ z ∈ S, D (z,z) = 0) {u v : ℝ → ℝ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hsplit : ∀ z ∈ S, ∀ w ∈ S, (x z-y w)^2 = u z + v w + D (z,w)) :
    wassersteinSq σ τ = ENNReal.ofReal (∫ z, (x z-y z)^2 ∂μ) ∧
    ∀ ε : ℝ, entropicCost ε σ τ = wassersteinSq σ τ + transportCost ε D μ μ := by
  have iu := integrable_compact_ae hs hu hμ
  have iv := integrable_compact_ae hs hv hμ
  have hdiag : (∫ z, (x z-y z)^2 ∂μ) = (∫ z, u z ∂μ) + ∫ z, v z ∂μ := by
    rw [← integral_add iu iv]
    apply integral_congr_ae
    filter_upwards [hμ] with z h
    rw [hsplit z h z h, hz z h, add_zero]
  have he (ε : ℝ) : entropicCost ε σ τ =
      ENNReal.ofReal (∫ z, (x z-y z)^2 ∂μ) + transportCost ε D μ μ := by
    apply hx.transport hy ε (integral_nonneg fun _ => sq_nonneg _)
    intro P hP
    let := hP.prob
    have hm := hP.support hμ
    have iD := integrable_compact_ae (hs.prod hs) hc hm
    have i₁ : Integrable (fun z => u z.1) P :=
      (hP.left.integrable_comp iu.aestronglyMeasurable).mpr iu
    have i₂ : Integrable (fun z => v z.2) P :=
      (hP.right.integrable_comp iv.aestronglyMeasurable).mpr iv
    refine ⟨hm.mono hd, ?_⟩
    rw [hdiag, ← hP.integral_left iu, ← hP.integral_right iv,
      ← integral_add i₁ i₂, ← integral_add (i₁.fun_add i₂) iD]
    exact integral_congr_ae (hm.mono fun z h => hsplit _ h.1 _ h.2)
  have hw := he 0
  rw [cost_zero, diagonal_zero hs hμ hc hz, add_zero] at hw
  exact ⟨hw, fun ε => by rw [hw, he ε]⟩

def affine (s a z : ℝ) := s*z+a

theorem reversible_affine (μ : Measure ℝ) {s : ℝ} (hs : s ≠ 0) (a : ℝ) :
    Reversible μ (μ.map (affine s a)) (affine s a) := by
  refine ⟨by unfold affine; fun_prop, rfl, fun z => (z-a)/s, by fun_prop, ?_⟩
  filter_upwards with z
  rw [affine, add_sub_cancel_right, mul_div_cancel_left₀ _ hs]

theorem affine_reduction [IsProbabilityMeasure μ] (hs : IsCompact S) (hμ : ∀ᵐ z ∂μ, z ∈ S)
    {s t : ℝ} (hst : s*t = 1) (a b : ℝ) :
    wassersteinSq (μ.map (affine s a)) (μ.map (affine t b)) =
      ENNReal.ofReal (∫ z, (affine s a z - affine t b z)^2 ∂μ) ∧
    ∀ ε : ℝ, entropicCost ε (μ.map (affine s a)) (μ.map (affine t b)) =
      wassersteinSq (μ.map (affine s a)) (μ.map (affine t b)) + entropicCost ε μ μ := by
  have hs₀ : s ≠ 0 := left_ne_zero_of_mul_eq_one hst
  have ht₀ : t ≠ 0 := right_ne_zero_of_mul_eq_one hst
  apply (reversible_affine μ hs₀ a).reduction (reversible_affine μ ht₀ b) hs hμ
    (D := squareCost) (by unfold squareCost; fun_prop) (fun _ _ => sq_nonneg _)
    (fun z _ => by simp [squareCost])
    (u := fun z => (s^2-1)*z^2 + 2*(a-b)*s*z + (a-b)^2)
    (v := fun w => (t^2-1)*w^2 - 2*(a-b)*t*w) (by fun_prop) (by fun_prop)
  intro z _ w _
  dsimp only [affine, squareCost]
  linear_combination -2*z*w*hst

def translate (μ : Measure ℝ) (a : ℝ) := μ.map (affine 1 a)

theorem translated_self [IsProbabilityMeasure μ] (hs : IsCompact S) (hμ : ∀ᵐ z ∂μ, z ∈ S)
    (a ε : ℝ) : entropicCost ε (translate μ a) (translate μ a) = entropicCost ε μ μ := by
  obtain ⟨hw, he⟩ := affine_reduction hs hμ (s := 1) (t := 1) (by norm_num) a a
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, ENNReal.ofReal_zero] at hw
  rw [translate, he, hw, zero_add]

theorem translation_bias [IsProbabilityMeasure μ] (hs : IsCompact S) (hμ : ∀ᵐ z ∂μ, z ∈ S)
    (a b ε : ℝ) :
    wassersteinSq (translate μ a) (translate μ b) = ENNReal.ofReal ((a-b)^2) ∧
    sinkhorn ε (translate μ a) (translate μ b) = (wassersteinSq (translate μ a) (translate μ b)).toReal := by
  obtain ⟨hw, he⟩ := affine_reduction hs hμ (s := 1) (t := 1) (by norm_num) a b
  have hw' : wassersteinSq (translate μ a) (translate μ b) = ENNReal.ofReal ((a-b)^2) := by
    rw [translate, translate, hw]
    simp [affine]
  have he' : entropicCost ε (translate μ a) (translate μ b) =
      wassersteinSq (translate μ a) (translate μ b) + entropicCost ε μ μ := he ε
  refine ⟨hw', ?_⟩
  have hfin : entropicCost ε μ μ ≠ ∞ := transport_finite _ _ _ _
  rw [sinkhorn, he', translated_self hs hμ, translated_self hs hμ, hw',
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin]
  ring

end SinkhornBoundary
