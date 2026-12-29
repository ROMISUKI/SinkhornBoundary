module

public import Formalization.SinkhornBoundary.Plan
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! ## Coordinate changes on the full space of probability couplings

An inverse is only needed almost everywhere. Applying data processing
in both directions also covers singular couplings and infinite KL.
-/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {μ σ τ : Measure ℝ} {Q : Measure (ℝ × ℝ)} {x y : ℝ → ℝ}

structure Reversible (μ σ : Measure ℝ) (x : ℝ → ℝ) : Prop where
  meas : Measurable x
  push : μ.map x = σ
  inverse : ∃ u : ℝ → ℝ, Measurable u ∧ ∀ᵐ z ∂μ, u (x z) = z

theorem Coupling.map (hQ : Coupling μ σ Q) (hx : Measurable x) (hy : Measurable y) :
    Coupling (μ.map x) (σ.map y) (Q.map (Prod.map x y)) := by
  let := hQ.prob
  have hm := hx.prodMap hy
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hQ.prob, ?_, ?_⟩
  · rw [← hQ.first, Measure.fst, Measure.fst, Measure.map_map measurable_fst hm,
      Measure.map_map hx measurable_fst]
    rfl
  · rw [← hQ.second, Measure.snd, Measure.snd, Measure.map_map measurable_snd hm,
      Measure.map_map hy measurable_snd]
    rfl

theorem Coupling.prod (μ σ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] :
    Coupling μ σ (μ.prod σ) := ⟨inferInstance, Measure.fst_prod, Measure.snd_prod⟩

theorem Coupling.diagonal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Coupling μ μ (μ.map (fun x => (x,x))) := by
  have hm : Measurable (fun z : ℝ => (z,z)) := measurable_id.prodMk measurable_id
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
    (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id⟩

theorem transport_finite (ε : ℝ) (D : ℝ × ℝ → ℝ) (μ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] :
    transportCost ε D μ σ ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (iInf₂_le (μ.prod σ) (Coupling.prod μ σ))
  simp [objective]

namespace Reversible

variable (hx : Reversible μ σ x) (hy : Reversible μ τ y)

include hx in
theorem reverse : ∃ u, Reversible σ μ u ∧ (∀ᵐ z ∂μ, u (x z) = z) ∧ ∀ᵐ z ∂σ, x (u z) = z := by
  obtain ⟨u, hu, hi⟩ := hx.inverse
  have hr : ∀ᵐ z ∂σ, x (u z) = z := by
    rw [← hx.push]
    apply (ae_map_iff hx.meas.aemeasurable (measurableSet_eq_fun (hx.meas.comp hu) measurable_id)).mpr
    exact hi.mono fun z hz => congrArg x hz
  refine ⟨u, ⟨hu, ?_, x, hx.meas, hr⟩, hi, hr⟩
  rw [← hx.push, Measure.map_map hu hx.meas, Measure.map_congr (show u ∘ x =ᵐ[μ] id from hi),
    Measure.map_id]

include hx hy

theorem coupling (hQ : Coupling μ μ Q) : Coupling σ τ (Q.map (Prod.map x y)) := by
  rw [← hx.push, ← hy.push]
  exact hQ.map hx.meas hy.meas

theorem lift (hQ : Coupling σ τ Q) :
    ∃ P, Coupling μ μ P ∧ P.map (Prod.map x y) = Q := by
  obtain ⟨u, hu, _, hxu⟩ := hx.reverse
  obtain ⟨v, hv, _, hyv⟩ := hy.reverse
  have hP := hQ.map hu.meas hv.meas
  rw [hu.push, hv.push] at hP
  refine ⟨_, hP, ?_⟩
  rw [Measure.map_map (hx.meas.prodMap hy.meas) (hu.meas.prodMap hv.meas)]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [hQ.left.quasiMeasurePreserving.ae hxu,
    hQ.right.quasiMeasurePreserving.ae hyv] with z hz hz'
  exact Prod.ext hz hz'

theorem kl [IsProbabilityMeasure μ] (hQ : Coupling μ μ Q) :
    klDiv (Q.map (Prod.map x y)) (σ.prod τ) = klDiv Q (μ.prod μ) := by
  let := hQ.prob
  obtain ⟨u, hu, hi⟩ := hx.inverse
  obtain ⟨v, hv, hj⟩ := hy.inverse
  have hback {P : Measure (ℝ × ℝ)} (hP : Coupling μ μ P) :
      (P.map (Prod.map x y)).map (Prod.map u v) = P := by
    rw [Measure.map_map (hu.prodMap hv) (hx.meas.prodMap hy.meas)]
    apply Eq.trans _ Measure.map_id
    apply Measure.map_congr
    filter_upwards [hP.left.quasiMeasurePreserving.ae hi,
      hP.right.quasiMeasurePreserving.ae hj] with z hz hz'
    exact Prod.ext hz hz'
  rw [← hx.push, ← hy.push, Measure.map_prod_map _ _ hx.meas hy.meas]
  apply le_antisymm (klDiv_map_le _ _ (hx.meas.prodMap hy.meas))
  have ht := klDiv_map_le (Q.map (Prod.map x y)) ((μ.prod μ).map (Prod.map x y)) (hu.prodMap hv)
  rwa [hback hQ, hback (Coupling.prod μ μ)] at ht

theorem transport [IsProbabilityMeasure μ] (ε : ℝ) {D : ℝ × ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (he : ∀ P, Coupling μ μ P → (0 ≤ᵐ[P] D) ∧
      (∫ z, squareCost (Prod.map x y z) ∂P) = w + ∫ z, D z ∂P) :
    entropicCost ε σ τ = ENNReal.ofReal w + transportCost ε D μ μ := by
  have hval (P) (hP : Coupling μ μ P) :
      objective ε squareCost σ τ (P.map (Prod.map x y)) =
        ENNReal.ofReal w + objective ε D μ μ P := by
    rw [objective, objective, hx.kl hy hP,
      integral_map (hx.meas.prodMap hy.meas).aemeasurable
        (show AEStronglyMeasurable squareCost _ by unfold squareCost; fun_prop),
      (he P hP).2, ENNReal.ofReal_add hw (integral_nonneg_of_ae (he P hP).1), add_assoc]
  unfold entropicCost transportCost
  simp_rw [ENNReal.add_iInf]
  apply le_antisymm
  · refine le_iInf₂ fun P hP => ?_
    exact iInf₂_le_of_le _ (hx.coupling hy hP) (le_of_eq (hval P hP))
  · refine le_iInf₂ fun Q hQ => ?_
    obtain ⟨P, hP, rfl⟩ := hx.lift hy hQ
    exact iInf₂_le_of_le P hP (le_of_eq (hval P hP).symm)

end Reversible
end SinkhornBoundary
