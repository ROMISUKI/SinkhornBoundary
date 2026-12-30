module

public import Formalization.SinkhornBoundary.Symmetrization
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! ## Embedded supports and separable cost differences

The images of the source need only be Borel subsets of the ambient space.
An arbitrary ambient coupling pulls back to the parameter space; this
also applies to couplings with infinite relative entropy.
-/

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

namespace SinkhornBoundary

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ σ : Measure X} {Q : Measure (X × X)} {x y : X → Y}

theorem Coupling.push (hQ : Coupling μ σ Q) (hx : Measurable x) (hy : Measurable y) :
    Coupling (μ.map x) (σ.map y) (Q.map (Prod.map x y)) := by
  have hm := hx.prodMap hy
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hQ.prob,?_,?_⟩
  · rw [← hQ.first,Measure.fst,Measure.fst,Measure.map_map measurable_fst hm,
      Measure.map_map hx measurable_fst]
    rfl
  · rw [← hQ.second,Measure.snd,Measure.snd,Measure.map_map measurable_snd hm,
      Measure.map_map hy measurable_snd]
    rfl

variable [IsProbabilityMeasure μ]

theorem coupling_diag (μ : Measure X) [IsProbabilityMeasure μ] :
    Coupling μ μ (μ.map (fun z => (z,z))) := by
  have hm : Measurable (fun z : X => (z,z)) := measurable_id.prodMk measurable_id
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    (Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
    (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id⟩

theorem lift_embedding (hx : MeasurableEmbedding x) (hy : MeasurableEmbedding y)
    {P : Measure (Y × Y)} (hP : Coupling (μ.map x) (μ.map y) P) :
    ∃ Q, Coupling μ μ Q ∧ Q.map (Prod.map x y) = P := by
  obtain ⟨u,hu,hux⟩ := hx.exists_measurable_extend measurable_id fun _ => nonempty_of_isProbabilityMeasure μ
  obtain ⟨v,hv,hvy⟩ := hy.exists_measurable_extend measurable_id fun _ => nonempty_of_isProbabilityMeasure μ
  have hp := hP.push hu hv
  rw [Measure.map_map hu hx.measurable,Measure.map_map hv hy.measurable,hux,hvy,Measure.map_id] at hp
  have hl : ∀ᵐ z ∂μ.map x, x (u z) = z := by
    have h : ∀ᵐ z ∂μ.map x, z ∈ range x :=
      (ae_map_iff hx.measurable.aemeasurable hx.measurableSet_range).mpr
        (.of_forall fun w => mem_range_self w)
    filter_upwards [h] with z hz
    obtain ⟨w,rfl⟩ := hz
    exact congrArg x (congrFun hux w)
  have hr : ∀ᵐ z ∂μ.map y, y (v z) = z := by
    have h : ∀ᵐ z ∂μ.map y, z ∈ range y :=
      (ae_map_iff hy.measurable.aemeasurable hy.measurableSet_range).mpr
        (.of_forall fun w => mem_range_self w)
    filter_upwards [h] with z hz
    obtain ⟨w,rfl⟩ := hz
    exact congrArg y (congrFun hvy w)
  refine ⟨_,hp,?_⟩
  rw [Measure.map_map (hx.measurable.prodMap hy.measurable) (hu.prodMap hv)]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [hP.left.quasiMeasurePreserving.ae hl,
    hP.right.quasiMeasurePreserving.ae hr] with z h₁ h₂
  exact Prod.ext h₁ h₂

theorem embedding_kl (hx : MeasurableEmbedding x) (hy : MeasurableEmbedding y)
    (hQ : Coupling μ μ Q) :
    klDiv (Q.map (Prod.map x y)) ((μ.map x).prod (μ.map y)) = klDiv Q (μ.prod μ) := by
  let := hQ.prob
  obtain ⟨u,hu,hux⟩ := hx.exists_measurable_extend measurable_id fun _ => nonempty_of_isProbabilityMeasure μ
  obtain ⟨v,hv,hvy⟩ := hy.exists_measurable_extend measurable_id fun _ => nonempty_of_isProbabilityMeasure μ
  have hback (P : Measure (X × X)) : (P.map (Prod.map x y)).map (Prod.map u v) = P := by
    rw [Measure.map_map (hu.prodMap hv) (hx.measurable.prodMap hy.measurable)]
    have he : Prod.map u v ∘ Prod.map x y = id := funext fun z =>
      Prod.ext (congrFun hux z.1) (congrFun hvy z.2)
    rw [he,Measure.map_id]
  rw [Measure.map_prod_map _ _ hx.measurable hy.measurable]
  apply le_antisymm (klDiv_map_le _ _ (hx.measurable.prodMap hy.measurable))
  have h := klDiv_map_le (Q.map (Prod.map x y)) ((μ.prod μ).map (Prod.map x y)) (hu.prodMap hv)
  rwa [hback,hback] at h

theorem embedding_cost (hx : MeasurableEmbedding x) (hy : MeasurableEmbedding y)
    {F : Y × Y → ℝ} (hf : Measurable F) {D : X × X → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ z, 0 ≤ D z) (he : ∀ P, Coupling μ μ P →
      (∫ z, F (Prod.map x y z) ∂P) = w + ∫ z, D z ∂P) (ε : ℝ) :
    transportCost ε F (μ.map x) (μ.map y) = ENNReal.ofReal w + transportCost ε D μ μ := by
  have hval (P) (hP : Coupling μ μ P) :
      objective ε F (μ.map x) (μ.map y) (P.map (Prod.map x y)) =
        ENNReal.ofReal w + objective ε D μ μ P := by
    rw [objective,objective,embedding_kl hx hy hP,
      integral_map (hx.measurable.prodMap hy.measurable).aemeasurable hf.aestronglyMeasurable,
      he P hP,ENNReal.ofReal_add hw (integral_nonneg hd),add_assoc]
  unfold transportCost
  simp_rw [ENNReal.add_iInf]
  apply le_antisymm
  · exact le_iInf₂ fun P hP => iInf₂_le_of_le _ (hP.push hx.measurable hy.measurable)
      (le_of_eq (hval P hP))
  · refine le_iInf₂ fun Q hQ => ?_
    obtain ⟨P,hP,rfl⟩ := lift_embedding hx hy hQ
    exact iInf₂_le_of_le P hP (le_of_eq (hval P hP).symm)

variable [MetricSpace Y]

def squaredDist (z : Y × Y) : ℝ := dist z.1 z.2 ^ 2

def euclideanCost (ε : ℝ) (ν τ : Measure Y) := transportCost ε squaredDist ν τ

def euclideanW2Sq (ν τ : Measure Y) :=
  ⨅ (P : Measure (Y × Y)) (_ : Coupling ν τ P), ENNReal.ofReal (∫ z, squaredDist z ∂P)

def euclideanBias (ε : ℝ) (ν τ : Measure Y) :=
  (euclideanCost ε ν τ).toReal - (euclideanCost ε ν ν).toReal/2 -
    (euclideanCost ε τ τ).toReal/2 - (euclideanW2Sq ν τ).toReal

omit [IsProbabilityMeasure μ] in
theorem euclideanCost_zero (ν τ : Measure Y) : euclideanCost 0 ν τ = euclideanW2Sq ν τ := by
  simp only [euclideanCost,transportCost,objective,ENNReal.ofReal_zero,zero_mul,add_zero,
    euclideanW2Sq]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
  [BorelSpace Y] [SecondCountableTopology Y]

theorem separable_cost (μ : Measure X) [IsProbabilityMeasure μ]
    (hx : Continuous x) (hy : Continuous y) (hxi : Function.Injective x)
    (hyi : Function.Injective y) {u : X → ℝ} {D : X × X → ℝ}
    (hu : Continuous u) (hc : Continuous D) (hd : ∀ z, 0 ≤ D z)
    (hz : ∀ t, D (t,t) = 0)
    (he : ∀ s t, dist (x s) (y t)^2 = dist (x t) (y t)^2 + u s - u t + D (s,t)) :
    euclideanW2Sq (μ.map x) (μ.map y) = ENNReal.ofReal (∫ t, dist (x t) (y t)^2 ∂μ) ∧
    ∀ ε, euclideanCost ε (μ.map x) (μ.map y) =
      euclideanW2Sq (μ.map x) (μ.map y) + transportCost ε D μ μ := by
  have hw := (hx.dist hy).pow 2
  let w := fun t => dist (x t) (y t)^2
  have hval (ε : ℝ) : euclideanCost ε (μ.map x) (μ.map y) =
      ENNReal.ofReal (∫ t, w t ∂μ) + transportCost ε D μ μ := by
    apply embedding_cost (hx.isClosedEmbedding hxi).measurableEmbedding
      (hy.isClosedEmbedding hyi).measurableEmbedding (by unfold squaredDist; fun_prop)
      (integral_nonneg fun t => sq_nonneg _) hd
    intro P hP
    let := hP.prob
    have i₁ : Integrable (fun z : X × X => w z.2) P := compact_int (hw.comp continuous_snd)
    have i₂ : Integrable (fun z : X × X => u z.1) P := compact_int (hu.comp continuous_fst)
    have i₃ : Integrable (fun z : X × X => u z.2) P := compact_int (hu.comp continuous_snd)
    have i₄ : Integrable (fun z : X × X => w z.2 + u z.1 - u z.2) P := (i₁.add i₂).sub i₃
    have i₅ : Integrable w μ := compact_int hw
    calc
      _ = ∫ z, w z.2 + u z.1 - u z.2 + D z ∂P :=
        integral_congr_ae (.of_forall fun z => he z.1 z.2)
      _ = _ := by
        rw [integral_add i₄ (compact_int hc),integral_sub (i₁.fun_add i₂) i₃,integral_add i₁ i₂,
          hP.integral_left (compact_int hu),hP.integral_right (compact_int hu),
          hP.integral_right i₅,add_sub_cancel_right]
  have hzero : transportCost 0 D μ μ = 0 := by
    apply le_antisymm _ bot_le
    refine iInf₂_le_of_le _ (coupling_diag μ) ?_
    have hm : Measurable (fun t : X => (t,t)) := measurable_id.prodMk measurable_id
    rw [objective,integral_map hm.aemeasurable
      hc.aestronglyMeasurable]
    simp [hz]
  have heq := hval 0
  rw [euclideanCost_zero,hzero,add_zero] at heq
  exact ⟨heq,fun ε => by rw [heq]; exact hval ε⟩

end SinkhornBoundary
