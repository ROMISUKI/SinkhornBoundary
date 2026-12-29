module

public import Formalization.SinkhornBoundary.Bregman
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! ## Density transport, including the boundary trace of the Jacobian identity -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B : ℝ}

theorem elliptic_det {A : E →L[ℝ] E} (hp : ∀ v ≠ 0, 0 < ⟪A v,v⟫) : 0 < A.det := by
  let F := fun t : ℝ => (1-t) • ContinuousLinearMap.id ℝ E + t • A
  have hF : Continuous F := by unfold F; fun_prop
  have hd : Continuous (fun t => (F t).det) := ContinuousLinearMap.continuous_det.comp hF
  have h₀ : (F 0).det = 1 := by
    simp only [F,sub_zero,one_smul,zero_smul,add_zero]
    exact LinearMap.det_id
  have h₁ : F 1 = A := by simp [F]
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn
    (show (0:ℝ) ∈ Icc (F 1).det (F 0).det by rw [h₁,h₀]; exact ⟨h,zero_le_one⟩)
  have hk : LinearMap.ker (F t).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change F t v = 0 at hv
    by_contra hne
    have hpos : 0 < ⟪F t v,v⟫ := by
      simp only [F,add_apply,smul_apply,
        ContinuousLinearMap.id_apply,inner_add_left,real_inner_smul_left]
      rcases ht.1.eq_or_lt with he|he
      · rw [← he,sub_zero,one_mul,zero_mul,add_zero,real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hne)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2)
          real_inner_self_nonneg) (mul_pos he (hp v hne))
    simp [hv] at hpos
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he) hk

theorem GradientMap.det_pos (p : GradientMap U Φ T M c L B) (x) (hx : x ∈ closure U) :
    0 < (M x).det :=
  elliptic_det fun v hv => (mul_pos p.cpos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    (p.ell _ hx v).1

variable [MeasurableSpace E] [BorelSpace E]

structure DomainDensity (U : Set E) (f : E → ℝ) : Prop where
  opened : IsOpen U
  bounded : Bornology.IsBounded U
  cont : ContinuousOn f (closure U)
  pos : ∀ x ∈ closure U, 0 < f x
  mass : ∫ x in U, f x = 1

def liftedLaw (U : Set E) (f : E → ℝ) := law (domainVolume U) univ (fun x => f x)

theorem domain_lintegral (U : Set E) (F : E → ℝ≥0∞) :
    (∫⁻ x : closure U, F x ∂domainVolume U) = ∫⁻ x in U, F x := by
  rw [← (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).lintegral_map F,
    domainVolume,map_comap_subtype_coe isClosed_closure.measurableSet,
    Measure.restrict_restrict isClosed_closure.measurableSet,inter_eq_right.mpr subset_closure]

theorem map_liftedLaw (U : Set E) (f : E → ℝ) :
    (liftedLaw U f).map Subtype.val = law volume U f := by
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs,liftedLaw,law,Measure.restrict_univ,
    withDensity_apply _ (measurable_subtype_coe hs),law,withDensity_apply _ hs,
    ← lintegral_indicator hs,← lintegral_indicator (measurable_subtype_coe hs),
    ← domain_lintegral U]
  apply lintegral_congr
  intro x
  by_cases hx : (x:E) ∈ s <;> simp [indicator,hx]

namespace DomainDensity

variable (p : DomainDensity U f)
include p

theorem ne : U.Nonempty := by
  by_contra h
  have := p.mass
  simp [not_nonempty_iff_eq_empty.mp h] at this

theorem lift : Density (domainVolume U) univ (fun x => f x) := by
  let := isCompact_iff_compactSpace.mp p.bounded.isCompact_closure
  exact ⟨isCompact_univ,(continuousOn_iff_continuous_domRestrict.mp p.cont).continuousOn,
    fun x _ => p.pos x x.property,by rw [setIntegral_univ,domain_integral U f,p.mass]⟩

theorem prob : IsProbabilityMeasure (liftedLaw U f) := by
  let := domain_finite p.bounded.isCompact_closure
  exact p.lift.prob

theorem push_lift {F : E → E} (ht : ContinuousOn F (closure U)) :
    (liftedLaw U f).map (fun x : closure U => F x) = (law volume U f).map F := by
  have ha : AEMeasurable F ((liftedLaw U f).map Subtype.val) := by
    rw [map_liftedLaw]
    exact ((ht.mono subset_closure).aemeasurable p.opened.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  exact (ha.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable).symm.trans
    (by rw [map_liftedLaw])

theorem trace_eq {k : E → ℝ} (hk : ContinuousOn k (closure U))
    (hn : ∀ x ∈ closure U, 0 ≤ k x) (he : law volume U f = law volume U k) :
    EqOn f k (closure U) := by
  have hm := p.opened.measurableSet
  have h := (withDensity_eq_iff_of_sigmaFinite
    ((p.cont.mono subset_closure).aemeasurable (μ := volume) hm).ennreal_ofReal
    ((hk.mono subset_closure).aemeasurable hm).ennreal_ofReal).mp he
  have h' : f =ᵐ[volume.restrict U] k := by
    filter_upwards [h,ae_restrict_mem hm] with x hx hx'
    have heq := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (p.pos x (subset_closure hx')).le,
      ENNReal.toReal_ofReal (hn x (subset_closure hx'))] using heq
  exact (Measure.eqOn_open_of_ae_eq h' p.opened (p.cont.mono subset_closure)
    (hk.mono subset_closure)).of_subset_closure p.cont hk subset_closure (Subset.refl _)

end DomainDensity

theorem jacobian_map (ho : IsOpen U) (ht : ContinuousOn T (closure U))
    (hd : ∀ x ∈ U, HasFDerivWithinAt T (M x) U x) (hi : InjOn T U) (g : E → ℝ) :
    (liftedLaw U (fun x => |(M x).det| * g (T x))).map (fun x : closure U => T x) =
      law volume (T '' U) g := by
  let τ := fun x : closure U => T x
  have hm : Measurable τ := (continuousOn_iff_continuous_domRestrict.mp ht).measurable
  ext s hs
  rw [Measure.map_apply hm hs,liftedLaw,law,Measure.restrict_univ,
    withDensity_apply _ (hm hs),law,withDensity_apply _ hs,
    ← lintegral_indicator hs,← lintegral_indicator (hm hs),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ho.measurableSet hd hi,
    ← domain_lintegral U]
  apply lintegral_congr
  intro x
  by_cases hx : T x ∈ s
  · rw [indicator_of_mem (show x ∈ τ ⁻¹' s from hx),indicator_of_mem hx,
      ENNReal.ofReal_mul (abs_nonneg _)]
  · rw [indicator_of_notMem (show x ∉ τ ⁻¹' s from hx),indicator_of_notMem hx,mul_zero]

theorem GradientMap.jacobian (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g) (hv : T '' U = V)
    (hp : (law volume U f).map T = law volume V g) :
    ∀ x ∈ closure U, f x = (M x).det*g (T x) := by
  have hm : MapsTo T (closure U) (closure V) := by
    rw [← hv]
    exact (mapsTo_image T U).closure_of_continuousOn p.map_cont
  have hc : ContinuousOn (fun x => |(M x).det| * g (T x)) (closure U) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn p.jac_cont).abs.mul
      (hg.cont.comp p.map_cont hm)
  have hj := jacobian_map hf.opened p.map_cont
    (fun x hx => (p.jac x (subset_closure hx)).mono subset_closure) (p.inj.mono subset_closure) g
  rw [hv,← hp,← hf.push_lift p.map_cont] at hj
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have ht : Continuous (fun x : closure U => T x) :=
    continuousOn_iff_continuous_domRestrict.mp p.map_cont
  have hi : Function.Injective (fun x : closure U => T x) :=
    fun x y h => Subtype.ext (p.inj x.property y.property h)
  have he := congrArg (Measure.map (Subtype.val : closure U → E))
    ((ht.isClosedEmbedding hi).measurableEmbedding.map_injective hj.symm)
  rw [map_liftedLaw,map_liftedLaw] at he
  intro x hx
  have h := hf.trace_eq hc (fun z hz => mul_nonneg (abs_nonneg _) (hg.pos _ (hm hz)).le) he hx
  simpa only [abs_of_pos (p.det_pos x hx)] using h

end SinkhornBoundary
