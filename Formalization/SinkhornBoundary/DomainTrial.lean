module

public import Formalization.SinkhornBoundary.DomainScaling
public import Formalization.SinkhornBoundary.RadialPSD
public import Formalization.SinkhornBoundary.LogGain

/-! ## Uniform trial stability on a bounded domain -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Metric Module

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {r h c L m : ℝ}

theorem radial_row_lower (hk : IsCompact (closure U)) (hi : InteriorBalls U r)
    (hl : 0 < L) (hh : 0 < h) (hs : h ≤ r) (x : closure U) :
    exp (-L)*volume.real (ball (0:E) r) ≤ ∫ y : closure U, radial L h (x:E) y ∂domainVolume U := by
  let := domain_finite hk
  obtain ⟨z,hz⟩ := hi x x.property h hh hs
  let S := (Subtype.val : closure U → E) ⁻¹' ball z (h*r)
  have hm : MeasurableSet S := measurable_subtype_coe measurableSet_ball
  have hv : (domainVolume U).real S = h^finrank ℝ E * volume.real (ball (0:E) r) :=
    domain_ball hh (fun _ hy => (hz hy).1)
  have hj := radial_local_int hk L h x
  apply le_trans _ (setIntegral_le_integral (s := S) hj (.of_forall fun y =>
    (radial_pos _ hh _ _).le))
  have he : exp (-L)*volume.real (ball (0:E) r) =
      ∫ _ in S, exp (-L)/h^finrank ℝ E ∂domainVolume U := by
    rw [setIntegral_const,hv,smul_eq_mul]; field_simp
  rw [he]
  refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hj.integrableOn hm ?_
  intro y hy
  have hd : dist (x:E) (y:E) ≤ 1*h := by
    rw [one_mul,dist_comm]; exact (mem_ball.mp (hz hy).2).le
  simpa using radial_min hl hh hd

theorem domain_trial (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : RegularBoundary U) (hc : 0 < c) (hl : 0 < L) (hm : 0 < m)
    {ρ : closure U → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) :
    ∃ r > 0, ∃ B > 0, ∀ h : ℝ, 0 < h → h ≤ r →
      ∀ K, GaussianBounds U c L h K → (∀ x y, K x y = K y x) →
      ∃ a, Scales (domainVolume U) K ρ a ∧
        ∀ b : closure U → ℝ, Continuous b → (∀ x, m ≤ b x) →
          0 ≤ trialGain (domainVolume U) K ρ a b ∧
          trialGain (domainVolume U) K ρ a b ≤
            B * ∫ x, (b x * row (domainVolume U) K b x - ρ x)^2 ∂domainVolume U := by
  have hk := hb.isCompact_closure
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  obtain ⟨r,hr,hi⟩ := interior_balls ho hk hd
  obtain ⟨s,hs,A,hA,_,_,hu⟩ := domain_scaling ho hb hn hd hc hl hρ hp
  let δ := exp (-L)*volume.real (ball (0:E) r)
  have hδ : 0 < δ := mul_pos (exp_pos _) (ballMass_pos E hr)
  let M := min A m
  have hM : 0 < M := lt_min hA hm
  refine ⟨min r s,lt_min hr hs,2/(c*M^2*δ),by positivity,fun t ht hts K b hsym => ?_⟩
  obtain ⟨a,ha,hbox,_⟩ := hu t ht (le_min_iff.mp hts).2 K b
  refine ⟨a,ha,fun d hdc hdp => ?_⟩
  let J := fun x y : closure U => radial L t (x:E) y
  have p : CompactKernel univ K := ⟨isCompact_univ,b.cont.continuousOn,
    fun x _ y _ => (mul_pos hc (radial_pos L ht _ _)).le.trans (b.lower x y),
    fun x _ y _ => hsym x y⟩
  have j : CompactKernel univ J := ⟨isCompact_univ,by unfold J radial; fun_prop,
    fun _ _ _ _ => (radial_pos _ ht _ _).le,fun x _ y _ => by unfold J radial; rw [dist_comm]⟩
  have hj : PositiveKernel ((domainVolume U).restrict univ) J :=
    radial_positiveKernel measurable_subtype_coe hl ht
  have hw (x : closure U) (_ : x ∈ (univ : Set (closure U))) :
      δ ≤ ∫ y in univ, J x y ∂domainVolume U := by
    rw [setIntegral_univ]
    exact radial_row_lower hk hi hl ht (le_min_iff.mp hts).1 x
  have h := p.trial_minorant j hj hc hδ hw (fun x _ y _ => b.lower x y) hρ.continuousOn
    ha.cont.continuousOn hdc.continuousOn hM
    (fun x _ => (min_le_left _ _).trans (hbox x).1) (fun x _ => (min_le_right _ _).trans (hdp x))
    (fun x _ => by rw [Measure.restrict_univ]; exact ha.eq x)
  simp only [Measure.restrict_univ,CompactKernel.defect] at h
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end SinkhornBoundary
