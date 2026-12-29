module

public import Formalization.SinkhornBoundary.TrialRows

/-! ## Surface law for the centered cross and self costs -/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter
open scoped Topology NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E}
  {v : ℝ → E → ℝ} {c B L r h : ℝ} {k : ℕ} {K D : ℝ≥0}

theorem WallMetric.amplitude_pos (m : WallMetric U M c) (hf : DomainDensity U f)
    (x : E) (hx : x ∈ closure U) : 0 < bulkAmplitude f M x :=
  mul_pos (sqrt_pos.mpr (hf.pos x hx)) (sqrt_pos.mpr (sqrt_pos.mpr (m.positive _ hx).det_pos))

theorem WallMetric.trial_bounds (m : WallMetric U M c) (hf : DomainDensity U f)
    (hl : LipschitzOnWith D f (closure U)) {σ : E → ℝ} (l : NormalLayer U σ r v) :
    ∃ b > 0, ∀ h, 0 < h →
      Continuous (wallTrial U (bulkScale U f M) v h) ∧
      ∀ x : closure U, b ≤ wallTrial U (bulkScale U f M) v h x := by
  obtain ⟨_,ha⟩ := m.amplitude_lip hf hl
  obtain ⟨x,hx,hmin⟩ := hf.bounded.isCompact_closure.exists_isMinOn
    (hf.ne.mono subset_closure) ha.continuousOn
  obtain ⟨b,hb,hv⟩ := l.lower
  refine ⟨bulkAmplitude f M x*b,mul_pos (m.amplitude_pos hf x hx) hb,fun h hh =>
    ⟨?_,fun y => mul_le_mul (hmin y.property) (hv h hh y) hb.le (m.amplitude_pos hf _ y.property).le⟩⟩
  exact (continuousOn_iff_continuous_domRestrict.mp ha.continuousOn).mul
    ((l.cont _ hh).comp continuous_subtype_val)

theorem TransportChord.surface_trial (p : TransportChord U T M c K) (q : Tube U k r)
    (hf : DomainDensity U f) (l : NormalLayer U (wallLength U M) r v)
    (hl : LipschitzOnWith D f (closure U)) :
    ∃ A ≥ 0, ∃ J ≥ 0, ∀ h, 0 < h →
      let a := bulkScale U f M
      let b := wallTrial U a v h
      let P := chordKernel U T h
      (∫ x, (b x*row (domainVolume U) P b x - f x)^2 ∂domainVolume U) ≤ A*h^2 ∧
      |trialValue U f P b a - 2*C*h*normalMass U f (wallLength U M)| ≤ J*h^2 := by
  obtain ⟨A,hA,B,hB,he⟩ := p.freeze q hf l hl
  obtain ⟨J,hJ,hg⟩ := l.log_first q hf hl
  let := domain_finite hf.bounded.isCompact_closure
  refine ⟨A^2*(domainVolume U).real univ,by positivity,B+2*J,by positivity,fun h hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := he h hh
  constructor
  · apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C := (A*h)^2) ?_).trans_eq (by ring)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h₁ x) 2
  dsimp only [trialValue]
  rw [wallTrial_log (b := bulkScale U f M) (fun x => p.metric.amplitude_pos hf x x.property),abs_le]
  change |(∫ x, wallTrial U (bulkScale U f M) v h x *
    row (domainVolume U) (chordKernel U T h) (wallTrial U (bulkScale U f M) v h) x ∂domainVolume U) -
    ∫ x in U, f x| ≤ _ at h₂
  constructor <;> linarith only [abs_le.mp h₂,abs_le.mp (hg h hh)]

theorem GradientMap.cross_surface [Nontrivial E] (p : GradientMap U Φ T M c L B)
    (hf : DomainDensity U f) (hg : DomainDensity V g) (hr : RegularBoundary U)
    (hl : LipschitzOnWith D f (closure U)) (hv : T '' U = V)
    (hp : (law volume U f).map T = law volume V g) :
    ∃ A ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      |domainF h U V f g - 2*C*h*normalMass U f (wallLength U M)| ≤ A*h^2 := by
  obtain ⟨r,q⟩ := hr.tube hf.opened hf.bounded hf.ne
  have t := p.transportChord hf.opened hf.ne
  have l := t.metric.layer q
  have q' := q.shrink (half_pos q.pos) (half_le_self q.pos.le)
  obtain ⟨m,hm,ht⟩ := t.metric.trial_bounds hf hl l
  obtain ⟨A,hA,J,hJ,hs⟩ := t.surface_trial q' hf l hl
  obtain ⟨F,hF,R,hR,he⟩ := p.highF hf hg hr hv hp hm
  refine ⟨F+R*A+J,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with h hh h₀
  have h' : 0 < h := hh
  obtain ⟨_,_,_,_,hi⟩ := h₀
  obtain ⟨h₁,h₂⟩ := hi _ (ht h h').1 (ht h h').2
  rw [chord_kernel_cross U Φ T h'] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := hs h h'
  have hu := h₂.trans (mul_le_mul_of_nonneg_left h₃ hR.le)
  rw [abs_le]
  constructor <;> linarith only [h₁,hu,abs_le.mp h₄,mul_nonneg hF (sq_nonneg h),
    mul_nonneg (mul_nonneg hR.le hA) (sq_nonneg h)]

theorem Tube.unit_mass (q : Tube U k r) (f : E → ℝ) :
    normalMass U f (wallLength U unitField) = surfaceMass U f := by
  apply integral_congr_ae
  filter_upwards [surface_ae U] with p hp
  rw [q.unit_length p hp,mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bulkScale_unit (U : Set E) (f : E → ℝ) :
    bulkScale U f unitField = fun x : closure U => √(f x) := funext fun x => bulkAmplitude_unit f x

theorem DomainDensity.self_surface [Nontrivial E] (hf : DomainDensity U f) (hr : RegularBoundary U)
    (hl : LipschitzOnWith D f (closure U)) :
    ∃ A ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      |domainF h U U f f - 2*C*h*surfaceMass U f| ≤ A*h^2 := by
  obtain ⟨r,q⟩ := hr.tube hf.opened hf.bounded hf.ne
  obtain ⟨m,hm,ht⟩ := (unitField_metric U).trial_bounds hf hl q.unit_layer
  obtain ⟨A,hA,J,hJ,hs⟩ := (unit_chord U).surface_trial q hf q.unit_layer hl
  obtain ⟨R,hR,he⟩ := hf.self_trial hr hm
  refine ⟨R*A+J,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with h hh hi
  have h' : 0 < h := hh
  obtain ⟨h₁,h₂⟩ := hi _ (ht h h').1 (ht h h').2
  rw [chord_kernel_self U h',← bulkScale_unit U f] at h₁
  rw [chord_kernel_self U h',← bulkScale_unit U f] at h₂
  obtain ⟨h₃,h₄⟩ := hs h h'
  rw [q.unit_mass] at h₄
  have hu := h₂.trans (mul_le_mul_of_nonneg_left h₃ hR.le)
  rw [abs_le]
  constructor <;> linarith only [h₁,hu,abs_le.mp h₄,mul_nonneg (mul_nonneg hR.le hA) (sq_nonneg h)]

end SinkhornBoundary
