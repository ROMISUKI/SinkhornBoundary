module
public import Formalization.SinkhornBoundary.Supplement.NormalDensity

/-! Integrated layers in the original domain. The two curvature terms
have different origins: the volume element in the logarithmic layer,
and the integral of the derivative of the half-line profile. -/
@[expose] public noncomputable section
open Set Filter Topology MeasureTheory Real Metric
open scoped NNReal
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E} {k : ℕ} {r d c h : ℝ}
    {f σ : E → ℝ} {L : ℝ≥0} {g : ℝ → ℝ}

def P (U : Set E) (f : E → ℝ) := ∫ p, f p ∂surfaceMeasure U
def J (U : Set E) (f : E → ℝ) := ∫ p, curvature U p*f p ∂surfaceMeasure U
def inwardMass (U : Set E) (f : E → ℝ) := ∫ p, inward U f p ∂surfaceMeasure U
def selfWall (U : Set E) (h : ℝ) (x : E) := profile (depth U x/h)
def decayWeight (U : Set E) (c h : ℝ) (x : E) := exp (-c*(depth U x/h))
def fluxWeight (U : Set E) (f : E → ℝ) (h : ℝ) (x : E) :=
  curvature U (foot U x) * f x * flux profile (depth U x/h)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem selfWall_cont (U : Set E) (hh : 0 < h) : ContinuousOn (selfWall U h) (closure U) :=
  isProfile_profile.cont.comp ((depth_cont U).continuousOn.div_const h)
    (fun _ hx ↦ div_nonneg (depth_nn hx) hh.le)

namespace Tube
variable (u : Tube k U r)
include u

theorem scaled_first (hu : Bornology.IsBounded U) (hl : LipschitzOnWith L f (closure U))
    (hs : ContinuousOn σ (frontier U)) (hp : ∀ p ∈ frontier U, 0 < σ p)
    (hg : LocalizedWeight g) (hd : 0 < d) {V : ℝ → E → ℝ}
    (hc : ∀ h, 0 < h → ContinuousOn (V h) (closure U))
    (he : ∀ h, 0 < h → ∀ p ∈ frontier U, ∀ t ∈ Ioo 0 d,
      V h (along U p t) = g (t/(h*σ p)))
    (ht : ∀ b > (0:ℝ), ∃ R ≥ (0:ℝ), ∀ h, 0 < h → ∀ x ∈ U, b ≤ depth U x → |V h x| ≤ R*h^2) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h →
      |(∫ x in U, f x * V h x) - h*moment g 0*(∫ p, σ p*f p ∂surfaceMeasure U)| ≤ D*h^2 := by
  obtain ⟨a,ha,hr,K,hK,hk⟩ := u.density_first hu hl
  obtain ⟨R,hR,ht'⟩ := ht _ (lt_min hd ha)
  obtain ⟨A,hA,hf⟩ := domain_bound hu hl.continuousOn
  have hj : ∀ p ∈ frontier U, ∀ t ∈ seg (min d a),
      |volumeWeight U f (p,t) - f p - 0*t| ≤ K*t^(0+1:ℕ) := by
    intro p hp t h
    simpa using hk p hp t ⟨h.1,h.2.trans (min_le_right _ _)⟩
  have hE (h : ℝ) (hh : 0 < h) (p) (hp' : p ∈ frontier U) (t : ℝ) (ht : t ∈ Ioo 0 (min d a)) :
      jac U p t*(f (along U p t) * V h (along U p t)) =
        volumeWeight U f (p,t)*g (t/(h*σ p)) := by
    rw [he h hh p hp' t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩,← mul_assoc]
    rfl
  have hT (h : ℝ) (hh : 0 < h) (x) (hx : x ∈ U) (hx' : min d a ≤ depth U x) :
      |f x*V h x| ≤ A*R*h^2 := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (hf x (subset_closure hx)) (ht' h hh x hx hx') (abs_nonneg _) hA.le
  have h := u.expansion (m := 0) (W := volumeWeight U f) (b := fun _ ↦ 0)
    (lt_min hd ha) ((min_le_right _ _).trans_lt hr) hu
    (u.layer_cont ((min_le_right _ _).trans_lt hr) hl.continuousOn)
    (hl.continuousOn.mono frontier_subset_closure) continuousOn_const hs hp hg hK hj
    (F := fun h x ↦ f x*V h x) (fun h hh ↦ hl.continuousOn.mul (hc h hh))
    hE (mul_nonneg hA.le hR) hT
  simpa [layerPoly] using h

theorem decay_mass (hu : Bornology.IsBounded U) (hc : 0 < c) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h → h ≤ 1 → (∫ x in U, decayWeight U c h x) ≤ D*h := by
  have he : ∀ h, 0 < h → ∀ p ∈ frontier U, ∀ t ∈ Ioo 0 r,
      decayWeight U c h (along U p t) = exp (-c*(t/(h*1))) := by
    intro h hh p hp t ht
    rw [decayWeight,(u.inverse p hp t (by rw [abs_of_pos ht.1]; exact ht.2)).2,mul_one]
  obtain ⟨D,hD,h⟩ := u.scaled_first (σ := fun _ ↦ 1) (f := fun _ ↦ 1) hu
    (LipschitzWith.const 1).lipschitzOnWith continuousOn_const (fun _ _ ↦ one_pos)
    (exp_local hc) u.pos (V := decayWeight U c)
    (fun h _ ↦ (Real.continuous_exp.comp
      ((continuous_const (y := -c)).mul ((depth_cont U).div_const h))).continuousOn)
    he (fun b hb ↦ by
      obtain ⟨R,hR,ht⟩ := (exp_local hc).tail hb 2
      exact ⟨R,hR,fun h hh x _ hx ↦ ht h hh _ hx⟩)
  let a := moment (fun s ↦ exp (-c*s)) 0 * (∫ _ : E, (1:ℝ) ∂surfaceMeasure U)
  refine ⟨D+|a|,by positivity,fun t ht ht' ↦ ?_⟩
  have hh := (abs_le.mp (h t ht)).2
  simp only [one_mul,mul_assoc] at hh
  change (∫ x in U, decayWeight U c t x) - t*a ≤ D*t^2 at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (le_abs_self a) ht.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le ht') hD]

theorem self_log (hu : Bornology.IsBounded U)
    (hf : ∀ x ∈ closure U, ContDiffAt ℝ 2 f x) :
    ∃ D ≥ (0:ℝ), ∀ h : ℝ, 0 < h →
      |(∫ x in U, f x * log (selfWall U h x)) -
        (h*C*P U f + h^2*C₁*(inwardMass U f - J U f))| ≤ D*h^3 := by
  have hc : ContinuousOn f (closure U) := fun _ hx ↦ (hf _ hx).continuousAt.continuousWithinAt
  obtain ⟨d,hd,hr,K,hK,hk⟩ := u.density_second hu hf
  obtain ⟨A,hA,ha⟩ := domain_bound hu hc
  obtain ⟨R,hR,ht⟩ := log_local.tail hd 3
  have hi : Integrable (inward U f) (surfaceMeasure U) := by
    rw [← u.area_eq]; exact u.area_int (u.inward_cont fun _ hp ↦ hf _ hp.1)
  have hj : Integrable (fun p ↦ curvature U p*f p) (surfaceMeasure U) := by
    rw [← u.area_eq]
    exact u.area_int (u.curvature_continuous.mul (hc.mono frontier_subset_closure))
  have hs : (∫ p, densitySlope U f p ∂surfaceMeasure U) = inwardMass U f - J U f :=
    integral_sub hi hj
  have h := u.expansion (m := 1) (W := volumeWeight U f) (σ := fun _ ↦ 1) hd hr hu
    (u.layer_cont hr hc) (hc.mono frontier_subset_closure)
    (u.slope_cont fun _ hp ↦ hf _ hp.1) continuousOn_const (fun _ _ ↦ one_pos) log_local hK hk
    (F := fun h x ↦ f x*log (selfWall U h x)) (fun h hh ↦ hc.mul
      (log_local.1.comp ((depth_cont U).continuousOn.div_const h)
        (fun _ hx ↦ div_nonneg (depth_nn hx) hh.le)))
    (by
      intro h hh p hp t ht
      rw [selfWall,(u.inverse p hp t (by rw [abs_of_pos ht.1]; exact ht.2.trans hr)).2,
        mul_one,← mul_assoc]
      rfl)
    (mul_nonneg hA.le hR) (by
      intro h hh x hx hx'
      rw [abs_mul,mul_assoc]
      exact mul_le_mul (ha x (subset_closure hx)) (ht h hh _ hx') (abs_nonneg _) hA.le)
  simp only [layerPoly,one_mul,one_pow,hs] at h
  exact h

theorem curvature_flux (hu : Bornology.IsBounded U) (hl : LipschitzOnWith L f (closure U)) :
    ∃ a > 0, a < r ∧ ∀ d : ℝ, 0 < d → d ≤ a → ∃ D ≥ (0:ℝ), ∀ h, 0 < h →
      |h/4*(∫ x in slab U (Ioo 0 d), fluxWeight U f h x) - h^2/8 * J U f| ≤ D*h^3 := by
  obtain ⟨a,ha,hr,K,hK,hk⟩ := u.density_first hu hl
  obtain ⟨B,hB,hb⟩ := u.frontier_bound u.curvature_continuous
  refine ⟨a,ha,hr,fun d hd hd' ↦ ?_⟩
  let W := fun z : E × ℝ ↦ curvature U z.1 * volumeWeight U f z
  have hrd := hd'.trans_lt hr
  have hw : ContinuousOn W (frontier U ×ˢ Icc 0 d) :=
    (u.curvature_continuous.comp (continuousOn_fst (s := frontier U ×ˢ Icc (0:ℝ) d))
      (fun _ hz ↦ hz.1)).mul
      (u.layer_cont hrd hl.continuousOn)
  obtain ⟨D,hD,he⟩ := u.slab_expansion (m := 0) (σ := fun _ ↦ 1) (b := fun _ ↦ 0)
    (a := fun p ↦ curvature U p*f p) hd hrd hw
    (u.curvature_continuous.mul (hl.continuousOn.mono frontier_subset_closure))
    continuousOn_const continuousOn_const (fun _ _ ↦ one_pos) flux_local (mul_nonneg hB.le hK) (by
      intro p hp t ht
      dsimp only [W]
      rw [zero_mul,sub_zero,← mul_sub,abs_mul,pow_one,mul_assoc]
      exact mul_le_mul (hb p hp) (hk p hp t ⟨ht.1,ht.2.trans hd'⟩) (abs_nonneg _) hB.le)
  refine ⟨D/4,by positivity,fun h hh ↦ ?_⟩
  have hh' := he h hh (fluxWeight U f h) (by
    intro p hp t ht
    obtain ⟨h₁,h₂⟩ := u.inverse p hp t (by rw [abs_of_pos ht.1]; exact ht.2.trans hrd)
    rw [fluxWeight,h₁,h₂,mul_one]
    dsimp only [W,volumeWeight]
    ring)
  simp only [layerPoly,one_mul,mul_zero,integral_zero,add_zero,flux_moment] at hh'
  rw [show h^2/8*J U f = h/4*(h*(1/2)*J U f) by ring,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < h/4)]
  exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ h/4)).trans_eq (by ring)

end Tube
end SinkhornBoundary.Collar
