module

public import Formalization.SinkhornBoundary.InteriorBall
public import Formalization.SinkhornBoundary.Radial

/-! ## The uniform part of Lemma 2.1 in every finite dimension -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter Metric Module
open scoped Topology ENNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {c L h r R : ℝ} {K : closure U → closure U → ℝ}

structure GaussianBounds (U : Set E) (c L h : ℝ) (K : closure U → closure U → ℝ) : Prop where
  cont : Continuous (fun z : closure U × closure U => K z.1 z.2)
  lower : ∀ x y : closure U, c * radial L h (x:E) y ≤ K x y
  upper : ∀ x y : closure U, K x y ≤ L * radial c h (x:E) y

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ballMass_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hr : 0 < r) :
    0 < volume.real (ball (0:E) r) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

namespace GaussianBounds

variable (b : GaussianBounds U c L h K) (hc : 0 < c) (hl : 0 < L) (hh : 0 < h)
  (hk : IsCompact (closure U))
include b hk

theorem int (x : closure U) : Integrable (K x) (domainVolume U) := by
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  exact (b.cont.comp ((continuous_const (y := x)).prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hc hl hh

theorem upper_row (x : closure U) : ∫ y, K x y ∂domainVolume U ≤ L * radialMass E c := by
  apply (integral_mono (b.int hk x) ((radial_local_int hk c h x).const_mul L) (b.upper x)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (radial_row U hc hh x) hl.le

theorem overlap (hr : 0 < r) (hi : InteriorBalls U r) (hs : h ≤ r) :
    ∃ p : Overlap (domainVolume U) K, p.U = L*radialMass E c ∧
      p.k*p.m = c*exp (-L*2^2)*volume.real (ball (0:E) r) := by
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  choose z hz using fun x : closure U => hi _ x.property h hh hs
  let P := fun x : closure U => (Subtype.val : closure U → E) ⁻¹' ball (z x) (h*r)
  have hd (x y : closure U) (hy : y ∈ P x) : dist (y:E) (x:E) < h := (hz x hy).2
  have hp := ballMass_pos E hr
  let p : Overlap (domainVolume U) K := {
    nonneg := fun x y => (mul_pos hc (radial_pos L hh _ _)).le.trans (b.lower x y)
    int := b.int hk
    cont := by
      intro a ha _
      have hd' : Continuous (Function.uncurry fun x y => K x y * a y) :=
        b.cont.mul (ha.comp continuous_snd)
      unfold row
      simpa only [setIntegral_univ] using
        (continuous_parametric_integral_of_continuous (μ := domainVolume U) hd' isCompact_univ)
    U := L*radialMass E c
    Upos := mul_pos hl (radial_mass_pos E hc)
    upper := b.upper_row hc hl hh hk
    P := P
    meas := fun _ => measurable_subtype_coe measurableSet_ball
    finite := fun _ => measure_ne_top _ _
    m := h^finrank ℝ E * volume.real (ball (0:E) r)
    mpos := by positivity
    mass := fun x => domain_ball hh (fun _ hy => (hz x hy).1)
    k := c*(exp (-L*2^2)/h^finrank ℝ E)
    kpos := by positivity
    lower := by
      intro x t ht y hy
      have ht' : dist (t:E) (x:E) < h := by
        rcases ht with rfl|ht
        · rwa [dist_self]
        · exact hd x t ht
      apply le_trans _ (b.lower t y)
      apply mul_le_mul_of_nonneg_left (radial_min hl hh _) hc.le
      exact (dist_triangle_right _ _ (x:E)).trans (by linarith [hd x y hy]) }
  refine ⟨p,rfl,?_⟩
  change c*(exp (-L*2^2)/h^finrank ℝ E)*(h^finrank ℝ E * _) = _
  field_simp

theorem tight (hr : 0 ≤ R) :
    TightRows (domainVolume U) K (L*exp (-(c/2)*R^2) * radialMass E (c/2))
      (c*exp (-L*(2*R)^2)/L) := by
  intro x
  let S := ball x (R*h)
  let A := L*exp (-(c/2)*R^2)
  have ha : 0 < A := by unfold A; positivity
  have hm : MeasurableSet S := measurableSet_ball
  refine ⟨S, hm, ?_, fun y hy t ht => ?_⟩
  · have hi := (radial_local_int hk (c/2) h x).const_mul A
    apply (setIntegral_mono_on (b.int hk x).integrableOn hi.integrableOn hm.compl ?_).trans
    · apply (setIntegral_le_integral hi (.of_forall fun y =>
        (mul_pos ha (radial_pos _ hh _ _)).le)).trans
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (radial_row U (half_pos hc) hh x) ha.le
    intro y hy
    have hd : R*h ≤ dist (x:E) (y:E) := by
      rw [dist_comm]
      exact not_lt.mp hy
    apply (b.upper x y).trans
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (radial_tail hc hh hr hd) hl.le
  have hy' : dist (y:E) (x:E) < R*h := hy
  have ht' : dist (t:E) (x:E) < R*h := ht
  have hd : dist (y:E) (t:E) ≤ (2*R)*h := (dist_triangle_right _ _ (x:E)).trans (by linarith)
  have hub := (b.upper x t).trans (mul_le_mul_of_nonneg_left (radial_max hc hh _ _) hl.le)
  have hlb := (mul_le_mul_of_nonneg_left (radial_min hl hh hd) hc.le).trans (b.lower y t)
  apply (mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ c*exp (-L*(2*R)^2)/L)).trans
  exact (show c*exp (-L*(2*R)^2)/L*(L*(1/h^finrank ℝ E)) =
    c*(exp (-L*(2*R)^2)/h^finrank ℝ E) by field_simp).trans_le hlb

end GaussianBounds

theorem tail_radius {B ε : ℝ} (hc : 0 < c) (hb : 0 < B) (he : 0 < ε) :
    ∃ R ≥ 0, exp (-(c/2)*R^2)*B ≤ ε := by
  let R := √(|log (ε/B)|/(c/2))
  have hR : R^2 = |log (ε/B)|/(c/2) := sq_sqrt (by positivity)
  refine ⟨R,sqrt_nonneg _,?_⟩
  rw [← le_div_iff₀ hb,← le_log_iff_exp_le (div_pos he hb),hR,neg_mul,
    mul_div_cancel₀ _ (half_pos hc).ne']
  exact neg_abs_le _

/-- The constants are independent of the kernel and the scale. Functions
are defined on the closure; all rows use Lebesgue measure on `U`. -/
theorem domain_scaling (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : RegularBoundary U) (hc : 0 < c) (hl : 0 < L)
    {ρ : closure U → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) :
    ∃ r > 0, ∃ A > 0, ∃ B ≥ A, ∀ h : ℝ, 0 < h → h ≤ r →
      ∀ K, GaussianBounds U c L h K →
        ∃ a, Scales (domainVolume U) K ρ a ∧ (∀ x, A ≤ a x ∧ a x ≤ B) ∧
          ∀ b, Scales (domainVolume U) K ρ b → b = a := by
  have hk := hb.isCompact_closure
  let := isCompact_iff_compactSpace.mp hk
  let : Nonempty (closure U) := hn.closure.to_subtype
  obtain ⟨r,hr,hi⟩ := interior_balls ho hk hd
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hρ.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hρ.continuousOn
  obtain ⟨ε,he,ht⟩ := uniform_scaling (X := closure U)
    (mul_pos (mul_pos hc (exp_pos (-L*2^2))) (ballMass_pos E hr)) (hp u) (ρ v) (L*radialMass E c)
  obtain ⟨R,hR,ht'⟩ := tail_radius hc (mul_pos hl (radial_mass_pos E (half_pos hc))) he
  obtain ⟨A,hA,B,hB,h⟩ := ht (c*exp (-L*(2*R)^2)/L) (by positivity)
  refine ⟨r,hr,A,hA,B,hB,fun t ht₀ hs K b => ?_⟩
  obtain ⟨p,h₁,h₂⟩ := b.overlap hc hl ht₀ hk hr hi hs
  have htight : TightRows (domainVolume U) K ε (c*exp (-L*(2*R)^2)/L) := by
    intro x
    obtain ⟨S,hS,hm,hk'⟩ := b.tight hc hl ht₀ hk hR x
    exact ⟨S,hS,hm.trans (by linarith only [ht']),hk'⟩
  obtain ⟨a,ha,hbox⟩ := h _ _ ρ p h₁.le h₂.ge htight hρ
    (fun x => hu (mem_univ x)) (fun x => hv (mem_univ x))
  refine ⟨a,ha,hbox,fun d hd' => ?_⟩
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hd'.cont.continuousOn
  exact p.unique hρ (hp u) (fun x => hu (mem_univ x)) hd' ha
    ⟨d w,fun x => hw (mem_univ x)⟩ ⟨B,fun x => (hbox x).2⟩

theorem interval_regular {a b : ℝ} (hab : a < b) : RegularBoundary (Ioo a b) := by
  intro p hp
  rw [frontier_Ioo hab] at hp
  rcases hp with hp|hp
  · change p = a at hp
    subst p
    refine ⟨fun x => id x-a,by fun_prop,?_,?_⟩
    · rw [fderiv_sub_const (f := id),fderiv_id]
      intro h
      have := DFunLike.congr_fun h (1:ℝ)
      simp at this
    · filter_upwards [gt_mem_nhds hab] with x hx
      exact ⟨fun h => sub_pos.mpr h.1,fun h => ⟨sub_pos.mp h,hx⟩⟩
  · rw [mem_singleton_iff] at hp
    subst p
    refine ⟨fun x => b-id x,by fun_prop,?_,?_⟩
    · rw [fderiv_const_sub (f := id),fderiv_id]
      intro h
      have := DFunLike.congr_fun h (1:ℝ)
      simp at this
    · filter_upwards [lt_mem_nhds hab] with x hx
      exact ⟨fun h => sub_pos.mpr h.2,fun h => ⟨hx,sub_pos.mp h⟩⟩

theorem interval_gaussian_bounds {a b : ℝ} (hab : a < b) (hc : 0 < c) (hl : 0 < L)
    {ρ : closure (Ioo a b) → ℝ} (hρ : Continuous ρ) (hp : ∀ x, 0 < ρ x) :
    ∃ r > 0, ∃ A > 0, ∃ B ≥ A, ∀ h : ℝ, 0 < h → h ≤ r →
      ∀ K, GaussianBounds (Ioo a b) c L h K →
        ∃ d, Scales (domainVolume (Ioo a b)) K ρ d ∧ (∀ x, A ≤ d x ∧ d x ≤ B) ∧
          ∀ e, Scales (domainVolume (Ioo a b)) K ρ e → e = d :=
  domain_scaling isOpen_Ioo (isBounded_Ioo a b) (nonempty_Ioo.mpr hab)
    (interval_regular hab) hc hl hρ hp

end SinkhornBoundary
