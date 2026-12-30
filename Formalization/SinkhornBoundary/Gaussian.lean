module

public import Formalization.SinkhornBoundary.Scaling
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! ## Gaussian rows on intervals and the half-line

`G` uses the variance 1/2 convention of the manuscript. Outside the
domain we evaluate the row at the nearest endpoint. The measure in the
integral is always restricted Lebesgue measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace SinkhornBoundary

def G (r : ℝ) := exp (-(r^2)) / √π
def gaussian (h x y : ℝ) := G ((x-y)/h) / h

variable {h x y : ℝ}

theorem G_pos (r : ℝ) : 0 < G r := by unfold G; positivity
theorem gaussian_pos (hh : 0 < h) (x y : ℝ) : 0 < gaussian h x y :=
  div_pos (G_pos _) hh

@[simp] theorem gaussian_one (x y : ℝ) : gaussian 1 x y = G (x-y) := by simp [gaussian]

theorem G_cont : Continuous G := by unfold G; fun_prop

theorem gaussian_cont (h : ℝ) : Continuous (fun xy : ℝ × ℝ => gaussian h xy.1 xy.2) := by
  unfold gaussian G
  fun_prop

theorem gaussian_symm (h x y : ℝ) : gaussian h x y = gaussian h y x := by
  unfold gaussian G
  rw [div_pow, div_pow, sub_sq_comm]

theorem gaussian_mono (hh : 0 < h) {x y z w : ℝ} (hd : |x-y| ≤ |z-w|) :
    gaussian h z w ≤ gaussian h x y := by
  unfold gaussian G
  rw [div_pow, div_pow]
  have := sq_le_sq.mpr hd
  gcongr

theorem gaussian_formula (h x y : ℝ) :
    gaussian h x y = exp (-(1/h^2) * (x-y)^2) / (√π*h) := by
  unfold gaussian G
  rw [div_pow, show -((x-y)^2/h^2) = -(1/h^2)*(x-y)^2 by ring]
  ring

theorem int_gaussian (hh : 0 < h) (x : ℝ) : Integrable (gaussian h x) := by
  have hi := integrable_exp_neg_mul_sq (show 0 < 1 / h^2 by positivity)
  have ht := (integrable_comp_sub_left _ x (μ := volume)).mpr hi
  change Integrable (fun y => gaussian h x y)
  simp_rw [gaussian_formula]
  exact ht.div_const _

theorem mass_gaussian (hh : 0 < h) (x : ℝ) : ∫ y, gaussian h x y = 1 := by
  simp_rw [gaussian_formula]
  rw [integral_div, integral_sub_left_eq_self (fun y : ℝ => exp (-(1/h^2) * y^2)) volume x,
    integral_gaussian, div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hh.le,
    div_self (by positivity)]

theorem G_int : Integrable G := by
  change Integrable (fun y => G y)
  simpa [gaussian, G] using (show Integrable (fun y => gaussian 1 0 y)
    from int_gaussian zero_lt_one 0)

theorem G_mass : ∫ r, G r = 1 := by
  simpa [gaussian, G, neg_div] using mass_gaussian zero_lt_one 0

/-- A wider Gaussian controls the translates on a neighborhood, and
the tails of every rescaling. -/
theorem gaussian_dom (hh : 0 < h) {x z : ℝ} (hx : |z-x| ≤ h) (y : ℝ) :
    gaussian h z y ≤ (2 * exp 1) * gaussian (2*h) x y := by
  unfold gaussian G
  have h₁ : ((x-y)/(2*h))^2 ≤ 1 + ((z-y)/h)^2 := by
    rw [div_pow, div_pow]
    field_simp
    nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _)), sq_nonneg (x+ y-2*z),
      sq_nonneg (z-y), sq_nonneg h]
  have h₂ := exp_le_exp.mpr (show -(((z-y)/h)^2) ≤ 1 + -(((x-y)/(2*h))^2) by linarith)
  rw [Real.exp_add] at h₂
  field_simp at h₂ ⊢
  exact h₂

theorem gaussian_tail (hh : 0 < h) {R : ℝ} (hR : 0 ≤ R) (hx : R*h ≤ |x-y|) :
    gaussian h x y ≤ (2 * exp (-(R^2)/2)) * gaussian (2*h) x y := by
  unfold gaussian G
  have h₁ : R^2 ≤ ((x-y)/h)^2 := by
    rw [← sq_abs ((x-y)/h), abs_div, abs_of_pos hh]
    exact pow_le_pow_left₀ hR ((le_div_iff₀ hh).mpr hx) 2
  have h₂ := exp_le_exp.mpr (show -(((x-y)/h)^2) ≤ -(R^2)/2 + -(((x-y)/(2*h))^2) by
    rw [show (x-y)/(2*h) = ((x-y)/h)/2 by ring]
    nlinarith [sq_nonneg R])
  rw [Real.exp_add] at h₂
  field_simp at h₂ ⊢
  exact h₂

theorem continuous_gaussian_row (hh : 0 < h) (D : Set ℝ) {a : ℝ → ℝ}
    (ha : Continuous a) {A : ℝ} (hb : ∀ y, |a y| ≤ A) :
    Continuous (row (volume.restrict D) (gaussian h) a) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hi : Integrable (fun y => 2 * exp 1 * gaussian (2*h) x y * A) (volume.restrict D) :=
    (((int_gaussian (by positivity : 0 < 2*h) x).const_mul _).mul_const _).integrableOn
  refine continuousAt_of_dominated (F := fun z y => gaussian h z y * a y)
    (.of_forall fun z => (((gaussian_cont h).comp
      (continuous_const.prodMk continuous_id)).mul ha).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [Metric.ball_mem_nhds x hh] with z hz
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussian_pos hh _ _)]
    have hzx : |z-x| ≤ h := (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hz : |z-x| < h).le
    exact mul_le_mul (gaussian_dom hh hzx y) (hb y) (abs_nonneg _)
      ((gaussian_pos hh _ _).le.trans (gaussian_dom hh hzx y))
  · filter_upwards with y
    exact (((gaussian_cont h).comp (continuous_id.prodMk continuous_const)).mul
      continuous_const).continuousAt

structure Strip (D : Set ℝ) (h : ℝ) where
  pos : 0 < h
  center : ℝ → ℝ
  cont : Continuous center
  mem : ∀ x, center x ∈ D
  fix : ∀ x ∈ D, center x = x
  left : ℝ → ℝ
  inside : ∀ x, Icc (left x) (left x+h) ⊆ D
  contains : ∀ x, center x ∈ Icc (left x) (left x+h)

namespace Strip

def halfLine (hh : 0 < h) : Strip (Ici 0) h where
  pos := hh
  center x := max 0 x
  cont := by fun_prop
  mem x := le_max_left _ _
  fix _ hx := max_eq_right hx
  left x := max 0 x
  inside _ _ hy := (le_max_left _ _).trans hy.1
  contains x := ⟨le_rfl, le_add_of_nonneg_right hh.le⟩

def interval {L : ℝ} (hh : 0 < h) (hL : h ≤ L) : Strip (Icc 0 L) h where
  pos := hh
  center x := max 0 (min L x)
  cont := by fun_prop
  mem x := ⟨le_max_left _ _, max_le (hh.le.trans hL) (min_le_left _ _)⟩
  fix x hx := by rw [min_eq_right hx.2, max_eq_right hx.1]
  left x := max 0 (min (L-h) x)
  inside x y hy := by simp only [mem_Icc] at *; grind
  contains x := by simp only [mem_Icc]; grind

variable {D : Set ℝ} (s : Strip D h)

def K (x y : ℝ) := gaussian h (s.center x) y

include s in
theorem meas : MeasurableSet D := by
  have heq : D = {x | s.center x = x} := Set.ext fun x =>
    ⟨s.fix x, fun hx => (show s.center x = x from hx) ▸ s.mem x⟩
  rw [heq]
  exact (isClosed_eq s.cont continuous_id).measurableSet

theorem comparison {R : ℝ} {x y t : ℝ} (hd : |s.center y - t| ≤ R*h) :
    exp (-(R^2)) * s.K x t ≤ s.K y t := by
  have hh := s.pos
  have h₁ : ((s.center y-t)/h)^2 ≤ R^2 := by
    apply sq_le_sq.mpr
    rw [abs_div, abs_of_pos hh]
    exact ((div_le_iff₀ hh).mpr hd).trans (le_abs_self _)
  unfold K gaussian G
  rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg ((s.center x-t)/h)]

def overlap : Overlap (volume.restrict D) s.K where
  nonneg x y := (gaussian_pos s.pos _ _).le
  int x := (int_gaussian s.pos _).integrableOn
  cont a ha hb := by
    obtain ⟨A, ha'⟩ := hb
    exact (continuous_gaussian_row s.pos D ha ha').comp s.cont
  U := 1
  Upos := zero_lt_one
  upper x := (setIntegral_le_integral (int_gaussian s.pos (s.center x))
    (.of_forall fun y => (gaussian_pos s.pos _ y).le)).trans_eq (mass_gaussian s.pos _)
  P x := Icc (s.left x) (s.left x+h)
  meas _ := measurableSet_Icc
  finite x := ne_of_lt ((Measure.restrict_le_self _).trans_lt
    (measure_Icc_lt_top (μ := volume)))
  m := h
  mpos := s.pos
  mass x := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (s.inside x), Real.volume_Icc, add_sub_cancel_left,
      ENNReal.toReal_ofReal s.pos.le]
  k := G 1 / h
  kpos := div_pos (G_pos _) s.pos
  lower x z hz y hy := by
    have hz' : s.center z ∈ Icc (s.left x) (s.left x+h) := by
      rcases hz with rfl | hz
      · exact s.contains _
      · rwa [s.fix z (s.inside x hz)]
    have hd : |s.center z - y| ≤ |h-0| := by
      rw [sub_zero, abs_of_pos s.pos, abs_le]
      constructor <;> linarith [hz'.1, hz'.2, hy.1, hy.2]
    simpa only [K, gaussian, sub_zero, div_self s.pos.ne'] using gaussian_mono s.pos hd

theorem tight {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (he : 2 * exp (-(R^2)/2) ≤ ε) :
    TightRows (volume.restrict D) s.K ε (exp (-((2*R)^2))) := by
  intro x
  let S := {y | |s.center x-y| ≤ R*h} ∩ D
  have hS₀ : MeasurableSet {y | |s.center x-y| ≤ R*h} :=
    measurableSet_le (by fun_prop) measurable_const
  have hh := s.pos
  have hw : 0 < 2*h := by positivity
  have hD := s.meas
  have hS : MeasurableSet S := hS₀.inter hD
  refine ⟨S, hS, ?_, fun y hy t ht => ?_⟩
  · let B := 2 * exp (-(R^2)/2)
    have hi := (int_gaussian hw (s.center x)).const_mul B
    have hi' : IntegrableOn (fun y => B * gaussian (2*h) (s.center x) y) Sᶜ
        (volume.restrict D) := hi.integrableOn.integrableOn
    have hs := (s.overlap.int x).integrableOn (s := Sᶜ)
    refine le_trans (integral_mono_ae hs hi' ?_) ?_
    · filter_upwards [ae_restrict_mem hS.compl, ae_restrict_of_ae
        (ae_restrict_mem (μ := volume) hD)] with y hy hyd
      exact gaussian_tail hh hR (le_of_not_ge (fun h => hy ⟨h, hyd⟩))
    · have hp (y : ℝ) : 0 ≤ B * gaussian (2*h) (s.center x) y :=
        mul_nonneg (by unfold B; positivity) (gaussian_pos hw _ _).le
      refine (setIntegral_le_integral (hi.integrableOn (s := D)) (.of_forall hp)).trans
        ((setIntegral_le_integral hi (.of_forall hp)).trans ?_)
      rw [integral_const_mul, mass_gaussian hw, mul_one]
      exact he
  · apply s.comparison
    rw [s.fix y hy.2, abs_le]
    have h₁ := abs_le.mp (show |s.center x-y| ≤ R*h from hy.1)
    have h₂ := abs_le.mp (show |s.center x-t| ≤ R*h from ht.1)
    constructor <;> linarith

theorem uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ A > 0, ∃ B ≥ A, ∀ (D : Set ℝ) (h : ℝ) (s : Strip D h) (ρ : ℝ → ℝ),
      Continuous ρ → (∀ x, c ≤ ρ x) → (∀ x, ρ x ≤ C) →
      ∃ a, Scales (volume.restrict D) s.K ρ a ∧ ∀ x, A ≤ a x ∧ a x ≤ B := by
  obtain ⟨ε, he, hε⟩ := uniform_scaling (X := ℝ) (G_pos 1) hc C 1
  let R := 2 + |log (ε/2)|
  have hR : 0 ≤ R := by unfold R; positivity
  have htail : 2 * exp (-(R^2)/2) ≤ ε := by
    have h₁ : -(R^2)/2 ≤ log (ε/2) := by
      unfold R
      nlinarith [abs_nonneg (log (ε/2)), neg_le_abs (log (ε/2)),
        sq_nonneg |log (ε/2)|]
    have h₂ := Real.exp_le_exp.mpr h₁
    rw [Real.exp_log (by positivity)] at h₂
    linarith
  obtain ⟨A, ha, B, hb, hs⟩ := hε _ (Real.exp_pos (-((2*R)^2)))
  refine ⟨A, ha, B, hb, fun D h s ρ => hs _ _ ρ s.overlap le_rfl ?_ (s.tight hR htail)⟩
  change G 1 ≤ (G 1 / h) * h
  rw [div_mul_cancel₀ _ s.pos.ne']

end Strip
end SinkhornBoundary
