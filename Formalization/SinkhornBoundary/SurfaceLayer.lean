module

public import Formalization.SinkhornBoundary.CollarBounds
public import Formalization.SinkhornBoundary.SurfaceCoefficient

/-! ## The trial profile in a curved domain

The width parameter of `surfaceLayer` is the radius of the outer tube.
The cutoff is one up to half of this radius and zero from three quarters on.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {p x : E} {r h t : ℝ} {k : ℕ}

def wallCut (r t : ℝ) := max 0 (min 1 (3 - 4*t/r))

def surfaceLayer (U : Set E) (σ : E → ℝ) (r h : ℝ) (x : E) :=
  1 + wallCut r (depth U x) * (profile (depth U x / (h * σ (foot U x))) - 1)

def selfLayer (U : Set E) (h : ℝ) (x : E) := profile (depth U x / h)

theorem wallCut_mem (r t : ℝ) : wallCut r t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem wallCut_one (hr : 0 < r) (ht : t ≤ r/2) : wallCut r t = 1 := by
  rw [wallCut,min_eq_left (by linarith only [(div_le_iff₀ hr).mpr (show 4*t ≤ 2*r by linarith)]),
    max_eq_right zero_le_one]

theorem wallCut_zero (hr : 0 < r) (ht : 3*r/4 ≤ t) : wallCut r t = 0 := by
  rw [wallCut,max_eq_left ((min_le_right _ _).trans
    (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))))]

/-- Common bounds for the actual cutoff trial and the uncut scalar self trial. -/
structure NormalLayer (U : Set E) (σ : E → ℝ) (r : ℝ) (v : ℝ → E → ℝ) : Prop where
  scale : ContinuousOn σ (frontier U)
  positive : ∀ p ∈ frontier U, 0 < σ p
  cont : ∀ h, 0 < h → Continuous (v h)
  lower : ∃ a > 0, ∀ h, 0 < h → ∀ x, a ≤ v h x
  decay : ∃ c > 0, ∃ A ≥ 0, ∀ h, 0 < h → ∀ x, |v h x - 1| ≤ A*exp (-c*(depth U x/h))
  exact_near : ∀ h, 0 < h → ∀ x ∈ collar U r,
    v h x = profile (depth U x / (h * σ (foot U x)))

omit [InnerProductSpace ℝ E] in
theorem selfLayer_spec (U : Set E) (r : ℝ) : NormalLayer U (fun _ => 1) r (selfLayer U) := by
  obtain ⟨a,ha,_,_,hl⟩ := isProfile_profile.bounds
  obtain ⟨c,hc,A,hA,hd⟩ := isProfile_profile.decay
  refine ⟨continuousOn_const,fun _ _ => zero_lt_one,fun h hh => ?_,
    ⟨a,ha,fun h hh x => (hl _ (div_nonneg (depth_nonneg U x) hh.le)).1⟩,
    ⟨c,hc,A,hA.le,fun h hh x => hd _ (div_nonneg (depth_nonneg U x) hh.le)⟩,
    fun _ _ _ _ => by rw [selfLayer,mul_one]⟩
  exact isProfile_profile.cont.comp_continuous ((depth_cont U).div_const h)
    (fun x => div_nonneg (depth_nonneg U x) hh.le)

variable [FiniteDimensional ℝ E]

theorem Tube.surfaceLayer_spec (q : Tube U k r) (hs : ContinuousOn σ (frontier U))
    (hp : ∀ p ∈ frontier U, 0 < σ p) :
    NormalLayer U σ (r/2) (surfaceLayer U σ r) := by
  obtain ⟨a,ha,_,_,hl⟩ := isProfile_profile.bounds
  obtain ⟨c,hc,A,hA,hd⟩ := isProfile_profile.decay
  obtain ⟨S,hS⟩ := q.compact.bddAbove_image hs
  have hs₁ (x : E) := hp _ (foot_spec q.ne x).1
  have hs₂ (x : E) : σ (foot U x) ≤ S := hS (mem_image_of_mem σ (foot_spec q.ne x).1)
  have hS' := (hs₁ 0).trans_le (hs₂ 0)
  have ht (h : ℝ) (hh : 0 < h) (x : E) : 0 ≤ depth U x / (h*σ (foot U x)) :=
    div_nonneg (depth_nonneg U x) (mul_pos hh (hs₁ x)).le
  refine ⟨hs,hp,fun h hh => ?_,⟨min a 1,lt_min ha zero_lt_one,fun h hh x => ?_⟩,
    ⟨c/S,by positivity,A,hA.le,fun h hh x => ?_⟩,fun h _ x hx => ?_⟩
  · have hf : ContinuousOn (foot U) (collar U r) :=
      fun x hx => (q.chart _ hx).continuousAt.snd.continuousWithinAt
    have hg := hs.comp hf (fun x _ => (foot_spec q.ne x).1)
    have hm := isProfile_profile.cont.comp ((depth_cont U).continuousOn.div
      (continuousOn_const.mul hg) (fun x _ => (mul_pos hh (hs₁ x)).ne')) (fun x _ => ht h hh x)
    have hw : Continuous (fun x => wallCut r (depth U x)) := by
      have := depth_cont U
      unfold wallCut
      fun_prop
    have h₁ : ContinuousOn (surfaceLayer U σ r h) (collar U r) :=
      continuousOn_const.add (hw.continuousOn.mul (hm.sub continuousOn_const))
    let s := {x | 3*r/4 ≤ depth U x}
    have h₂ : ContinuousOn (surfaceLayer U σ r h) s := by
      refine (continuousOn_const (c := (1:ℝ))).congr fun x hx => ?_
      rw [surfaceLayer,wallCut_zero q.pos hx,zero_mul,add_zero]
    have hu : collar U r ∪ s = univ := eq_univ_iff_forall.mpr fun x => by
      change depth U x ≤ r ∨ 3*r/4 ≤ depth U x
      have := q.pos
      grind
    exact continuousOn_univ.mp (hu ▸ h₁.union_of_isClosed h₂ (collar_closed U r)
      (isClosed_le continuous_const (depth_cont U)))
  · have hw := wallCut_mem r (depth U x)
    have hv := (min_le_left a 1).trans (hl _ (ht h hh x)).1
    rw [surfaceLayer]
    linarith only [mul_le_mul_of_nonneg_left hv hw.1,
      mul_le_mul_of_nonneg_right (min_le_right a 1) (sub_nonneg.mpr hw.2)]
  · have hw := wallCut_mem r (depth U x)
    rw [surfaceLayer,add_sub_cancel_left,abs_mul,abs_of_nonneg hw.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans
    apply (hd _ (ht h hh x)).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply exp_le_exp.mpr
    rw [show -(c/S)*(depth U x/h) = -c*(depth U x/(h*S)) by ring]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    exact div_le_div_of_nonneg_left (depth_nonneg U x) (mul_pos hh (hs₁ x))
      (mul_le_mul_of_nonneg_left (hs₂ x) hh.le)
  rw [surfaceLayer,wallCut_one q.pos hx,one_mul,add_sub_cancel]

namespace NormalLayer

variable {v : ℝ → E → ℝ} (l : NormalLayer U σ r v)
include l

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pos (hh : 0 < h) (x : E) : 0 < v h x := by
  obtain ⟨_,ha,hl⟩ := l.lower
  exact ha.trans_le (hl h hh x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bound : ∃ B ≥ 1, ∀ h, 0 < h → ∀ x, |v h x| ≤ B := by
  obtain ⟨c,hc,A,hA,hv⟩ := l.decay
  refine ⟨A+1,le_add_of_nonneg_left hA,fun h hh x => ?_⟩
  have he := (hv h hh x).trans (mul_le_of_le_one_right hA (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (div_nonneg (depth_nonneg U x) hh.le))))
  rw [abs_of_pos (l.pos hh x)]
  exact sub_le_iff_le_add.mp (abs_le.mp he).2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem log_tail (hr : 0 < r) (n : ℕ) :
    ∃ A ≥ 0, ∀ h, 0 < h → ∀ x ∉ collar U r, |log (v h x)| ≤ A*h^n := by
  obtain ⟨a,ha,hl⟩ := l.lower
  obtain ⟨c,hc,B,hB,hv⟩ := l.decay
  have hm := lt_min ha zero_lt_one
  refine ⟨B*((n.factorial:ℝ)/(c*r)^n)/min a 1,by positivity,fun h hh x hx => ?_⟩
  have hx' : r ≤ depth U x := (lt_of_not_ge hx).le
  have he : exp (-c*(depth U x/h)) ≤ (n.factorial:ℝ)/(c*r)^n*h^n := by
    apply le_trans _ (exp_tail_pow (mul_pos hc hr) hh n)
    rw [← mul_div_assoc,neg_mul]
    gcongr
  apply (log_error_bound hm (min_le_right _ _) ((min_le_left _ _).trans (hl h hh x))).trans
  exact (div_le_div_of_nonneg_right ((hv h hh x).trans (mul_le_mul_of_nonneg_left he hB))
    hm.le).trans_eq (by ring)

omit [FiniteDimensional ℝ E] in
theorem along (q : Tube U k r) (hh : 0 < h) (hp : p ∈ frontier U) (ht : t ∈ seg r) :
    v h (normalRay U (t,p)) = profile (t/(h*σ p)) := by
  have hz := q.strip hp ht
  rw [l.exact_near h hh _ (q.maps hz),q.nearest hz,q.depth_eq hz,abs_of_nonneg ht.1]

variable [MeasurableSpace E] [BorelSpace E]

theorem l1 (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ A ≥ 0, ∀ h, 0 < h → (∫ x in U, |v h x - 1|) ≤ A*h := by
  obtain ⟨c,hc,B,hB,hv⟩ := l.decay
  obtain ⟨A,hA,ha⟩ := q.depth_integral hb hc
  refine ⟨B*A,by positivity,fun h hh => ?_⟩
  have hi (f : E → ℝ) (hf : Continuous f) : IntegrableOn f U :=
    (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hg := continuous_exp.comp ((continuous_const (y := -c)).mul ((depth_cont U).div_const h))
  have he := integral_mono (hi _ ((l.cont h hh).sub continuous_const).abs)
    ((hi _ hg).const_mul B) (hv h hh)
  rw [integral_const_mul] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (ha h hh) hB)

end NormalLayer
end SinkhornBoundary
