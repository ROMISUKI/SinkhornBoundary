module

public import Formalization.SinkhornBoundary.WallHeight

/-! ## The symmetric exponent as a scalar average along a chord

For a cross cost the convex hull below is just the closed source domain.
For a self cost the identity field works on the whole space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped RealInnerProductSpace NNReal

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {M : E → E →L[ℝ] E} {T : E → E} {Φ : E → ℝ} {x y z u : E}
  {h t c L B : ℝ} {K : ℝ≥0}

def chordEnergy (T : E → E) (h : ℝ) (x u : E) := ⟪T (x+h • u)-T x,u⟫/h

def localEnergy (M : E → E →L[ℝ] E) (u x : E) := ⟪M x u,u⟫

structure TransportChord (U : Set E) (T : E → E) (M : E → E →L[ℝ] E) (c : ℝ) (K : ℝ≥0) :
    Prop where
  metric : WallMetric U M c
  cont : ContinuousOn T (closure U)
  lip : LipschitzOnWith K M (convexHull ℝ (closure U))
  lower : ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u, x+h • u ∈ closure U →
    c*‖u‖^2 ≤ chordEnergy T h x u
  average : ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u, x+h • u ∈ closure U →
    chordEnergy T h x u = ∫ t, localEnergy M u (x+t • (h • u)) ∂dx 1

theorem unit_average (b : ℝ) : (∫ _t, b ∂dx 1) = b := by
  simp [dx,seg,Real.volume_real_Icc]

theorem unit_chord (U : Set E) : TransportChord U id unitField 1 0 := by
  have he (h : ℝ) (hh : 0 < h) (x u : E) : chordEnergy id h x u = ‖u‖^2 := by
    simp only [chordEnergy,id_eq,add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨unitField_metric U,continuousOn_id,(LipschitzWith.const _).lipschitzOnWith,
    fun h hh x _ u _ => ?_,fun h hh x _ u _ => ?_⟩
  · rw [he h hh,one_mul]
  rw [he h hh]
  simpa only [localEnergy,unitField,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
    using (unit_average (‖u‖ ^ 2)).symm

theorem GradientMap.chord_average (p : GradientMap U Φ T M c L B)
    (hh : 0 < h) (hx : x ∈ closure U) (hy : x+h • u ∈ closure U) :
    chordEnergy T h x u = ∫ t, localEnergy M u (x+t • (h • u)) ∂dx 1 := by
  let w := fun t : ℝ => x + t • (h • u)
  have hw : MapsTo w (seg 1) (closure U) := fun t ht => by
    simpa only [add_sub_cancel_left] using p.convex.closure.add_smul_sub_mem hx hy ht
  let F := fun t => ⟪T (w t),u⟫/h
  let g := fun t => localEnergy M u (w t)
  have hc : ContinuousOn g (seg 1) :=
    ((p.jac_cont.comp (show ContinuousOn w (seg 1) by unfold w; fun_prop) hw).clm_apply
      continuousOn_const).inner continuousOn_const
  have hd (t) (ht : t ∈ seg 1) : HasDerivWithinAt F (g t) (seg 1) t := by
    have ht' : HasDerivWithinAt w (h • u) (seg 1) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (h • u)).const_add x).hasDerivWithinAt
        (s := seg 1)
    have h₁ := (p.jac _ (hw ht)).comp_hasDerivWithinAt t ht' hw
    have h₂ := (h₁.inner ℝ (hasDerivWithinAt_const t (seg 1) u)).div_const h
    simpa only [map_smul,real_inner_smul_left,inner_zero_right,zero_add,mul_div_cancel_left₀ _
      hh.ne',Function.comp_apply,localEnergy,g,F] using h₂
  have HE := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := F) (f' := g) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at HE
  rw [show (∫ t, localEnergy M u (x+t • (h • u)) ∂dx 1) = F 1 - F 0 from HE]
  simp only [F,w,one_smul,zero_smul,add_zero,chordEnergy,inner_sub_left,sub_div]

theorem GradientMap.transportChord (p : GradientMap U Φ T M c L B) (ho : IsOpen U) (hn : U.Nonempty) :
    TransportChord U T M c ⟨B,p.bnn⟩ := by
  refine ⟨p.wallMetric ho hn,p.map_cont,?_,fun h hh x hx u hy => ?_,
    fun _ hh _ hx _ hy => p.chord_average hh hx hy⟩
  · rw [p.convex.closure.convexHull_eq]
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by rw [dist_eq_norm]; exact p.lip _ hx _ hy
  have he := (p.cubic.sym_bounds ⟨x+h • u,hy⟩ ⟨x,hx⟩).1
  rw [symmetrize_directed,Subtype.dist_eq,step_dist hh,add_sub_cancel_left,
    real_inner_smul_right] at he
  rw [chordEnergy,le_div_iff₀ hh]
  apply le_of_mul_le_mul_left _ hh
  linarith only [he]

theorem chord_mem_hull (hx : x ∈ closure U) (hy : x+z ∈ closure U) (ht : t ∈ seg 1) :
    x+t • z ∈ convexHull ℝ (closure U) := by
  simpa only [add_sub_cancel_left] using (convex_convexHull ℝ (closure U)).add_smul_sub_mem
    (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy) ht

theorem chord_dist (x z : E) (ht : t ∈ seg 1) : dist (x+t • z) x ≤ ‖z‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

namespace TransportChord

variable (p : TransportChord U T M c K)
include p

theorem energy_cont (u : E) : ContinuousOn (localEnergy M u) (convexHull ℝ (closure U)) :=
  (p.lip.continuousOn.clm_apply continuousOn_const).inner continuousOn_const

theorem energy_lip (hx : x ∈ convexHull ℝ (closure U)) (hy : y ∈ convexHull ℝ (closure U))
    (u : E) : |localEnergy M u y-localEnergy M u x| ≤ K*‖u‖^2*dist y x := by
  rw [localEnergy,localEnergy,← inner_sub_left]
  apply (abs_real_inner_le_norm _ _).trans
  have he := p.lip.dist_le_mul _ hy _ hx
  rw [dist_eq_norm] at he
  have hd := ((M y-M x).le_opNorm u).trans (mul_le_mul_of_nonneg_right he (norm_nonneg u))
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg u)).trans_eq (by ring)

theorem energy_close (hh : 0 < h) (hx : x ∈ closure U) (hy : x+h • u ∈ closure U) :
    |chordEnergy T h x u - localEnergy M u x| ≤ K*h*‖u‖^3 := by
  have hc : ContinuousOn (fun t : ℝ => localEnergy M u (x+t • (h • u))) (seg 1) :=
    (p.energy_cont _).comp (by fun_prop) (fun _ ht => chord_mem_hull hx hy ht)
  rw [p.average h hh x hx u hy,← unit_average (localEnergy M u x),
    ← integral_sub hc.integrableOn_Icc (integrable_const _),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (integrable_const (K*h*‖u‖^3)) ?_).trans_eq (unit_average _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (p.energy_lip (subset_convexHull ℝ _ hx) (chord_mem_hull hx hy ht) u).trans
  apply (mul_le_mul_of_nonneg_left (chord_dist x (h • u) ht) (by positivity)).trans_eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  ring

end TransportChord
end SinkhornBoundary
