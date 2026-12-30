module

public import Formalization.SinkhornBoundary.VariationalBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! ## The oriented triangle cost in the geometric-mean coordinate -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Interval ENNReal

namespace SinkhornBoundary

def triangle (F : ℝ → ℝ → ℝ) (z w : ℝ) :=
  2 * ∫ a in w..z, ∫ b in w..a, F a b

def oriented (p : ℝ → ℝ) (z : ℝ × ℝ) :=
  triangle (fun a b => exp (p a-p b)) z.1 z.2

def potential (p y : ℝ → ℝ) (z : ℝ) := ∫ t in 0..z, exp (p t) * y t

structure Aligned (L : ℝ) (p x y : ℝ → ℝ) : Prop where
  length : 0 < L
  cont : ContinuousOn p (seg L)
  dx : ∀ z ∈ seg L, HasDerivWithinAt x (exp (p z)) (seg L) z
  dy : ∀ z ∈ seg L, HasDerivWithinAt y (exp (-p z)) (seg L) z

variable {L A z w : ℝ} {p x y f g : ℝ → ℝ}

theorem seg_interval (hf : ContinuousOn f (seg L)) (hw : w ∈ seg L) (hz : z ∈ seg L) :
    IntervalIntegrable f volume w z :=
  (hf.mono (uIcc_subset_Icc hw hz)).intervalIntegrable

theorem seg_ftc (hg : ContinuousOn g (seg L))
    (hf : ∀ t ∈ seg L, HasDerivWithinAt f (g t) (seg L) t)
    (hw : w ∈ seg L) (hz : z ∈ seg L) : ∫ t in w..z, g t = f z - f w := by
  have hs := uIcc_subset_Icc hw hz
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right _ _ (seg_interval hg hw hz)
  · exact fun t ht => ((hf t (hs ht)).mono hs).continuousWithinAt
  · intro t ht
    exact (((hf t (hs (mem_Icc_of_Ioo ht))).mono hs).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt

theorem triangle_zero (p : ℝ → ℝ) (z : ℝ) : oriented p (z,z) = 0 := by
  simp [oriented, triangle]

theorem angle_inner (p : ℝ → ℝ) (w z : ℝ) :
    ∫ b in w..z, exp (p z-p b) = exp (p z) * ∫ b in w..z, exp (-p b) := by
  simp_rw [sub_eq_add_neg, exp_add, intervalIntegral.integral_const_mul]

theorem angle_cont (hp : ContinuousOn p (seg L)) (hw : w ∈ seg L) :
    ContinuousOn (fun a => ∫ b in w..a, exp (p a-p b)) (seg L) := by
  have hl := hw.1.trans hw.2
  have hi := seg_interval hp.neg.rexp (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)
  have he := intervalIntegral.continuousOn_primitive_interval' hi
    (show w ∈ uIcc 0 L by rwa [uIcc_of_le hl])
  rw [uIcc_of_le hl] at he
  exact (hp.rexp.mul he).congr (fun z _ => angle_inner p w z)

namespace Aligned

variable (e : Aligned L p x y)
include e

theorem x_cont : ContinuousOn x (seg L) := fun _ hz => (e.dx _ hz).continuousWithinAt

theorem y_cont : ContinuousOn y (seg L) := fun _ hz => (e.dy _ hz).continuousWithinAt

theorem x_diff (hw : w ∈ seg L) (hz : z ∈ seg L) :
    ∫ a in w..z, exp (p a) = x z - x w := seg_ftc e.cont.rexp e.dx hw hz

theorem y_diff (hw : w ∈ seg L) (hz : z ∈ seg L) :
    ∫ b in w..z, exp (-p b) = y z - y w := seg_ftc e.cont.neg.rexp e.dy hw hz

theorem potential_cont : ContinuousOn (potential p y) (seg L) := by
  have hi := seg_interval (e.cont.rexp.mul e.y_cont)
    (left_mem_Icc.mpr e.length.le) (right_mem_Icc.mpr e.length.le)
  have he := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le e.length.le] at he
  exact he

theorem formula (hz : z ∈ seg L) (hw : w ∈ seg L) :
    oriented p (z,w) =
      2 * (potential p y z - potential p y w - (x z-x w)*y w) := by
  have hf : ContinuousOn (fun t => exp (p t)*y t) (seg L) := e.cont.rexp.mul e.y_cont
  have h₀ : (0:ℝ) ∈ seg L := left_mem_Icc.mpr e.length.le
  unfold oriented triangle potential
  dsimp only
  rw [intervalIntegral.integral_interval_sub_left (seg_interval hf h₀ hz) (seg_interval hf h₀ hw),
    ← e.x_diff hw hz, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (seg_interval hf hw hz)
      ((seg_interval e.cont.rexp hw hz).mul_const _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro a ha
  have ht := uIcc_subset_Icc hw hz ha
  simp only [angle_inner p w a, e.y_diff hw ht, mul_sub]

theorem continuous : ContinuousOn (oriented p) (seg L ×ˢ seg L) := by
  have h₁ := (show MapsTo Prod.fst (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.1)
  have h₂ := (show MapsTo Prod.snd (seg L ×ˢ seg L) (seg L) from fun _ hz => hz.2)
  have h := (e.potential_cont.comp continuous_fst.continuousOn h₁).sub
    (e.potential_cont.comp continuous_snd.continuousOn h₂)
  have k := ((e.x_cont.comp continuous_fst.continuousOn h₁).sub
    (e.x_cont.comp continuous_snd.continuousOn h₂)).mul
    (e.y_cont.comp continuous_snd.continuousOn h₂)
  exact (continuousOn_const.mul (h.sub k)).congr (fun _ hz => e.formula hz.1 hz.2)

theorem symmetric (hz : z ∈ seg L) (hw : w ∈ seg L) :
    symCost (oriented p) (z,w) = (x z-x w)*(y z-y w) := by
  rw [symCost, Prod.swap_prod_mk, e.formula hz hw, e.formula hw hz]
  ring

theorem reverse : Aligned L (fun a => -p a) y x := by
  refine ⟨e.length, e.cont.neg, e.dy, fun z hz => ?_⟩
  simpa only [neg_neg] using e.dx z hz

theorem transpose (hz : z ∈ seg L) (hw : w ∈ seg L) :
    oriented p (w,z) = oriented (fun a => -p a) (z,w) := by
  have hi := uIcc_subset_Icc hw hz
  have ht := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := w) (b := z) (u := x) (v := y)
    (fun a ha => (e.dx a (hi ha)).mono hi) (fun a ha => (e.dy a (hi ha)).mono hi)
    (seg_interval e.cont.rexp hw hz) (seg_interval e.cont.neg.rexp hw hz)
  have h₀ : (0:ℝ) ∈ seg L := left_mem_Icc.mpr e.length.le
  have hf : ContinuousOn (fun t => exp (p t)*y t) (seg L) := e.cont.rexp.mul e.y_cont
  have hg : ContinuousOn (fun t => exp (-p t)*x t) (seg L) := e.cont.neg.rexp.mul e.x_cont
  rw [e.formula hw hz, e.reverse.formula hz hw, potential, potential, potential, potential]
  have he := intervalIntegral.integral_interval_sub_left
    (seg_interval hf h₀ hz) (seg_interval hf h₀ hw)
  have he' := intervalIntegral.integral_interval_sub_left
    (seg_interval hg h₀ hz) (seg_interval hg h₀ hw)
  simp only [mul_comm (x _) (exp _)] at ht
  linarith

end Aligned
end SinkhornBoundary
