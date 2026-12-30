module

public import Formalization.SinkhornBoundary.RowTaylor

/-! ## Integrated mass defect of the trial scaling

The exact symmetric Dirichlet form uses the actual row mass of the
two-ended kernel. The exponentially small defect is estimated separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

def massDefect (L h : ℝ) (ρ : ℝ → ℝ) :=
  1 - ∫ x, trial profile ρ L h x * row (dx L) (gaussian h) (trial profile ρ L h) x ∂dx L

variable {f ρ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {L A h : ℝ}

namespace CompactKernel

variable (p : CompactKernel (seg L) K)
include p

theorem energy_identity (hf : ContinuousOn f (seg L)) :
    Integrable (energyRow L K f) (dx L) ∧
    (∫ x, energyRow L K f x ∂dx L) =
      2*(∫ x, f x^2 * row (dx L) K (fun _ => 1) x ∂dx L) -
      2*(∫ x, f x * row (dx L) K f x ∂dx L) := by
  let u := fun x => row (dx L) K (fun y => f y^2) x
  let v := fun x => f x^2 * row (dx L) K (fun _ => 1) x
  let w := fun x => f x * row (dx L) K f x
  have iu : Integrable u (dx L) := (p.row_cont volume (hf.pow 2)).integrableOn_Icc
  have iv : Integrable v (dx L) :=
    ((hf.pow 2).mul (p.row_cont volume continuousOn_const)).integrableOn_Icc
  have iw : Integrable w (dx L) := (hf.mul (p.row_cont volume hf)).integrableOn_Icc
  have ie : energyRow L K f =ᵐ[dx L] fun x => u x + v x - 2*w x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have i₁ : Integrable (fun y => K x y * f y^2) (dx L) := p.row_mul_int (hf.pow 2) hx
    have i₂ : Integrable (fun y => f x^2 * (K x y * 1)) (dx L) :=
      (p.row_mul_int continuousOn_const hx).const_mul _
    have i₃ : Integrable (fun y => 2 * (f x * (K x y * f y))) (dx L) :=
      ((p.row_mul_int hf hx).const_mul _).const_mul _
    unfold energyRow u v w row
    rw [← integral_const_mul, ← integral_const_mul (f x), ← integral_const_mul 2,
      ← integral_add i₁ i₂, ← integral_sub (i₁.fun_add i₂) i₃]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have huv : ∫ x, u x ∂dx L = ∫ x, v x ∂dx L := by
    have hi : Integrable (Function.uncurry fun x y => K x y * f y^2) ((dx L).prod (dx L)) := by
      rw [dx, Measure.prod_restrict]
      exact (p.cont.mul ((hf.pow 2).comp continuous_snd.continuousOn fun _ hz => hz.2))
        |>.integrableOn_compact (p.compact.prod p.compact)
    unfold u v row
    rw [integral_integral_swap hi]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    dsimp only
    rw [p.symm y hy x hx, mul_one, mul_comm]
  refine ⟨((iu.fun_add iv).sub (iw.const_mul 2)).congr ie.symm, ?_⟩
  rw [integral_congr_ae ie, integral_sub (iu.fun_add iv) (iw.const_mul 2),
    integral_add iu iv, integral_const_mul, huv, ← two_mul]

end CompactKernel

theorem mass_energy (hp : Density volume (seg L) ρ) :
    ∃ c > 0, ∃ D ≥ 0, ∀ h : ℝ, 0 < h →
      |massDefect L h ρ - (∫ x, energyRow L (J profile L h) (root ρ) x ∂dx L)/2| ≤
        D*exp (-(c*L)/h) := by
  obtain ⟨c, hc, D, hd, hrow⟩ := two_ended_row isProfile_profile
  refine ⟨c, hc, D, hd, fun h hh => ?_⟩
  let K := J profile L h
  have hk : CompactKernel (seg L) K := J_compact isProfile_profile hh
  have he := (hk.energy_identity (root_cont hp)).2
  have he' : massDefect L h ρ - (∫ x, energyRow L K (root ρ) x ∂dx L)/2 =
      (∫ x, ρ x ∂dx L) - ∫ x, ρ x * row (dx L) K (fun _ => 1) x ∂dx L := by
    have hsq : (∫ x, (root ρ x)^2 * row (dx L) K (fun _ => 1) x ∂dx L) =
        ∫ x, ρ x * row (dx L) K (fun _ => 1) x ∂dx L :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [root_sq hp hx]
    rw [he, hsq, hp.mass, massDefect]
    simp_rw [trial_mul]
    unfold K
    ring
  have hi : Integrable ρ (dx L) := hp.cont.integrableOn_Icc
  have hj : Integrable (fun x => ρ x * row (dx L) K (fun _ => 1) x) (dx L) :=
    (hp.cont.mul (hk.row_cont volume continuousOn_const)).integrableOn_Icc
  rw [he', ← integral_sub hi hj, ← Real.norm_eq_abs]
  conv_rhs => rw [← one_mul (D*_ ), ← hp.mass, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, ← mul_one_sub, abs_mul, abs_of_pos (hp.pos x hx), abs_sub_comm]
  unfold row K
  simp only [mul_one]
  exact mul_le_mul_of_nonneg_left (hrow L h hh x hx) (hp.pos x hx).le

theorem energy_expansion (hL : 0 < L) (q : SmoothBounds L f A) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h →
      |(∫ x, energyRow L (J profile L h) f x ∂dx L) -
        h^2/2 * (∫ x, slope L f x ^ 2 ∂dx L)| ≤ D*h^3 := by
  obtain ⟨c, B, p⟩ := isProfile_profile.bounds_data
  have hc := p.pos
  have he := envelopeMoment_nn c 2
  have ha := absMoment_nn 3
  refine ⟨L*(2*A^2*(B^2*absMoment 3)) + A^2*B^2*envelopeMoment c 2*(2/c),
    by positivity, fun h hh => ?_⟩
  have hi := ((J_compact isProfile_profile hh).energy_identity q.cont).1
  have hj : Integrable (fun x => slope L f x ^ 2) (dx L) :=
    (q.slope_cont.pow 2).integrableOn_Icc
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul _)]
  apply le_trans (strip_integral hL.le hc hh (u := 2*A^2 * (h^3*(B^2*absMoment 3)))
    (v := A^2*h^2*B^2*envelopeMoment c 2) (by positivity) ?_) (le_of_eq (by ring))
  intro x hx
  exact (p.energy_row q hh hx).trans_eq (by ring)

theorem mass_expansion (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ D ≥ 0, ∀ h : ℝ, 0 < h → |massDefect L h ρ - h^2*(fisher L ρ/16)| ≤ D*h^3 := by
  obtain ⟨_, q⟩ := smooth_bounds hL (root_smooth hp hf)
  obtain ⟨c, hc, D, hd, hd'⟩ := mass_energy hp
  obtain ⟨E, he, he'⟩ := energy_expansion hL q
  refine ⟨D*((Nat.factorial 3:ℝ)/(c*L)^3) + E/2, by positivity, fun h hh => ?_⟩
  have h₁ := (hd' h hh).trans (mul_le_mul_of_nonneg_left (exp_tail_pow (mul_pos hc hL) hh 3) hd)
  have h₂ := he' h hh
  rw [fisher_root hL hp hf, abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

end SinkhornBoundary
