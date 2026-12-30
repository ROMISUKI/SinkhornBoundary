module

public import Formalization.SinkhornBoundary.LinearResponse
public import Formalization.SinkhornBoundary.HalfLine

/-! ## The half-line response to the first moment

The inverse is constructed with exponential localization. All equations
below use the unit-mass half-line plan itself, including at the endpoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace SinkhornBoundary

variable {m : ℝ → ℝ} {x c B : ℝ}

def rayDrift (m : ℝ → ℝ) (x : ℝ) := ∫ y, (x-y)*planRay m x y ∂ν

theorem rayDrift_eq (m : ℝ → ℝ) (x : ℝ) : rayDrift m x = -flux m x/2 := by
  unfold rayDrift flux row
  rw [← integral_const_mul,← integral_neg,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  unfold Gd planRay
  ring

namespace IsProfile

variable (hm : IsProfile m)
include hm

theorem drift_deriv (hx : 0 ≤ x) :
    rayDrift m x = derivWithin (fun s => log (m s)) ray x / 2 := by
  rw [rayDrift_eq,(hm.virial x hx).derivWithin (uniqueDiffOn_Ici _ x hx)]

theorem drift_cont : ContinuousOn (rayDrift m) ray := by
  obtain ⟨A,hA⟩ := hm.abs_bound
  have hc : Continuous (row ν Gd m) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hi : Integrable (fun y => 4 * (2 * exp 1 * gaussian (2*2) z y) * A) ν :=
      (((int_gaussian (by norm_num : (0:ℝ)<2*2) z).const_mul (2 * exp 1)).const_mul
        4 |>.mul_const A).integrableOn
    refine continuousAt_of_dominated (F := fun w y => Gd w y*m y)
      (.of_forall fun w => (Gd_int_mul hm.cont hA w).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<2)] with w hw
      filter_upwards [ae_ray] with y hy
      have h := Metric.mem_ball.mp hw
      rw [Real.dist_eq] at h
      have hd := (Gd_bound w y).trans
        (mul_le_mul_of_nonneg_left (gaussian_dom (by norm_num) h.le y) (by norm_num))
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul hd (hA y hy) (abs_nonneg _) ((abs_nonneg _).trans hd)
    · exact .of_forall fun y =>
        ((Gd_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt
  rw [show rayDrift m = fun x => -flux m x/2 from funext (rayDrift_eq m)]
  exact (hm.cont.mul hc.continuousOn).neg.div_const _

theorem drift_decay : ∃ c > 0, ∃ A > 0, ∀ x, 0 ≤ x → |rayDrift m x| ≤ A*exp (-c*x) := by
  obtain ⟨c,hc,D,hD,h⟩ := hm.derivative_decay
  refine ⟨c,hc,D,hD,fun x hx => ?_⟩
  rw [rayDrift_eq,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [h x hx,abs_nonneg (flux m x),abs_nonneg (m x-1),abs_nonneg (derivWithin m ray x)]

theorem plan_mass (hx : 0 ≤ x) : (∫ y, planRay m x y ∂ν) = 1 := by
  simp only [planRay,mul_assoc,integral_const_mul]
  exact hm.eq x hx

omit hm in
theorem plan_bound {A : ℝ} (hb : ∀ x, 0 ≤ x → |m x| ≤ A) (hx : 0 ≤ x) {y : ℝ} (hy : 0 ≤ y) :
    |planRay m x y| ≤ A^2 * G (x-y) := by
  have hA := (abs_nonneg _).trans (hb x hx)
  rw [planRay,abs_mul,abs_mul,abs_of_pos (G_pos _),mul_right_comm,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb x hx) (hb y hy) (abs_nonneg _) hA) (G_pos _).le

omit hm in
theorem plan_weighted {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, 0 ≤ x → |m x| ≤ B) (hf : ∀ x, 0 ≤ x → |f x| ≤ D*exp (-c*x)) (hx : 0 ≤ x) :
    |row ν (planRay m) f x| ≤ (D*(B^2*exp (c^2/4)))*exp (-c*x) := by
  have hi := (G_shift_int (x-c/2)).const_mul (D*(B^2*exp (c^2/4))*exp (-c*x))
  have hn : 0 ≤ D*(B^2*exp (c^2/4))*exp (-c*x) := by positivity
  have he := setIntegral_le_integral (s := ray) hi
    (.of_forall fun y => mul_nonneg hn (G_pos _).le)
  conv_rhs at he => rw [integral_const_mul,G_shift_mass,mul_one]
  apply le_trans _ he
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi.integrableOn
  filter_upwards [ae_ray] with y hy
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul (plan_bound hb hx hy) (hf _ hy) (abs_nonneg _)
    (mul_nonneg (sq_nonneg _) (G_pos _).le)).trans_eq
  linear_combination B^2*D * gaussian_weight x y c

end IsProfile

namespace Response

abbrev strip := Strip.halfLine zero_lt_one
def kernel (m : ℝ → ℝ) (x y : ℝ) := m (strip.center x)*strip.K x y*m (strip.center y)

theorem agrees (m f : ℝ → ℝ) (hx : 0 ≤ x) :
    row ν (kernel m) f x = row ν (planRay m) f x := by
  apply integral_congr_ae
  filter_upwards [ae_ray] with y hy
  rw [kernel,Strip.K,strip.fix x hx,strip.fix y hy,gaussian_one,planRay]

theorem markov (hm : IsProfile m) (x : ℝ) : ∫ y, kernel m x y ∂ν = 1 := by
  simp only [kernel,mul_assoc,integral_const_mul]
  exact (strip.extend hm.scaling).eq x

theorem overlap_exists (hm : IsProfile m) : Nonempty (Overlap ν (kernel m)) := by
  obtain ⟨d,hd,A,_,ha⟩ := hm.bounds
  let p := strip.overlap
  let b := m ∘ strip.center
  have hc : Continuous b := (strip.extend hm.scaling).cont
  have hp (y) : 0 < b y := hm.pos _ (strip.mem y)
  have hb (y) : |b y| ≤ A := by rw [abs_of_pos (hp y)]; exact (ha _ (strip.mem y)).2
  refine ⟨⟨fun x y => mul_nonneg (mul_nonneg (hp x).le (p.nonneg x y)) (hp y).le,
    fun x => ?_,?_,1,zero_lt_one,fun x => (markov hm x).le,p.P,p.meas,p.finite,p.m,p.mpos,
    p.mass,d*p.k*d,mul_pos (mul_pos hd p.kpos) hd,?_⟩⟩
  · unfold kernel
    simp only [mul_assoc]
    exact (p.row_int hc hb x).const_mul _
  · rintro f hf ⟨B,hB⟩
    have ht : ∀ y, |b y * f y| ≤ A*B := fun y => by
      rw [abs_mul]
      exact mul_le_mul (hb _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hb y))
    have he : row ν (kernel m) f = fun x => b x * row ν strip.K (fun y => b y*f y) x := by
      funext x
      simp only [row,kernel,b,Function.comp_apply,mul_assoc,integral_const_mul]
    rw [he]
    exact hc.mul (p.cont _ (hc.mul hf) ⟨_,ht⟩)
  · intro x z hz y hy
    exact mul_le_mul (mul_le_mul (ha _ (strip.mem z)).1 (p.lower x z hz y hy) p.kpos.le (hp _).le)
      (ha _ (strip.mem y)).1 hd.le (mul_nonneg (hp _).le (p.nonneg z y))

end Response

end SinkhornBoundary
