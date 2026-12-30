module

public import Formalization.SinkhornBoundary.EntropyTaylor
public import Formalization.SinkhornBoundary.Match
public import Formalization.SinkhornBoundary.Replace

/-! ## A common integrable bound for the skew expansion and the tilted remainder -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

def evenTerm (L h : ℝ) (p : ℝ → ℝ) (z : ℝ × ℝ) :=
  h^2 * (slope L p z.1)^2 * disp h z ^ 4 / 12
def oddTerm (L h : ℝ) (p : ℝ → ℝ) (z : ℝ × ℝ) :=
  h * slope L p z.1 * H (disp h z)
def leading (L h : ℝ) (p : ℝ → ℝ) (z : ℝ × ℝ) :=
  evenTerm L h p z - (oddTerm L h p z)^2/2
def jetWeight (D r : ℝ) :=
  (D^3*exp (2*D)+2*D^2)*|r|^5 + D^2*|r|^4 +
  ((D^2*exp (2*D)+2*D)*|r|^4 + D/2*|r|^2) + D*poly3 r
def totalWeight (A B D r : ℝ) := jetWeight D r + xiBound A B r + matchBound A B D r

variable {A B D h L : ℝ} {p x y a ρ : ℝ → ℝ}

theorem jet_weight (hd : 0 ≤ D) : Weight (jetWeight D) :=
  ((((Weight.const (by positivity : 0 ≤ D^3*exp (2*D)+2*D^2)).mul (Weight.linear.pow 5)).add
    ((Weight.const (sq_nonneg D)).mul (Weight.linear.pow 4))).add
    (((Weight.const (by positivity : 0 ≤ D^2*exp (2*D)+2*D)).mul (Weight.linear.pow 4)).add
      ((Weight.const (by positivity : 0 ≤ D/2)).mul (Weight.linear.pow 2)))).add
    ((Weight.const hd).mul poly_weight)

theorem total_weight (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) : Weight (totalWeight A B D) :=
  ((jet_weight hd).add (xi_weight hb A)).add (match_weight ha hb hd)

theorem jet_assembly {u v m y f g i j R : ℝ} (hh : 0 < h) (hs : h ≤ 1)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hr : f+g+i+j ≤ R)
    (h₁ : |u-m| ≤ h^3*f) (h₂ : |m| ≤ h^2*g)
    (h₃ : |v-y| ≤ h^2*i) (h₄ : |y| ≤ h*j) : JetEstimate h R u v m y := by
  have tri (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  have hu : |u| ≤ h^2*(f+g) := by
    apply ((tri u m).trans (add_le_add h₁ h₂)).trans
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ h^2*f by positivity)]
  have hv : |v| ≤ h*(i+j) := by
    apply ((tri v y).trans (add_le_add h₃ h₄)).trans
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ h*i by positivity)]
  refine ⟨hh,hs,by linarith, h₁.trans ?_, h₃.trans ?_, hu.trans ?_, hv.trans ?_, h₄.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · apply ((abs_add_le _ _).trans (add_le_add hu hv)).trans
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ h*(f+g) by positivity),
      mul_le_mul_of_nonneg_left hr hh.le]

theorem Aligned.jet_estimate (e : Aligned L p x y) (q : SmoothBounds L p D)
    (hh : 0 < h) (hs : h ≤ 1) (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L)
    {R : ℝ} (hr : jetWeight D (disp h z) ≤ R) :
    JetEstimate h R (U (oriented p) h z) (V (oriented p) p h z)
      (evenTerm L h p z) (oddTerm L h p z) := by
  obtain ⟨h₁,h₂⟩ := e.scaled_jets q hz.1 hz.2 hh
  have hd := q.pos
  have ht := poly_pos (disp h z)
  have hb := q.slope_size _ hz.1
  unfold jetWeight at hr
  refine jet_assembly hh hs (by positivity) (by positivity) (by positivity) (by positivity)
    hr ?_ ?_ ?_ ?_
  · rw [mul_left_comm (h^3), ← mul_assoc _ (h^3)]
    exact h₁
  · unfold evenTerm
    simp only [abs_div,abs_mul,abs_pow,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<12)]
    have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      (show 0 ≤ h^2*|disp h z|^4 by positivity)
    linarith only [ht', show 0 ≤ h^2*D^2*|disp h z|^4 by positivity]
  · rw [sq_abs]
    exact h₂
  · unfold oddTerm
    rw [abs_mul, abs_mul, abs_of_pos hh, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb (hermite_bound _) (abs_nonneg _) hd.le) hh.le

theorem tilted_decay (q : SmoothBounds L p D) (h : ℝ)
    (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    G (disp h z) * exp (-perturb (oriented p) p h z) ≤
      exp D / √π * exp (-exp (-(2*D)) * disp h z^2) := by
  have hc : exp (-(2*D))*disp h z^2 ≤ oriented p z/h^2 := by
    rw [disp, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (oriented_bounds q.cont q.size hz.1 hz.2).1 (sq_nonneg _)
  have he : -(disp h z^2) + -perturb (oriented p) p h z =
      (p z.1-p z.2)/2 - oriented p z/h^2 := by
    unfold perturb V U symCost skewCost squareCost disp
    rw [div_pow]; ring
  rw [G, div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add, he]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply exp_le_exp.mpr
  linarith only [hc,(abs_le.mp (q.size _ hz.1)).2,(abs_le.mp (q.size _ hz.2)).1]

def errorKernel (A D : ℝ) (R : ℝ → ℝ) (r : ℝ) :=
  A^2*cubicBound (R r)*G r +
  (A^2 * (R r)^3 * (exp D / √π)) * exp (-exp (-(2*D))*r^2)

theorem error_majorant {R : ℝ → ℝ} (w : Weight R) (A D : ℝ) : Majorant (errorKernel A D R) := by
  have hw : Weight (fun r => cubicBound (R r)) :=
    (w.add ((Weight.const (by norm_num : (0:ℝ) ≤ 3)).mul (w.pow 2))).add
      ((Weight.const (by norm_num : (0:ℝ) ≤ 4)).mul (w.pow 3))
  exact ((Weight.const (sq_nonneg A)).mul hw).gaussian.add
    ((((Weight.const (sq_nonneg A)).mul (w.pow 3)).mul
      (Weight.const (by positivity : 0 ≤ exp D / √π))).broad (exp_pos _))

theorem Localized.taylor_integral (u : Localized L A h ρ a) (q : SmoothBounds L p D)
    {R : ℝ → ℝ} (w : Weight R) {F : ℝ × ℝ → ℝ}
    (he : ∀ z ∈ seg L ×ˢ seg L,
      let r := disp h z
      |F z| ≤ h^2 * losses L h ρ a z *
        (cubicBound (R r) + (R r)^3 * exp (-perturb (oriented p) p h z))) :
    |∫ z, F z ∂selfPlan L h a| ≤ (2*A*∫ r, errorKernel A D R r)*h^3 := by
  rw [selfPlan_integral u.scale u.pos, show (2*A*∫ r, errorKernel A D R r)*h^3 =
      h^2*(2*A*∫ r, errorKernel A D R r)*h by ring]
  apply u.estimate (error_majorant w A D) (sq_nonneg h)
  intro z hz
  let r := disp h z
  have hr := w.nn r
  have hg := G_pos r
  have hc : 0 ≤ cubicBound (R r) := by unfold cubicBound; positivity
  have hh := u.pos
  have ht := hh.trans_le (losses_parts hh ρ a L z).1
  have h₁ : planDensity h a z ≤ A^2*(G r/h) := by
    rw [Localized.plan_formula]
    exact mul_le_mul_of_nonneg_right (u.mul_le z hz) (by positivity)
  change |planDensity h a z * F z| ≤ _
  rw [abs_mul,abs_of_pos (u.scale.density_pos hh z hz)]
  apply (mul_le_mul h₁ (he z hz) (abs_nonneg _) (by positivity)).trans
  have ht' := mul_le_mul_of_nonneg_left (tilted_decay q h z hz)
    (show 0 ≤ h^2*losses L h ρ a z*A^2*(R r)^3/h by positivity)
  unfold errorKernel
  unfold r at *
  simp only [div_eq_mul_inv] at ht' ⊢
  linarith only [ht']

end SinkhornBoundary
