module

public import Formalization.NonAffineSinkhorn.Gaussian
public import Formalization.SinkhornBoundary.HalfLine

/-! Curvature in the quadratic graph model. The derivative is taken through
the *joint* unbounded integral in normal depth and tangential displacement.
The conversion of an actual curved domain to this model is a separate issue. -/
@[expose] public noncomputable section
open MeasureTheory Real SinkhornBoundary
open scoped RealInnerProductSpace Topology

namespace NonAffineSinkhorn.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]

def bend (κ : ι → ℝ) (u : ι → E) (x : E) :=
  ∑ i, (κ i / 2) * ⟪u i,x⟫^2

def mean (κ : ι → ℝ) (u : ι → E) := ∑ i, κ i * ⟪u i,u i⟫

theorem bend_cont (κ : ι → ℝ) (u : ι → E) : Continuous (bend κ u) := by
  unfold bend
  fun_prop

theorem bend_bound (κ : ι → ℝ) (u : ι → E) :
    ∃ K > 0, ∀ x, |bend κ u x| ≤ K * ‖x‖^2 := by
  let k := ∑ i, |κ i / 2| * ‖u i‖^2
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨k + 1, by positivity, fun x => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _))
  unfold k bend
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_pow, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) (abs_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem bend_integral (κ : ι → ℝ) (u : ι → E) :
    (∫ x, bend κ u x * exp (-‖x‖^2)) = mean κ u / 4 * Gaussian.mass E := by
  have e (x : E) : bend κ u x * exp (-‖x‖^2) =
      ∑ i, (κ i / 2) * Gaussian.mon (u i) (u i) 2 0 x := by
    simp [bend, Gaussian.mon, Finset.sum_mul, mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (Gaussian.mon_int _ _ _ _).const_mul _),
    mean, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  change _ * Gaussian.moment (u i) (u i) 2 0 = _
  rw [Gaussian.m20]
  ring

def A (m : ℝ → ℝ) (s : ℝ) := ∫ t, G (s-t) * m t ∂ν

def density (m : ℝ → ℝ) (b : E → ℝ) (h : ℝ) (z : ℝ × E) :=
  m z.1 * (A m z.1 - A m (z.1 - h * b z.2)) * exp (-‖z.2‖^2)

def slope (m : ℝ → ℝ) (b : E → ℝ) (h : ℝ) (z : ℝ × E) :=
  (m z.1 * row ν Gd m (z.1 - h * b z.2)) * (b z.2 * exp (-‖z.2‖^2))

variable {m : ℝ → ℝ} {b : E → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_deriv (hm : IsProfile m) (b : E → ℝ) (h : ℝ) (z : ℝ × E) :
    HasDerivAt (fun t => density m b t z) (slope m b h z) h := by
  obtain ⟨B,hB⟩ := hm.abs_bound
  have ha : HasDerivAt (A m) (row ν Gd m (z.1-h*b z.2)) (z.1-h*b z.2) :=
    row_deriv hm.cont hB _
  have d := ha.comp h (((hasDerivAt_id' h).mul_const (b z.2)).const_sub z.1)
  unfold density slope
  convert! (((d.const_sub (A m z.1)).const_mul (m z.1)).mul_const (exp (-‖z.2‖^2))) using 1
  ring

theorem slope_dom {B D c K s r a h : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : 0 < c) (hK : 0 < K) (ha : |a| ≤ K*r^2)
    (hh : |h| < 1 / (2*c*K)) {m₀ w : ℝ}
    (hm : |m₀| ≤ B) (hw : |w| ≤ D * exp (-c*(s-h*a))) :
    |m₀ * w * (a * exp (-r^2))| ≤
      B * D * exp (-c*s) * (K * 4 * exp (-(1/4)*r^2)) := by
  have hx : c*h*a ≤ r^2/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, abs_of_pos hc]
    have h₁ := mul_le_mul_of_nonneg_right
      ((lt_div_iff₀ (by positivity : (0:ℝ) < 2*c*K)).mp hh).le (sq_nonneg r)
    have h₂ := mul_le_mul_of_nonneg_left ha (mul_nonneg hc.le (abs_nonneg h))
    nlinarith only [h₁, h₂]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  apply (mul_le_mul (mul_le_mul hm hw (abs_nonneg _) hB)
    (mul_le_mul_of_nonneg_right ha (exp_pos _).le) (by positivity) (by positivity)).trans
  have hpow : r^2 ≤ 4 * exp (r^2/4) := by linarith [add_one_le_exp (r^2/4)]
  calc
    _ = B * D * K * (r^2 * exp (-c*(s-h*a) + -r^2)) := by rw [exp_add]; ring
    _ ≤ B * D * K * ((4 * exp (r^2/4)) * exp (-c*s - r^2/2)) := by
      gcongr
      linarith
    _ = _ := by
      rw [mul_assoc (4:ℝ), ← exp_add, show r^2/4 + (-c*s-r^2/2) =
        -c*s + -(1/4)*r^2 by ring, exp_add]
      ring

theorem slope_majorant (hm : IsProfile m) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x, |b x| ≤ K * ‖x‖^2) :
    ∃ δ > 0, ∃ F : ℝ × E → ℝ, Integrable F (ν.prod volume) ∧
      ∀ᵐ z ∂ν.prod volume, ∀ h ∈ Metric.ball (0:ℝ) δ, ‖slope m b h z‖ ≤ F z := by
  obtain ⟨c,hc,C,hC,hd⟩ := hm.decay
  obtain ⟨B,hB⟩ := hm.abs_bound
  let D := exp (c^2/4)/√π + 4*C*exp (c^2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hB₀ := (abs_nonneg _).trans (hB 0 le_rfl)
  have i : Integrable (fun s => B * D * exp (-c*s)) ν := by
    apply integrable_of_exp_bound (A := B*D) hc (by fun_prop)
    intro s _
    rw [abs_of_nonneg (by positivity : 0 ≤ B*D*exp (-c*s))]
  have j := (Gaussian.gauss_int (E := E) (by norm_num : (0:ℝ) < 1/4)).const_mul (K*4)
  refine ⟨1 / (2*c*K), by positivity, _, i.mul_prod j, ?_⟩
  have hs : ∀ᵐ z : ℝ × E ∂ν.prod volume, 0 ≤ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_ray
  filter_upwards [hs] with z hz
  intro h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [Real.norm_eq_abs]
  exact slope_dom hB₀ hD hc hK (hb z.2) hh (hB _ hz)
    (row_Gd_decay hm.cont hm.abs_bound hC hd _)

def defect (m : ℝ → ℝ) (b : E → ℝ) (h : ℝ) :=
  (∫ z, density m b h z ∂ν.prod volume) / Gaussian.mass E

theorem graph_derivative (hm : IsProfile m) (κ : ι → ℝ) (u : ι → E) :
    HasDerivAt (defect m (bend κ u)) (mean κ u / 8) 0 := by
  let b := bend κ u
  obtain ⟨K,hK,hb⟩ := bend_bound κ u
  obtain ⟨δ,hδ,F,hi,hf⟩ := slope_majorant hm hK hb
  obtain ⟨B,hB⟩ := hm.abs_bound
  have ha : Continuous (A m) := continuous_iff_continuousAt.mpr fun s =>
    (row_deriv hm.cont hB s).continuousAt
  have hbm : Continuous b := bend_cont κ u
  have hm₁ : AEStronglyMeasurable (fun z : ℝ × E => m z.1) (ν.prod volume) :=
    (hm.cont.aestronglyMeasurable measurableSet_Ici).comp_fst
  have hc (h : ℝ) : AEStronglyMeasurable (density m b h) (ν.prod volume) := by
    unfold density
    exact (hm₁.mul (by fun_prop)).mul (by fun_prop)
  have he : slope m b 0 = fun z => flux m z.1 * (b z.2 * exp (-‖z.2‖^2)) := by
    funext z
    simp [slope, flux]
  have hs : AEStronglyMeasurable (slope m b 0) (ν.prod volume) := by
    rw [he]
    exact hm.flux_int.aestronglyMeasurable.comp_fst.mul (by fun_prop)
  have h₀ : Integrable (density m b 0) (ν.prod volume) := by
    simp [show density m b 0 = 0 by funext z; simp [density]]
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density m b) (F' := slope m b) (Metric.ball_mem_nhds (0:ℝ) hδ)
    (.of_forall hc) h₀ hs hf hi (.of_forall fun z h _ => density_deriv hm b h z)).2
  rw [he, integral_prod_mul (flux m) (fun x => b x * exp (-‖x‖^2)), hm.integral_flux,
    show b = bend κ u from rfl, bend_integral] at d
  have hp : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  unfold defect
  convert! d.div_const (Gaussian.mass E) using 1
  field_simp
  ring

end NonAffineSinkhorn.Curvature
