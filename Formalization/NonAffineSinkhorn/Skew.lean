module

public import Formalization.NonAffineSinkhorn.Elliptic
public import Formalization.NonAffineSinkhorn.Dirichlet
public import Formalization.NonAffineSinkhorn.Wick

/-! Absolute tilt moments in every dimension. Both endpoint kernels in
the exponential Taylor bound are covered, including arbitrary long chords. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function SinkhornBoundary
open scoped Topology NNReal RealInnerProductSpace
namespace NonAffineSinkhorn.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {T : E → E} {M : E → E →L[ℝ] E} {φ j R d : E → ℝ} {m : ℝ → ℝ}
    {c θ : ℝ} {K L : ℝ≥0}

def W (φ j : E → ℝ) (x r : E) :=
  iteratedDeriv 3 (fun t : ℝ => φ (x+t • r)) 0 / 6 - fderiv ℝ j x r/4

def skewKernel (T : E → E) (φ j : E → ℝ) (m : ℝ → ℝ) (R d : E → ℝ)
    (n : ℕ) (θ h : ℝ) (x y : E) :=
  let v := tilt id T φ j (h^2) (x,y)
  wgt m R d h x * wgt m R d h y * |v/h|^n * exp (-symCost id T (x,y)/h^2 - θ*v)

def skewLimit (T : E → E) (φ j d : E → ℝ) (n : ℕ) (x r : E) :=
  d x^2 * |W φ j x r|^n * exp (-⟪r,fderiv ℝ T x r⟫)

theorem linear_gauss (r a : ℝ) (hc : 0 < c) :
    a*r - c*r^2 ≤ a^2/(2*c) - (c/2)*r^2 := by
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2*c)]
  linarith only [sq_nonneg (a-c*r)]

theorem gauss_envelope {p v r A B C : ℝ} (n : ℕ) (hc : 0 < c)
    (hv : |v| ≤ A*exp r) (hp : p ≤ B - c*r^2) {u : ℝ} (hu : |u| ≤ C) :
    ‖u * |v|^n * exp p‖ ≤
      C * A^n * exp (B + (n:ℝ)^2/(2*c)) * exp (-(c/2)*r^2) := by
  have hC := (abs_nonneg _).trans hu
  have h₀ := (abs_nonneg _).trans hv
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_abs, abs_of_pos (exp_pos _)]
  apply (mul_le_mul (mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hv n)
    (by positivity) hC) (exp_le_exp.mpr hp) (exp_pos _).le (by positivity)).trans
  rw [mul_pow, ← exp_nat_mul, ← mul_assoc, mul_assoc (C*A^n), ← exp_add,
    mul_assoc (C*A^n), ← exp_add]
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left h₀ (exp_pos _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [linear_gauss r n hc]

section
variable [CompleteSpace E]

theorem tilt_bound (hu : Convex ℝ U) (hg : ∀ z ∈ U, HasGradientAt φ (T z) z)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z) (hK : LipschitzOnWith K M U)
    (hL : LipschitzOnWith L j U) {h : ℝ} (hh : 0 < h) {x : E} (hx : x ∈ U)
    (r : E) (hy : x+h • r ∈ U) :
    |tilt id T φ j (h^2) (x,x+h • r) / h| ≤ (6*(K:ℝ) + L) * exp ‖r‖ := by
  have ha := Chord.skew_bound hu hg hM hK hx hy
  have hb := hL.dist_le_mul _ hy _ hx
  rw [Real.dist_eq, dist_eq_norm] at hb
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at ha hb
  rw [tilt, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_div, abs_of_pos (pow_pos hh 2), abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply (add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 4))).trans
  have a := Real.pow_div_factorial_le_exp ‖r‖ (norm_nonneg _) 3
  norm_num [Nat.factorial] at a
  have b : ‖r‖ / 4 ≤ exp ‖r‖ := by linarith [add_one_le_exp ‖r‖, norm_nonneg r]
  calc
    _ = ((K:ℝ)*‖r‖^3 + L*(‖r‖/4))*h := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      linarith only [mul_le_mul_of_nonneg_left a K.coe_nonneg,
        mul_le_mul_of_nonneg_left b L.coe_nonneg]

theorem interpolated_bound (hu : Convex ℝ U) (hg : ∀ z ∈ U, HasGradientAt φ (T z) z)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z)
    (he : ∀ z ∈ U, ∀ v, c * ‖v‖^2 ≤ ⟪v,M z v⟫)
    (hθ : θ ∈ Icc (0:ℝ) 1) {B : ℝ} (hj : ∀ x ∈ U, |j x| ≤ B)
    {h : ℝ} (hh : 0 < h) {x : E} (hx : x ∈ U) (r : E) (hy : x+h • r ∈ U) :
    -symCost id T (x,x+h • r)/h^2 - θ*tilt id T φ j (h^2) (x,x+h • r) ≤
      B/2 - c*‖r‖^2 := by
  have a := Chord.bregman_lower hu hg hM he hx hy
  have b := Chord.sym_lower hu hg hM he hx hy
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at a b
  have ha : c*‖r‖^2 ≤ bregman id T φ (x,x+h • r)/h^2 :=
    (le_div_iff₀ (by positivity : 0 < h^2)).mpr (by linarith only [a])
  have hb : c*‖r‖^2 ≤ symCost id T (x,x+h • r)/h^2 :=
    (le_div_iff₀ (by positivity : 0 < h^2)).mpr (by linarith only [b])
  have h₁ : j (x+h • r) - j x ≤ 2*B := by
    linarith [(abs_le.mp (hj x hx)).1,(abs_le.mp (hj _ hy)).2]
  have hB := (abs_nonneg _).trans (hj _ hx)
  rw [tilt, sub_div, neg_div]
  linarith only [mul_le_mul_of_nonneg_left ha hθ.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hθ.2), mul_le_mul_of_nonneg_left h₁ hθ.1,
    mul_le_mul_of_nonneg_right hθ.2 hB]

theorem W_limit (hφ : ContDiff ℝ 3 φ) (hg : ∀ z, HasGradientAt φ (T z) z)
    {x : E} (hj : DifferentiableAt ℝ j x) (r : E) :
    Tendsto (fun h : ℝ => tilt id T φ j (h^2) (x,x+h • r)/h) (𝓝[>] 0) (𝓝 (W φ j x r)) := by
  have e := (hj.hasFDerivAt.hasLineDerivAt r).tendsto_slope_zero_right
  apply ((Chord.skew_limit hφ hg x r).sub (e.div_const 4)).congr
  intro h
  simp only [smul_eq_mul, tilt]
  ring

theorem skew_kernel_limit (hφ : ContDiff ℝ 3 φ) (hg : ∀ z, HasGradientAt φ (T z) z)
    {x : E} (ht : DifferentiableAt ℝ T x) (hj : DifferentiableAt ℝ j x)
    (hm : IsProfile m) (hR : ContinuousAt R x) (hr : 0 < R x) (hd : ContinuousAt d x)
    (n : ℕ) (θ : ℝ) (r : E) :
    Tendsto (fun h : ℝ => skewKernel T φ j m R d n θ h x (x+h • r)) (𝓝[>] 0)
      (𝓝 (skewLimit T φ j d n x r)) := by
  have hw (a : E) : Tendsto (fun h : ℝ => wgt m R d h (x+h • a)) (𝓝[>] 0) (𝓝 (d x)) := by
    simpa only [Function.comp_def, mul_one, wgt] using
      (hd.tendsto.comp (move x a)).mul (profile_limit hm hR hr a)
  have hx : Tendsto (fun h : ℝ => wgt m R d h x) (𝓝[>] 0) (𝓝 (d x)) := by
    simpa using hw 0
  have hv := W_limit hφ hg hj r
  have hz : Tendsto (fun h : ℝ => tilt id T φ j (h^2) (x,x+h • r)) (𝓝[>] 0) (𝓝 0) := by
    have a := hv.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
    rw [mul_zero] at a
    apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_mul_cancel₀ _ (show 0 < h from hh).ne'
  simpa only [skewKernel, skewLimit, neg_div, mul_zero, sub_zero, ← sq] using
    ((hx.mul (hw r)).mul (hv.abs.pow n)).mul
      ((sym_limit ht r).neg.sub (hz.const_mul θ)).rexp

end

theorem skew_moment [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hk : IsCompact U) (hu : Convex ℝ U) (hc : 0 < c)
    (hφ : ContDiff ℝ 3 φ) (hg : ∀ z, HasGradientAt φ (T z) z) (ht : Measurable T)
    (hM : ∀ z ∈ U, HasFDerivAt T (M z) z) (he : ∀ z ∈ U, ∀ v, c * ‖v‖^2 ≤ ⟪v,M z v⟫)
    (hK : LipschitzOnWith K M U) (hj : Continuous j) (hL : LipschitzOnWith L j U)
    (hm : IsProfile m) (hR : Continuous R) (hR₀ : ∀ x, 0 ≤ R x)
    (hr : ∀ x ∈ interior U, 0 < R x) (hd : Continuous d)
    (n : ℕ) (hθ : θ ∈ Icc (0:ℝ) 1) :
    Tendsto (fun h => (∫ x in U, ∫ y in U, skewKernel T φ j m R d n θ h x y) /
      h^(finrank ℝ E)) (𝓝[>] 0) (𝓝 (∫ x in U, ∫ r, skewLimit T φ j d n x r)) := by
  obtain ⟨A,hA⟩ := hm.abs_bound
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hj.continuousOn
  have hw (h : ℝ) (hh : 0 < h) (x : E) (hx : x ∈ U) : |wgt m R d h x| ≤ D*A := by
    have h₁ : |d x| ≤ D := hD x hx
    rw [wgt, abs_mul]
    exact mul_le_mul h₁ (hA _ (div_nonneg (hR₀ x) hh.le)) (abs_nonneg _)
      ((abs_nonneg _).trans h₁)
  apply pair_limit hk ((Gaussian.gauss_int (E := E) (half_pos hc)).const_mul
    ((D*A)^2 * (6*(K:ℝ)+L)^n * exp (B/2+(n:ℝ)^2/(2*c)))) (fun _ => by positivity)
  · intro h hh
    have hm' : Continuous (fun x => m (R x / h)) := hm.cont.comp_continuous
      (hR.div_const _) (fun x => div_nonneg (hR₀ x) hh.le)
    have hw' : Continuous (wgt m R d h) := hd.mul hm'
    have hf := hφ.continuous
    unfold uncurry skewKernel tilt bregman symCost
    fun_prop
  · intro h hh x hx r hy
    apply gauss_envelope n hc (tilt_bound hu (fun z _ => hg z) hM hK hL hh hx r hy)
      (interpolated_bound hu (fun z _ => hg z) hM he hθ hB hh hx r hy)
    rw [abs_mul, sq]
    exact mul_le_mul (hw h hh _ hx) (hw h hh _ hy) (abs_nonneg _)
      ((abs_nonneg _).trans (hw h hh x hx))
  · filter_upwards [interior_ae hk hu,
      ae_restrict_of_ae (hL.ae_differentiableWithinAt_of_mem_of_real (μ := volume))] with x hx hxj
    exact ⟨hx, skew_kernel_limit hφ hg (hM x (interior_subset hx)).differentiableAt
      ((hxj (interior_subset hx)).differentiableAt (mem_interior_iff_mem_nhds.mp hx))
      hm hR.continuousAt (hr x hx) hd.continuousAt n θ⟩

end NonAffineSinkhorn.Local
