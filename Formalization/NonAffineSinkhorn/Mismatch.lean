module

public import Formalization.NonAffineSinkhorn.Flux

/-! Evaluate the quadratic error of a finite flux in the probability
product. No convergence in the number of patches is used here. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Local Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E} {F : ℝ → E → E → ℝ} {G : E → E → ℝ}

namespace Model
variable (s : Model E)

def dq (x : E) := s.d x * s.q x
def pref (h : ℝ) (x y : E) := wgt s.m s.R s.dq h x * wgt s.m s.R s.dq h y
def base (h : ℝ) (x y : E) := s.pref h x y * exp (-symCost id s.T (x,y)/h^2)
def flat (x r : E) := s.dq x ^ 2 * exp (-⟪r,fderiv ℝ s.T x r⟫)

theorem dq_pos {x : E} (hx : x ∈ s.U) : 0 < s.dq x := mul_pos (s.dp _ hx) (s.qp _ hx)

theorem cdq : Continuous s.dq := s.cd.mul s.cq

theorem dq_bounds : ∃ a > 0, ∃ b > 0, ∀ x ∈ s.U, a ≤ s.dq x ∧ s.dq x ≤ b := by
  rcases s.U.eq_empty_or_nonempty with he|hn
  · exact ⟨1,one_pos,1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hl⟩ := s.compact.exists_isMinOn hn s.cdq.continuousOn
  obtain ⟨y,hy,hu⟩ := s.compact.exists_isMaxOn hn s.cdq.continuousOn
  exact ⟨_,s.dq_pos hx,_,s.dq_pos hy,fun _ hz => ⟨hl hz,hu hz⟩⟩

theorem pref_bounds : ∃ a > 0, ∃ b > 0, ∀ h : ℝ, 0 < h → ∀ x ∈ s.U, ∀ y ∈ s.U,
    a ≤ s.pref h x y ∧ s.pref h x y ≤ b := by
  obtain ⟨a,ha,b,hb,hd⟩ := s.dq_bounds
  obtain ⟨m,hm,M,hM,h⟩ := s.profile.bounds
  have hp := hm.trans_le hM
  refine ⟨(a*m)^2, by positivity,(b*M)^2,by positivity,?_⟩
  intro t ht x hx y hy
  have he (z : E) (hz : z ∈ s.U) :
      a*m ≤ wgt s.m s.R s.dq t z ∧ wgt s.m s.R s.dq t z ≤ b*M := by
    have hv := h _ (div_nonneg (s.rn z) ht.le)
    exact ⟨mul_le_mul (hd z hz).1 hv.1 hm.le (s.dq_pos hz).le,
      mul_le_mul (hd z hz).2 hv.2 (hm.le.trans hv.1) hb.le⟩
  have h₁ := he x hx
  have h₂ := he y hy
  rw [sq, sq]
  exact ⟨mul_le_mul h₁.1 h₂.1 (by positivity) ((mul_pos ha hm).le.trans h₁.1),
    mul_le_mul h₁.2 h₂.2 ((mul_pos ha hm).le.trans h₂.1) (by positivity)⟩

theorem base_eq {h : ℝ} (hh : 0 < h) (x y : s.U) :
    s.f x * s.f y * s.P h (x,y) = s.base h x y / scale E h := by
  have hx := s.qp _ x.property
  have hy := s.qp _ y.property
  rw [s.P_eq hh]
  simp only [f,w,v,base,pref,wgt,dq]
  field_simp

theorem base_cont {h : ℝ} (hh : 0 < h) : Continuous (uncurry (s.base h)) := by
  have hm : Continuous (fun x => s.m (s.R x/h)) := s.profile.cont.comp_continuous
    (s.cr.div_const h) fun x => div_nonneg (s.rn x) hh.le
  have hw : Continuous (wgt s.m s.R s.dq h) := s.cdq.mul hm
  have ht := s.smooth.continuous
  unfold uncurry base pref symCost
  fun_prop

theorem base_limit {x : E} (hx : x ∈ interior s.U) (r : E) :
    Tendsto (fun h : ℝ => s.base h x (x+h • r)) (𝓝[>] 0) (𝓝 (s.flat x r)) := by
  have h := skew_kernel_limit s.potential s.gradient (s.deriv x (interior_subset hx)).differentiableAt
    (s.diff_j hx) s.profile s.cr.continuousAt (s.rp _ hx) s.cdq.continuousAt 0 0 r
  simpa only [base, pref, flat, skewKernel, skewLimit, pow_zero, mul_one, zero_mul, sub_zero,
    neg_div] using h

theorem flat_pos {x : E} (hx : x ∈ s.U) (r : E) : 0 < s.flat x r :=
  mul_pos (pow_pos (s.dq_pos hx) _) (exp_pos _)

def correction (F : ℝ → E → E → ℝ) (h : ℝ) (z : s.U × s.U) :=
  -h * F h z.1 z.2 / (scale E h * (s.f z.1 * s.f z.2))

def errKernel (F : ℝ → E → E → ℝ) (h : ℝ) (x y : E) :=
  s.base h x y * (tilt id s.T s.φ s.j (h^2) (x,y)/h - F h x y / s.base h x y)^2

def errLimit (G : E → E → ℝ) (x r : E) :=
  s.flat x r * (W s.φ s.j x r - G x r / s.flat x r)^2

end Model

namespace Flow
variable [MeasurableSpace E] [BorelSpace E] (a : Flow s F G)

include a

theorem relative : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ x ∈ s.U, ∀ y ∈ s.U,
    |F h x y| ≤ C * s.base h x y := by
  obtain ⟨B,hB,hb⟩ := a.bound
  obtain ⟨m,hm,_,_,hd⟩ := s.pref_bounds
  refine ⟨B/m, by positivity, fun h hh x hx y hy => ?_⟩
  let r := h⁻¹ • (y-x)
  have e : x+h • r = y := by unfold r; rw [smul_inv_smul₀ hh.ne', add_sub_cancel]
  have h₁ := hb h hh _ hx r (e.symm ▸ hy)
  rw [e] at h₁
  apply h₁.trans
  rw [base, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (div_mul_cancel₀ B hm.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (hd h hh _ hx _ hy).1 (by positivity))

theorem correction_cont {h : ℝ} (hh : 0 < h) : Continuous (s.correction F h) := by
  have hc : Continuous (fun z : s.U × s.U => (z.1.val,z.2.val)) := by fun_prop
  exact (continuous_const.mul ((a.cont h hh).comp hc)).div
    (continuous_const.mul ((s.cf.comp continuous_fst).mul (s.cf.comp continuous_snd)))
    (fun z => (mul_pos (scale_pos E hh) (mul_pos (s.fp _) (s.fp _))).ne')

theorem correction_margins {h : ℝ} (hh : 0 < h) (x : s.U) :
    (∫ y, s.correction F h (x,y) ∂s.μ) = 0 ∧ (∫ y, s.correction F h (y,x) ∂s.μ) = 0 := by
  have e (y : s.U) :
      s.f y * s.correction F h (x,y) = -h / (scale E h*s.f x) * F h x y := by
    have := s.fp y
    unfold correction
    field_simp
  have e' (y : s.U) :
      s.f y * s.correction F h (y,x) = -h / (scale E h*s.f x) * F h y x := by
    have := s.fp y
    unfold correction
    field_simp
  obtain ⟨hr,hc⟩ := a.margins h hh _ x.property
  simp_rw [μ, weighted_integral s.cf.measurable (fun y => (s.fp y).le), e, e', integral_const_mul,
    integral_subtype s.compact.measurableSet (F h x),
    integral_subtype s.compact.measurableSet (fun y => F h y x), hr, hc, mul_zero, and_self]

theorem correction_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ z,
    |s.correction F h z| ≤ C*h*s.P h z := by
  obtain ⟨C,hC,hb⟩ := a.relative
  refine ⟨C,hC,fun h hh ⟨x,y⟩ => ?_⟩
  have hp := mul_pos (scale_pos E hh) (mul_pos (s.fp x) (s.fp y))
  rw [correction, abs_div, abs_of_pos hp, abs_mul, abs_neg, abs_of_pos hh, div_le_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left (hb _ hh _ x.property _ y.property) hh.le).trans_eq
  have e := (eq_div_iff (scale_pos E hh).ne').mp (s.base_eq hh x y)
  rw [← e]
  ring

theorem err_limit {x : E} (hx : x ∈ interior s.U) (r : E) :
    Tendsto (fun h : ℝ => s.errKernel F h x (x+h • r)) (𝓝[>] 0) (𝓝 (s.errLimit G x r)) :=
  (s.base_limit hx r).mul (((W_limit s.potential s.gradient (s.diff_j hx) r).sub
    ((a.limit x r).div (s.base_limit hx r) (s.flat_pos (interior_subset hx) r).ne')).pow 2)

theorem err_pair :
    Tendsto (fun h => (∫ x in s.U, ∫ y in s.U, s.errKernel F h x y)/h^(finrank ℝ E))
      (𝓝[>] 0) (𝓝 (∫ x in s.U, ∫ r, s.errLimit G x r)) := by
  obtain ⟨m,hm,B,hB,hb⟩ := s.pref_bounds
  obtain ⟨C,hC,hc⟩ := a.relative
  apply pair_limit s.compact ((Gaussian.gauss_int (E := E) (half_pos s.cpos)).const_mul
    (B*(6*(s.K:ℝ)+s.L+C)^2 * exp (0+((2:ℕ):ℝ)^2/(2*s.c)))) (fun _ => by positivity)
  · intro h hh
    have ht := s.smooth.continuous
    have hj := s.cj
    have hp := s.potential.continuous
    have h₁ := (s.base_cont hh).measurable
    have h₂ := (a.cont h hh).measurable
    exact h₁.mul ((Measurable.sub (by unfold tilt bregman symCost; fun_prop)
      (h₂.div h₁)).pow_const 2)
  · intro h hh x hx r hy
    have h₁ := tilt_bound s.convex (fun x _ => s.gradient x) s.deriv s.lipM s.lipj hh hx r hy
    have hv := hb h hh _ hx _ hy
    have hp : 0 < s.base h x (x+h • r) := mul_pos (hm.trans_le hv.1) (exp_pos _)
    have h₂ : |F h x (x+h • r)/s.base h x (x+h • r)| ≤ C * exp ‖r‖ := by
      rw [abs_div, abs_of_pos hp]
      exact ((div_le_iff₀ hp).mpr (hc h hh _ hx _ hy)).trans
        (le_mul_of_one_le_right hC (one_le_exp (norm_nonneg _)))
    have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
    rw [← add_mul] at h₃
    have hu := gauss_envelope 2 s.cpos h₃ (s.exp_bound hx hh hy)
      ((abs_of_pos (hm.trans_le hv.1)).le.trans hv.2)
    rw [sq_abs, mul_right_comm] at hu
    exact hu
  · filter_upwards [interior_ae s.compact s.convex] with x hx
    exact ⟨hx,a.err_limit hx⟩

variable [IsProbabilityMeasure s.μ]

theorem mismatch_eq {h : ℝ} (hh : 0 < h) :
    mismatch s.μ (s.P h) (s.correction F h) (s.V h) / h^2 =
      (∫ x in s.U, ∫ y in s.U, s.errKernel F h x y) / scale E h := by
  have hc := a.correction_cont hh
  have hp := s.cp hh
  have hv := s.cV h
  rw [mismatch, ← integral_div, ← integral_div]
  simp_rw [← integral_div]
  apply s.pair_integral
    ((hp.mul ((((hc.div hp (fun z => (s.pp _ z).ne')).add hv).pow 2))).div_const _)
  intro x y
  have hs := scale_pos E hh
  have hx := s.fp x
  have hy := s.fp y
  have hz := s.pp h (x,y)
  have he := (eq_div_iff hs.ne').mp (s.base_eq hh x y)
  change s.f x * (s.f y * (s.P h (x,y) * (s.correction F h (x,y)/s.P h (x,y) +
    s.V h (x,y))^2/h^2)) = s.base h x y * (s.V h (x,y)/h - F h x y/s.base h x y)^2/_
  rw [correction, ← he]
  field_simp
  ring

theorem mismatch_limit :
    Tendsto (fun h => mismatch s.μ (s.P h) (s.correction F h) (s.V h) / h^2) (𝓝[>] 0)
      (𝓝 ((∫ x in s.U, ∫ r, s.errLimit G x r)/Gaussian.mass E)) := by
  apply (a.err_pair.div_const (Gaussian.mass E)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [a.mismatch_eq hh, div_div, scale]

end Flow
end NonAffineSinkhorn
