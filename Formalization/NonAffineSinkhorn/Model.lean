module

public import Formalization.NonAffineSinkhorn.Skew
public import Formalization.NonAffineSinkhorn.Centered
public import Formalization.NonAffineSinkhorn.Volume
public import Formalization.NonAffineSinkhorn.Atoms

/-! The trial density on a compact support and its normalization relative
to a probability product. Here `d` is the Hessian volume density, `q` is
the square root of the density relative to that volume. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Function SinkhornBoundary
open scoped Topology NNReal RealInnerProductSpace
namespace NonAffineSinkhorn

structure Model (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  U : Set E
  T : E → E
  φ : E → ℝ
  M : E → E →L[ℝ] E
  d : E → ℝ
  q : E → ℝ
  j : E → ℝ
  R : E → ℝ
  m : ℝ → ℝ
  c : ℝ
  K : ℝ≥0
  L : ℝ≥0
  Q : ℝ≥0
  compact : IsCompact U
  convex : Convex ℝ U
  potential : ContDiff ℝ 3 φ
  gradient : ∀ x, HasGradientAt φ (T x) x
  smooth : ContDiff ℝ 2 T
  deriv : ∀ x ∈ U, HasFDerivAt T (M x) x
  elliptic : ∀ x ∈ U, ∀ v, c * ‖v‖^2 ≤ ⟪v,M x v⟫
  cpos : 0 < c
  lipM : LipschitzOnWith K M U
  cd : Continuous d
  det : ∀ x ∈ U, d x = √|(M x).det|
  dp : ∀ x ∈ U, 0 < d x
  cq : Continuous q
  qp : ∀ x ∈ U, 0 < q x
  lipq : LipschitzOnWith Q q U
  cj : Continuous j
  logdet : ∀ x ∈ U, j x = log (M x).det
  lipj : LipschitzOnWith L j U
  cr : Continuous R
  rn : ∀ x, 0 ≤ R x
  rp : ∀ x ∈ interior U, 0 < R x
  profile : IsProfile m

namespace Model
attribute [local instance] Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (s : Model E)

def f (x : s.U) := s.d x * (s.q x)^2
def g (x : s.U) := (s.q x)^2 / s.d x
def w (x : s.U) := s.q x
def v (h : ℝ) (x : s.U) := s.m (s.R x / h)
def scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (h : ℝ) := h^(finrank ℝ E) * Gaussian.mass E
def P (h : ℝ) := trialP (Subtype.val : s.U → E) (s.T ∘ Subtype.val) s.f s.g (s.v h)
  (h^2) (log (scale E h))
def V (h : ℝ) := tilt (Subtype.val : s.U → E) (s.T ∘ Subtype.val)
  (s.φ ∘ Subtype.val) (s.j ∘ Subtype.val) (h^2)

variable {h : ℝ}

theorem scale_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hh : 0 < h) : 0 < scale E h := by
  unfold scale Gaussian.mass
  positivity

theorem scale_log (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hh : 0 < h) :
    log (scale E h) = (finrank ℝ E:ℝ) * log (h * √π) := by
  unfold scale Gaussian.mass
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow pi_pos,
    log_mul hh.ne' (by positivity), log_sqrt pi_pos.le]
  ring

theorem cf : Continuous s.f :=
  (s.cd.comp continuous_subtype_val).mul ((s.cq.comp continuous_subtype_val).pow 2)

theorem cg : Continuous s.g :=
  ((s.cq.comp continuous_subtype_val).pow 2).div (s.cd.comp continuous_subtype_val)
    fun x => (s.dp _ x.property).ne'

theorem cw : Continuous s.w := s.cq.comp continuous_subtype_val

theorem cv (hh : 0 < h) : Continuous (s.v h) :=
  s.profile.cont.comp_continuous ((s.cr.comp continuous_subtype_val).div_const h)
    fun x => div_nonneg (s.rn x) hh.le

theorem fp (x : s.U) : 0 < s.f x :=
  mul_pos (s.dp _ x.property) (pow_pos (s.qp _ x.property) _)
theorem gp (x : s.U) : 0 < s.g x :=
  div_pos (pow_pos (s.qp _ x.property) _) (s.dp _ x.property)
theorem wp (x : s.U) : 0 < s.w x := s.qp _ x.property
theorem vp (hh : 0 < h) (x : s.U) : 0 < s.v h x :=
  s.profile.pos _ (div_nonneg (s.rn _) hh.le)
theorem pp (h : ℝ) (z) : 0 < s.P h z := exp_pos _

theorem amp (h : ℝ) (x : s.U) :
    amplitude s.f s.g (s.v h) (log (scale E h)) x =
      log (s.v h x) - log (s.w x) - log (scale E h)/2 := by
  have hd := s.dp _ x.property
  have hq := s.qp _ x.property
  rw [amplitude, f, g, w, log_mul hd.ne' (by positivity),
    log_div (by positivity) hd.ne', log_pow]
  ring

theorem P_eq (hh : 0 < h) (x y : s.U) :
    s.P h (x,y) = s.v h x * s.v h y /
      (s.w x * s.w y * scale E h) * exp (-symCost id s.T (x.val,y.val)/h^2) := by
  have hx := s.wp x
  have hy := s.wp y
  have hs := scale_pos E hh
  have hv := s.vp hh x
  have hv' := s.vp hh y
  rw [P, trialP, logSym, s.amp, s.amp]
  change exp (_ + _ - symCost id s.T (x.val,y.val)/h^2) = _
  rw [← exp_log (div_pos (mul_pos hv hv') (mul_pos (mul_pos hx hy) hs)),
    ← exp_add, log_div (by positivity) (by positivity),
    log_mul hv.ne' hv'.ne', log_mul (by positivity) hs.ne', log_mul hx.ne' hy.ne']
  congr 1
  ring

theorem cp (hh : 0 < h) : Continuous (s.P h) := by
  have ha : Continuous (amplitude s.f s.g (s.v h) (log (scale E h))) :=
    (((s.cv hh).log fun x => (s.vp hh x).ne').sub
      (((s.cf.log fun x => (s.fp x).ne').add (s.cg.log fun x => (s.gp x).ne')).div_const 4)).sub
        continuous_const
  have ht := s.smooth.continuous
  unfold P trialP logSym symCost
  fun_prop

theorem cV (h : ℝ) : Continuous (s.V h) := by
  have ht := s.smooth.continuous
  have hj := s.cj
  have hφ := s.potential.continuous
  unfold V tilt bregman symCost
  fun_prop

theorem lower : ∀ x ∈ s.U, ∀ y ∈ s.U, s.c * ‖y-x‖^2 ≤ symCost id s.T (x,y) :=
  fun _ hx _ hy => Chord.sym_lower s.convex (fun x _ => s.gradient x) s.deriv s.elliptic hx hy

theorem supporting (x y : s.U) : s.φ y + ⟪x.val-y.val,s.T y⟫ ≤ s.φ x := by
  have he := Chord.bregman_lower s.convex (fun x _ => s.gradient x) s.deriv s.elliptic
    x.property y.property
  have h₀ := (mul_nonneg s.cpos.le (sq_nonneg _)).trans he
  simp only [bregman, id_eq] at h₀
  linarith

theorem near : ∃ a > 0, ∀ h : ℝ, 0 < h → ∀ x y : s.U, dist x y ≤ 2*h →
    a / h^(finrank ℝ E) ≤ s.P h (x,y) := by
  obtain ⟨A,hA,_,_,ha⟩ := s.profile.bounds
  obtain ⟨D,hD⟩ := s.compact.exists_bound_of_continuousOn s.cq.continuousOn
  obtain ⟨K,hK⟩ := s.smooth.contDiffOn.exists_lipschitzOnWith (by norm_num) s.convex s.compact
  have hm : 0 < Gaussian.mass E := by unfold Gaussian.mass; positivity
  let B := |D|+1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A^2/(B^2 * Gaussian.mass E) * exp (-4*(K:ℝ)), by positivity, ?_⟩
  intro h hh x y hxy
  have hi (z : s.U) : A ≤ s.v h z := (ha _ (div_nonneg (s.rn _) hh.le)).1
  have hw (z : s.U) : s.w z ≤ B :=
    (le_abs_self _).trans ((hD _ z.property).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have he : symCost id s.T (x.val,y.val) ≤ 4*K*h^2 := by
    have hk := hK.dist_le_mul _ x.property _ y.property
    change dist x.val y.val ≤ 2*h at hxy
    rw [dist_eq_norm, dist_eq_norm] at hk
    rw [dist_eq_norm] at hxy
    apply (real_inner_le_norm _ _).trans
    have hl := hk.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
    exact (mul_le_mul hxy hl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hp : -4*(K:ℝ) ≤ -symCost id s.T (x.val,y.val)/h^2 := by
    rw [le_div_iff₀ (by positivity : 0 < h^2)]
    linarith
  rw [s.P_eq hh, mul_div_right_comm, div_div]
  have h₁ := s.wp x
  have h₂ := s.wp y
  have h₃ := scale_pos E hh
  have hvx := s.vp hh x
  have hvy := s.vp hh y
  refine mul_le_mul ?_ (exp_le_exp.mpr hp) (exp_pos _).le (by positivity)
  rw [sq, sq]
  apply div_le_div₀ (by positivity) (mul_le_mul (hi x) (hi y) hA.le (s.vp hh x).le)
    (by positivity)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (hw x) (hw y) h₂.le hB.le) h₃.le).trans_eq
  unfold scale
  ring

variable [MeasurableSpace E] [BorelSpace E]
def μ := weighted volume s.f

theorem pair_integral [IsProbabilityMeasure s.μ] {F : s.U × s.U → ℝ} (hc : Continuous F)
    (G : E → E → ℝ) (he : ∀ x y : s.U, s.f x * (s.f y * F (x,y)) = G x y) :
    (∫ z, F z ∂s.μ.prod s.μ) = ∫ x in s.U, ∫ y in s.U, G x y := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  rw [integral_prod F (compact_int hc)]
  unfold μ
  simp_rw [weighted_integral s.cf.measurable (fun x => (s.fp x).le), ← integral_const_mul, he,
    integral_subtype s.compact.measurableSet (G _),
    integral_subtype s.compact.measurableSet (fun x => ∫ y in s.U, G x y)]

theorem averages [IsProbabilityMeasure s.μ] : ∃ D > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
    Repair.Average s.μ (Repair.localAvg s.μ h) ∧
    domination s.μ (Repair.localAvg s.μ h) (s.P h) D := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  have : IsProbabilityMeasure (weighted volume s.f) := ‹IsProbabilityMeasure s.μ›
  obtain ⟨a,ha,b,hb,hv⟩ := Repair.ball_density s.compact s.convex s.cf s.fp
  obtain ⟨c,hc,hl⟩ := s.near
  refine ⟨(4/a + 4*b/a^2)/c, by positivity, fun h hh hh' => ?_⟩
  exact Repair.local_control (μ := s.μ) (P := curry (s.P h)) hh ha hb hc (pow_pos hh _)
    (hv h hh hh').1 (hv h hh hh').2 (fun _ _ => s.pp h _) (hl h hh)

end Model
end NonAffineSinkhorn
