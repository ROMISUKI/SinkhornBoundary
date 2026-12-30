module

public import Formalization.NonAffineSinkhorn.Subtraction
public import Formalization.NonAffineSinkhorn.Ambient
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Building the analytic model from a convex body, a density, and
a strongly elliptic gradient. The ambient density is zero off the body. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace NNReal
namespace NonAffineSinkhorn

structure Body (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  U : Set E
  o : E
  F : E → ℝ
  f : E → ℝ
  compact : IsCompact U
  convex : Convex ℝ U
  center : o ∈ interior U
  smooth : ContDiff ℝ 2 F
  inside : ∀ x ∈ interior U, 0 < F x
  zero : ∀ x ∈ U, x ∉ interior U → F x = 0
  regular : ∀ x ∈ U, x ∉ interior U → fderiv ℝ F x ≠ 0
  density : ContDiffOn ℝ 1 f U
  positive : ∀ x ∈ U, 0 < f x

namespace Body
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Gradient [FiniteDimensional ℝ E] (X : Body E) where
  T : E → E
  φ : E → ℝ
  ellipticity : ℝ
  pos : 0 < ellipticity
  potential : ContDiff ℝ 3 φ
  grad : ∀ x, HasGradientAt φ (T x) x
  smooth : ContDiff ℝ 2 T
  lower : ∀ x ∈ X.U, ∀ v, ellipticity * ‖v‖^2 ≤ ⟪v,fderiv ℝ T x v⟫

variable [FiniteDimensional ℝ E]
variable (X : Body E)

def identity : X.Gradient where
  T := id
  φ := fun x => (1/2:ℝ)*‖x‖^2
  ellipticity := 1
  pos := one_pos
  potential := contDiff_const.mul (contDiff_norm_sq ℝ)
  grad := Radial.grad
  smooth := contDiff_id
  lower := by intros; simp

omit [FiniteDimensional ℝ E] in
theorem retraction : ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ X.U) ∧ ∀ x ∈ X.U, r x = x :=
  retract_convex ⟨X.o,interior_subset X.center⟩ X.compact.isComplete X.convex

def r := X.retraction.choose
omit [FiniteDimensional ℝ E] in
theorem cr : Continuous X.r := X.retraction.choose_spec.1
omit [FiniteDimensional ℝ E] in
theorem rm : ∀ x, X.r x ∈ X.U := X.retraction.choose_spec.2.1
omit [FiniteDimensional ℝ E] in
theorem re : ∀ x ∈ X.U, X.r x = x := X.retraction.choose_spec.2.2

def ext := X.f ∘ X.r
omit [FiniteDimensional ℝ E] in
theorem ext_eq (x : E) (hx : x ∈ X.U) : X.ext x = X.f x := by rw [ext,comp_apply,X.re _ hx]
omit [FiniteDimensional ℝ E] in
theorem ext_cont : Continuous X.ext := X.density.continuousOn.comp_continuous X.cr X.rm
omit [FiniteDimensional ℝ E] in
theorem ext_smooth : ContDiffOn ℝ 1 X.ext X.U :=
  X.density.congr fun x hx => X.ext_eq x hx

omit [FiniteDimensional ℝ E] in
theorem lip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : E → V}
    (hg : ContDiffOn ℝ 1 g X.U) : ∃ K, LipschitzOnWith K g X.U :=
  hg.exists_lipschitzOnWith one_ne_zero X.convex X.compact

namespace Gradient
variable {X} (P : X.Gradient)

theorem det_ne (x : E) (hx : x ∈ X.U) : (fderiv ℝ P.T x).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hne⟩ := (LinearMap.ker _).ne_bot_iff.mp
    (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ P.T x).toLinearMap) h).ne'
  change fderiv ℝ P.T x v = 0 at hv
  have he := P.lower x hx v
  rw [hv,inner_zero_right] at he
  exact not_lt.mpr he (mul_pos P.pos (pow_pos (norm_pos_iff.mpr hne) _))

def vol (x : E) := √|(fderiv ℝ P.T x).det|
def root (x : E) := √(X.f x / P.vol x)
def logdet (x : E) := log (fderiv ℝ P.T x).det

theorem vol_pos (x : E) (hx : x ∈ X.U) : 0 < P.vol x :=
  sqrt_pos.mpr (abs_pos.mpr (P.det_ne x hx))

theorem det_smooth : ContDiff ℝ 1 (fun x => (fderiv ℝ P.T x).det) :=
  Chart.det_smooth.comp (P.smooth.fderiv_right (m := 1) (by norm_num))

theorem vol_smooth : ContDiffOn ℝ 1 P.vol X.U :=
  (P.det_smooth.contDiffOn.abs P.det_ne).sqrt fun x hx => (abs_pos.mpr (P.det_ne x hx)).ne'

theorem root_smooth : ContDiffOn ℝ 1 P.root X.U :=
  (X.density.div P.vol_smooth (fun x hx => (P.vol_pos x hx).ne')).sqrt
    fun x hx => (div_pos (X.positive x hx) (P.vol_pos x hx)).ne'

theorem log_smooth : ContDiffOn ℝ 1 P.logdet X.U := P.det_smooth.contDiffOn.log P.det_ne

omit [FiniteDimensional ℝ E] in
theorem lift_smooth {g : E → ℝ} (hg : ContDiffOn ℝ 1 g X.U) :
    ContDiffOn ℝ 1 (g ∘ X.r) X.U :=
  hg.congr fun x hx => congrArg g (X.re x hx)

def model : Model E where
  U := X.U
  T := P.T
  φ := P.φ
  M := fderiv ℝ P.T
  d := P.vol
  q := P.root ∘ X.r
  j := P.logdet ∘ X.r
  R := fun _ => 1
  m := profile
  c := P.ellipticity
  K := (X.lip (P.smooth.fderiv_right (m := 1) (by norm_num)).contDiffOn).choose
  L := (X.lip (lift_smooth P.log_smooth)).choose
  Q := (X.lip (lift_smooth P.root_smooth)).choose
  compact := X.compact
  convex := X.convex
  potential := P.potential
  gradient := P.grad
  smooth := P.smooth
  deriv := fun x _ => (P.smooth.differentiable (by norm_num) x).hasFDerivAt
  elliptic := P.lower
  cpos := P.pos
  lipM := (X.lip (P.smooth.fderiv_right (m := 1) (by norm_num)).contDiffOn).choose_spec
  cd := P.det_smooth.continuous.abs.sqrt
  det := fun _ _ => rfl
  dp := P.vol_pos
  cq := P.root_smooth.continuousOn.comp_continuous X.cr X.rm
  qp := fun x _ => sqrt_pos.mpr (div_pos (X.positive _ (X.rm x)) (P.vol_pos _ (X.rm x)))
  lipq := (X.lip (lift_smooth P.root_smooth)).choose_spec
  cj := P.log_smooth.continuousOn.comp_continuous X.cr X.rm
  logdet := fun x hx => congrArg P.logdet (X.re x hx)
  lipj := (X.lip (lift_smooth P.log_smooth)).choose_spec
  cr := continuous_const
  rn := fun _ => zero_le_one
  rp := fun _ _ => one_pos
  profile := isProfile_profile

theorem defining : P.model.Defining X.F := ⟨X.smooth,X.inside,X.zero,X.regular⟩

theorem density_eq (x : X.U) : P.model.f x = X.f x := by
  change P.vol x * (P.root (X.r x))^2 = _
  rw [X.re _ x.property,root,sq_sqrt (div_pos (X.positive _ x.property)
    (P.vol_pos _ x.property)).le,mul_div_cancel₀ _ (P.vol_pos _ x.property).ne']

theorem injective : InjOn P.T X.U := by
  intro x hx y hy h
  have he := P.model.lower _ hx _ hy
  change P.ellipticity * ‖y-x‖^2 ≤ ⟪x-y,P.T x-P.T y⟫ at he
  rw [h,sub_self,inner_zero_right] at he
  by_contra hn
  exact not_lt.mpr he (mul_pos P.pos (pow_pos (norm_sub_pos_iff.mpr (Ne.symm hn)) _))

end Gradient

variable [MeasurableSpace E] [BorelSpace E]
attribute [local instance] Measure.Subtype.measureSpace

def law := weighted volume (X.U.indicator X.f)
def prob := weighted volume (fun x : X.U => X.f x)

theorem push_val : X.prob.map Subtype.val = X.law := extend_density X.compact.measurableSet X.f

theorem prob_instance [IsProbabilityMeasure X.law] : IsProbabilityMeasure X.prob := by
  rw [← Measure.isProbabilityMeasure_map_iff (measurable_subtype_coe.aemeasurable),X.push_val]
  infer_instance

namespace Gradient
variable {X} (P : X.Gradient)

theorem measure_eq : P.model.μ = X.prob :=
  congrArg (weighted volume) (funext P.density_eq)

def first := P.model.firstCoeff X.F X.ext X.o
def second := P.model.frame.secondCoeff X.F X.ext X.o

theorem probability [IsProbabilityMeasure X.law] : IsProbabilityMeasure P.model.μ :=
  P.measure_eq.symm ▸ X.prob_instance

theorem expansion [Nontrivial E] [IsProbabilityMeasure X.law] :
    letI := P.probability
    Tendsto (fun h => (P.model.value h - h*P.first)/h^2) (𝓝[>] 0) (𝓝 P.second) := by
  have := P.probability
  exact P.defining.expansion P.model.frame X.center X.ext_smooth X.ext_cont
    (fun x => (P.density_eq x).trans (X.ext_eq x x.property).symm)

end Gradient
end Body
end NonAffineSinkhorn
