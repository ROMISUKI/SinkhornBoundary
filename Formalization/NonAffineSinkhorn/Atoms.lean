module

public import Formalization.NonAffineSinkhorn.Stream
public import Formalization.NonAffineSinkhorn.Repair
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Compact cutoffs, the small-scale limit of each atom, and the actual
change of reference to a probability product on a compact support. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology
namespace NonAffineSinkhorn.Stream

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {η η' : E → ℝ} {u : E}

theorem rescaled_limit (a : Cutoff U u η η') (M : Form E) (x r : E) :
    Tendsto (fun h : ℝ => flux M u η η' h x (x + h • r)) (𝓝[>] 0)
      (𝓝 (η x ^ 2 * ψ₂ M u r)) := by
  have hc : Continuous (fun h : ℝ =>
      η x * η (x+h • r) * ψ₂ M u r +
      h * (η x * η' (x+h • r) - η' x * η (x+h • r)) * ψ₁ M u r -
      h^2 * η' x * η' (x+h • r) * ψ M u r) := by
    have he := a.continuous
    have he' := a.continuous'
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_smul, add_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    sub_zero, ← sq] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hd : disp h x (x+h • r) = r := by
    rw [disp, add_sub_cancel_left, inv_smul_smul₀ (show 0 < h from hh).ne']
  rw [flux, hd]

theorem cutoff_of_smooth (u : E) (hη : ContDiff ℝ 1 η) (hk : HasCompactSupport η)
    (hs : tsupport η ⊆ U) :
    Cutoff U u η (fun x => fderiv ℝ η x u) := by
  refine ⟨hη.continuous, (hη.continuous_fderiv_apply one_ne_zero).comp
    (continuous_id.prodMk continuous_const), hk, hk.fderiv_apply ℝ u,
    fun y => ((hη.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt u), ?_⟩
  intro y hy
  have h : y ∉ tsupport η := fun h => hy (hs h)
  exact ⟨image_eq_zero_of_notMem_tsupport h, by rw [fderiv_of_notMem_tsupport ℝ h]; rfl⟩

theorem ball_cutoff [FiniteDimensional ℝ E] (u x : E) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : closedBall x R ⊆ U) :
    ∃ η η', Cutoff U u η η' ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ y ∈ ball x r, η y = 1 ∧ η' y = 0) ∧
      ∀ y ∉ closedBall x R, η y = 0 ∧ η' y = 0 := by
  let f : ContDiffBump x := ⟨r,R,hr,hR⟩
  have ht : tsupport f = closedBall x R := f.tsupport_eq
  have a := cutoff_of_smooth u f.contDiff f.hasCompactSupport ht.subset
  refine ⟨f, _, cutoff_of_smooth u f.contDiff f.hasCompactSupport (ht.subset.trans hs),
    fun _ => ⟨f.nonneg, f.le_one⟩, ?_, a.outside⟩
  intro y hy
  have e := f.eventuallyEq_one_of_mem_ball hy
  refine ⟨e.eq_of_nhds, ?_⟩
  simp [e.fderiv_eq]

variable {f : U → ℝ} {M : Form E} {h : ℝ}

def atom (M : Form E) (u : E) (η η' : E → ℝ) (h c : ℝ) (f : U → ℝ)
    (z : U × U) : ℝ :=
  c * flux M u η η' h z.1 z.2 / (f z.1 * f z.2)

theorem atom_cont (a : Cutoff U u η η') (M : Form E) (h c : ℝ)
    (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    Continuous (atom M u η η' h c f) := by
  have he := a.continuous
  have he' := a.continuous'
  unfold atom
  apply Continuous.div _ (by fun_prop) (fun z => (mul_pos (hp _) (hp _)).ne')
  unfold flux disp ψ ψ₁ ψ₂ wick
  fun_prop

attribute [local instance] Measure.Subtype.measureSpace
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem atom_margins (a : Cutoff U u η η') (hU : MeasurableSet U)
    (hs : ∀ x y, M x y = M y x) (hh : h ≠ 0) (c : ℝ)
    (hf : Measurable f) (hp : ∀ x, 0 < f x) (x : U) :
    let J := atom M u η η' h c f
    (∫ y, J (x,y) ∂weighted volume f) = 0 ∧ (∫ y, J (y,x) ∂weighted volume f) = 0 := by
  obtain ⟨h₁,h₂⟩ := zero_margins (μ := volume) a hs hh x
  let J := atom M u η η' h c f
  have e (y : U) : f y * J (x,y) = c/f x * flux M u η η' h x y := by
    unfold J atom
    have := hp x
    have := hp y
    field_simp
  have e' (y : U) : f y * J (y,x) = c/f x * flux M u η η' h y x := by
    unfold J atom
    have := hp x
    have := hp y
    field_simp
  change (∫ y, J (x,y) ∂weighted volume f) = 0 ∧ (∫ y, J (y,x) ∂weighted volume f) = 0
  simp_rw [weighted_integral hf (fun y => (hp y).le), e, e', integral_const_mul,
    integral_subtype hU (flux M u η η' h x), integral_subtype hU (fun y => flux M u η η' h y x),
    h₁, h₂, mul_zero, and_self]

end NonAffineSinkhorn.Stream
