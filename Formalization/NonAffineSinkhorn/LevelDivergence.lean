module

public import Formalization.NonAffineSinkhorn.Concentration
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! An integration by parts on a regular level. Extend the field tangent
to the nearby levels and localize with a one-dimensional bump. The
derivative of the bump disappears before passing to the limit. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def trOp : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
  (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)

theorem tr_smul (l : E →L[ℝ] ℝ) (v : E) : trOp (l.smulRight v) = l v :=
  LinearMap.trace_smulRight l.toLinearMap v

theorem tr_identity : trOp (ContinuousLinearMap.id ℝ E) = (finrank ℝ E : ℝ) :=
  LinearMap.trace_id ℝ E

namespace Body
variable (X : Body E) {V : E → E} {x : E}

omit [FiniteDimensional ℝ E] in
theorem unique_on : UniqueDiffOn ℝ X.U := uniqueDiffOn_convex X.convex ⟨_,X.center⟩

def divOn (V : E → E) (x : E) := trOp (fderivWithin ℝ V X.U x)

theorem div_cont (hv : ContDiffOn ℝ 1 V X.U) : ContinuousOn (X.divOn V) X.U :=
  (trOp (E := E)).continuous_of_finiteDimensional.comp_continuousOn
    (hv.continuousOn_fderivWithin X.unique_on le_rfl)

theorem div_smul {a : E → ℝ} (hx : x ∈ X.U) (ha : DifferentiableWithinAt ℝ a X.U x)
    (hv : DifferentiableWithinAt ℝ V X.U x) :
    X.divOn (a • V) x = a x * X.divOn V x + fderivWithin ℝ a X.U x (V x) := by
  unfold divOn
  rw [(ha.hasFDerivWithinAt.smul hv.hasFDerivWithinAt).fderivWithin (X.unique_on _ hx),
    map_add,map_smul,smul_eq_mul,tr_smul]

omit [FiniteDimensional ℝ E] in
theorem div_sub {W : E → E} (hx : x ∈ X.U) (hv : DifferentiableWithinAt ℝ V X.U x)
    (hw : DifferentiableWithinAt ℝ W X.U x) :
    X.divOn (V-W) x = X.divOn V x - X.divOn W x := by
  unfold divOn
  rw [(hv.hasFDerivWithinAt.sub hw.hasFDerivWithinAt).fderivWithin (X.unique_on _ hx),map_sub]

variable [MeasurableSpace E] [BorelSpace E]

theorem compact_div {W : E → E} (hw : ContDiff ℝ 1 W) (hk : HasCompactSupport W) :
    (∫ x, trOp (fderiv ℝ W x)) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let G (v : E) := fun x => ⟪v,fderiv ℝ W x v⟫
  have hi (v : E) : Integrable (G v) := by
    have hc : Continuous (fun x => fderiv ℝ W x v) :=
      (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((innerSL ℝ v).continuous.comp hc).integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ v).comp_left (g := innerSL ℝ v) (map_zero _))
  have he (v : E) : (∫ x, G v x) = 0 := by
    have hj : Integrable ((innerSL ℝ v) ∘ W) :=
      ((innerSL ℝ v).continuous.comp hw.continuous).integrable_of_hasCompactSupport
      (hk.comp_left (g := innerSL ℝ v) (map_zero _))
    apply Stream.integral_directional_zero (u := v) hj (hi v)
    intro y
    exact ((innerSL ℝ v).hasFDerivAt.comp y
      (hw.differentiable one_ne_zero y).hasFDerivAt).hasLineDerivAt v
  have ht (x : E) : trOp (fderiv ℝ W x) = ∑ i, G (b i) x :=
    LinearMap.trace_eq_sum_inner _ b
  simp_rw [ht]
  rw [integral_finsetSum _ (fun i _ => hi (b i))]
  simp [he]

theorem sliced_div (hv : ContDiffOn ℝ 1 V X.U)
    (ht : ∀ x ∈ X.U, fderiv ℝ X.F x (V x) = 0) {ψ : ℝ → ℝ}
    (hc : ContDiff ℝ 1 ψ) (hz : ∀ᶠ s in 𝓝 (0:ℝ), ψ s = 0) :
    (∫ x in X.U, X.divOn V x * ψ (X.F x)) = 0 := by
  let a := ψ ∘ X.F
  let W := X.U.indicator (a • V)
  have ha : ContDiff ℝ 1 a := hc.comp (X.smooth.of_le (by norm_num))
  have ho {x : E} (hx : x ∉ interior X.U) : W =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases h : x ∈ X.U
    · have he : Tendsto X.F (𝓝 x) (𝓝 0) := X.zero _ h hx ▸ X.smooth.continuous.tendsto x
      filter_upwards [he.eventually hz] with y hy
      by_cases hy' : y ∈ X.U <;> simp [W,a,hy',hy]
    filter_upwards [X.compact.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact indicator_of_notMem hy _
  have hin {x : E} (hx : x ∈ interior X.U) : W =ᶠ[𝓝 x] a • V :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp hx) fun _ hy => indicator_of_mem hy _
  have hw : ContDiff ℝ 1 W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ interior X.U
    · exact (ha.contDiffAt.smul (hv.contDiffAt (mem_interior_iff_mem_nhds.mp hx))).congr_of_eventuallyEq
        (hin hx)
    exact contDiffAt_const.congr_of_eventuallyEq (ho hx)
  have hk : HasCompactSupport W :=
    X.compact.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun _ h => by_contra fun hy => h (indicator_of_notMem hy _)) X.compact.isClosed)
  rw [← compact_div hw hk,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := X.U) (f := fun x => trOp (fderiv ℝ W x)) (by
      intro x hx
      rw [(ho (x := x) fun hi => hx (interior_subset hi)).fderiv_eq,fderiv_const_apply,map_zero])]
  apply integral_congr_ae
  filter_upwards [Local.interior_ae X.compact X.convex] with x hx
  have h := mem_interior_iff_mem_nhds.mp hx
  have he := (hc.differentiable one_ne_zero (X.F x)).hasFDerivAt.comp x
    (X.smooth.differentiable (by norm_num) x).hasFDerivAt
  have hV := (hv.differentiableOn one_ne_zero x (interior_subset hx)).differentiableAt h
  rw [(hin hx).fderiv_eq,(he.smul hV.hasFDerivAt).fderiv,map_add,map_smul,smul_eq_mul,
    tr_smul,ContinuousLinearMap.comp_apply,ht _ (interior_subset hx),map_zero,add_zero,
    divOn,fderivWithin_of_mem_nhds h,comp_apply,mul_comm]

variable [Nontrivial E]

theorem level_divergence (hv : ContDiffOn ℝ 1 V X.U)
    (ht : ∀ x ∈ X.U, fderiv ℝ X.F x (V x) = 0) :
    surface X.identity.model X.o (fun u => X.divOn V (X.tip u)/X.levelRate (X.tip u)) = 0 := by
  let φ : ContDiffBump (1/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  have hz (s : ℝ) (hs : 1 ≤ s) : φ s = 0 := by
    apply φ.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/4 ≤ _
    linarith [le_abs_self (s-1/2)]
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), φ s = 0 := by
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with s hs
    apply φ.zero_of_le_dist
    rw [Real.dist_eq]
    change 1/4 ≤ _
    linarith [neg_le_abs (s-1/2)]
  have hp : 0 < ∫ t, φ t ∂ν := by
    rw [ν,ray,setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro s hs
      apply φ.zero_of_le_dist
      rw [Real.dist_eq]
      change 1/4 ≤ _
      linarith [neg_le_abs (s-1/2),lt_of_not_ge (show ¬0 ≤ s from hs)])]
    exact φ.integral_pos
  have h := X.thin_limit X.smooth.continuous (X.div_cont hv) φ.continuous
    (fun s _ => by rw [Real.norm_eq_abs,abs_of_nonneg φ.nonneg]; exact φ.le_one) hz
    X.level_lower (fun u => X.level_pos (X.tip_mem u)) X.level_slope
  have he (h : ℝ) : (∫ x in X.U, X.divOn V x * φ (X.F x/h)) = 0 := by
    apply X.sliced_div (ψ := fun s => φ (s/h)) hv ht
    · exact φ.contDiff.comp (contDiff_id.div_const _)
    have hl : Tendsto (fun s : ℝ => s/h) (𝓝 0) (𝓝 0) := by
      simpa only [zero_div] using (show Continuous (fun s : ℝ => s/h) by fun_prop).tendsto 0
    exact hl.eventually hw
  simp_rw [he,zero_div] at h
  exact (mul_eq_zero.mp (tendsto_nhds_unique h tendsto_const_nhds)).resolve_left hp.ne'

end Body
end NonAffineSinkhorn
