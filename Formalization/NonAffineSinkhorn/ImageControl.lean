module

public import Formalization.NonAffineSinkhorn.ImageDepth

/-! The target Gaussian is Euclidean in the translated image `chart x`.
Every segment used for Taylor estimates lies in the convex source. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def chart (x : X.U) (y : E) := P.T y - P.T x
def region (x : X.U) (h : ℝ) := (fun r => h • r) ⁻¹' (P.chart x '' X.U)
def height (x : X.U) (h : ℝ) :=
  (P.region x h).indicator (fun r => P.depth (invFunOn (P.chart x) X.U (h • r)) / h)
def remT (x y : E) := P.T y-P.T x-fderiv ℝ P.T x (y-x)

theorem remT_bound {x y : E} (hx : x ∈ X.U) (hy : y ∈ X.U) :
    ‖P.remT x y‖ ≤ P.model.K * ‖y-x‖^2 :=
  Chart.second_bound X.convex P.model.deriv P.model.lipM hx hy

theorem chart_inj (x : X.U) : InjOn (P.chart x) X.U :=
  fun _ hy _ hz he => P.injective hy hz (sub_left_inj.mp he)

theorem chart_cont (x : X.U) : Continuous (P.chart x) := P.smooth.continuous.sub continuous_const

theorem chart_deriv (x : X.U) (y : E) : HasFDerivAt (P.chart x) (fderiv ℝ P.T y) y :=
  (P.smooth.differentiable (by norm_num) y).hasFDerivAt.sub_const _

theorem chart_interior (x : X.U) {y : E} (hy : y ∈ interior X.U) :
    P.chart x y ∈ interior (P.chart x '' X.U) := by
  let D := fderiv ℝ P.T y
  have hn := P.det_ne y (interior_subset hy)
  let A := D.toContinuousLinearEquivOfDetNeZero hn
  have hf : HasFDerivAt (P.chart x) A.toContinuousLinearMap y := by
    rw [show A.toContinuousLinearMap = D from D.coe_toContinuousLinearEquivOfDetNeZero hn]
    exact P.chart_deriv x y
  have hc : ContDiff ℝ 2 (P.chart x) := P.smooth.sub contDiff_const
  have ht := (hc.contDiffAt.hasStrictFDerivAt hf (by norm_num)).map_nhds_eq_of_equiv
  rw [mem_interior_iff_mem_nhds,← ht]
  exact image_mem_map (mem_interior_iff_mem_nhds.mp hy)

theorem hi_eq (x : X.U) {h : ℝ} {y r : E} (hy : y ∈ X.U) (he : P.chart x y = h • r) :
    P.height x h r = P.depth y/h := by
  rw [height,indicator_of_mem (show r ∈ P.region x h from ⟨y,hy,he⟩),← he,
    (P.chart_inj x).leftInvOn_invFunOn hy]

theorem exits (x : X.U) (hx : x.val ∈ interior X.U) (h : ℝ) (r : E)
    (hr : r ∉ P.region x h) :
    ∃ a ∈ Ioc (0:ℝ) 1, a • r ∈ P.region x h ∧ P.height x h (a • r) = 0 := by
  have hi := P.chart_interior x hx
  rw [show P.chart x x = 0 by simp [chart]] at hi
  obtain ⟨a,ha,⟨y,hy,he⟩,hn⟩ := exit_segment (X.compact.image (P.chart_cont x)).isClosed hi
    (show h • r ∉ P.chart x '' X.U from hr)
  have hb : y ∉ interior X.U := fun h => hn (he ▸ P.chart_interior x h)
  rw [smul_comm a h] at he
  refine ⟨a,ha,⟨y,hy,he⟩,?_⟩
  rw [P.hi_eq x hy he,P.depth_zero hy hb,zero_div]

theorem inv_chart_cont (x : X.U) :
    ContinuousOn (invFunOn (P.chart x) X.U) (P.chart x '' X.U) := by
  have := P.pos
  apply LipschitzOnWith.continuousOn (K := ⟨P.ellipticity⁻¹,by positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [(P.chart_inj x).leftInvOn_invFunOn hy,(P.chart_inj x).leftInvOn_invFunOn hz,
    dist_eq_norm,dist_eq_norm,chart,chart,sub_sub_sub_cancel_right]
  exact P.lower_dist hz hy

theorem region_meas [MeasurableSpace E] [BorelSpace E] (x : X.U) (h : ℝ) :
    MeasurableSet (P.region x h) :=
  (X.compact.image (P.chart_cont x)).measurableSet.preimage (by fun_prop)

theorem height_meas [MeasurableSpace E] [BorelSpace E] (x : X.U) (h : ℝ) :
    Measurable (P.height x h) := by
  classical
  have hs : ContinuousOn (fun r : E => h • r) (P.region x h) := by fun_prop
  have hc : ContinuousOn (fun r => P.depth (invFunOn (P.chart x) X.U (h • r))/h)
      (P.region x h) :=
    (P.depth_cont.comp_continuousOn ((P.inv_chart_cont x).comp hs (fun _ h => h))).div_const _
  exact hc.measurable_piecewise continuousOn_const (P.region_meas x h)

theorem speed_sq (x : E) : P.speed x ^ 2 = X.F x ^ 2 + ‖P.normalVector x‖^2 :=
  sq_sqrt (by positivity)

theorem speed_depth {x : E} (hx : x ∈ X.U) : P.speed x * P.depth x = X.F x := by
  rw [P.depth_eq hx,mul_div_cancel₀ _ (P.speed_pos hx).ne']

variable [Nontrivial E]

theorem plane :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ interior X.U, ∀ y ∈ X.U,
      |P.depth x - ⟪P.direction x,fderiv ℝ P.T x (y-x)⟫ - P.depth y| ≤
        D*‖y-x‖*(P.depth x+‖y-x‖) := by
  obtain ⟨z,hz⟩ := X.lip P.depth_smooth
  obtain ⟨a,ha,ha'⟩ := positive_min X.compact P.speed_smooth.continuousOn (fun _ => P.speed_pos)
  obtain ⟨K,hK,ht⟩ := P.defining.taylor
  obtain ⟨L,hL⟩ := X.lip P.speed_smooth
  obtain ⟨C,hC⟩ := X.compact.exists_bound_of_continuousOn
    (P.smooth.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|C|+(K+L+L*z)/a,by positivity,?_⟩
  intro x hx y hy
  have hx' := interior_subset hx
  have h := hL.dist_le_mul y hy x hx'
  rw [Real.dist_eq,dist_eq_norm] at h
  apply quotient_remainder (a := P.speed x) (b := P.speed y) (u := fderiv ℝ X.F x (y-x))
    (norm_nonneg _) (P.depth_nonneg _) (P.depth_nonneg _) ha (ha' _ hx') hK L.coe_nonneg
    (abs_nonneg _) _ _ h _ z.coe_nonneg
  · rw [P.speed_depth hx',P.speed_depth hy]
    exact ht _ hx' _ hy
  · have hs : |P.speed x-‖P.normalVector x‖| ≤ X.F x := by
      have := X.inside x hx
      have hp := P.speed_pos hx'
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg (P.normalVector x),P.speed_sq x]
    rw [P.speed_depth hx',P.direction_pair hx',← add_mul,neg_add_eq_sub,abs_mul]
    apply mul_le_mul hs _ (abs_nonneg _) (X.inside x hx).le
    apply (abs_real_inner_le_norm _ _).trans
    rw [P.direction_unit,one_mul]
    exact ((fderiv ℝ P.T x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC _ hx').trans (le_abs_self _)) (norm_nonneg _))
  · have e := hz.dist_le_mul y hy x hx'
    rw [Real.dist_eq,dist_eq_norm] at e
    linarith only [(le_abs_self _).trans e]

theorem chart_plane : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X.U, x.val ∈ interior X.U →
    ∀ y ∈ X.U, |P.depth x - ⟪P.direction x,P.chart x y⟫ - P.depth y| ≤
      K*‖P.chart x y‖*(P.depth x+‖P.chart x y‖) := by
  obtain ⟨D,hD,hd⟩ := P.plane
  let b := P.ellipticity⁻¹
  let B : ℝ := P.model.K
  have hB : 0 ≤ B := P.model.K.coe_nonneg
  have hp : 0 < b := inv_pos.mpr P.pos
  refine ⟨D*b+(D+B)*b^2,by positivity,?_⟩
  intro x hx y hy
  have he : P.chart x y = fderiv ℝ P.T x (y-x.val)+P.remT x y := by
    unfold chart remT
    abel
  have hk := abs_real_inner_le_norm (P.direction x) (P.remT x y)
  rw [P.direction_unit,one_mul] at hk
  have h₁ : ‖y-x.val‖ ≤ b*‖P.chart x y‖ := P.lower_dist x.property hy
  have hr := P.depth_nonneg x
  rw [show P.depth x - ⟪P.direction x,P.chart x y⟫ - P.depth y =
    (P.depth x - ⟪P.direction x,fderiv ℝ P.T x (y-x.val)⟫ - P.depth y) -
      ⟪P.direction x,P.remT x y⟫ by rw [he,inner_add_right]; ring]
  apply ((abs_sub _ _).trans (add_le_add (hd _ hx _ hy)
    (hk.trans (P.remT_bound x.property hy)))).trans
  calc
    _ ≤ D*(b*‖P.chart x y‖)*(P.depth x+b*‖P.chart x y‖) + B*(b*‖P.chart x y‖)^2 := by
      unfold B
      gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ D*b*‖P.chart x y‖^2 by positivity,
        show 0 ≤ (D+B)*b^2*‖P.chart x y‖*P.depth x by positivity]

theorem controlled : ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ x : X.U,
    x.val ∈ interior X.U → ∀ h : ℝ, 0 < h →
      Control (P.direction x) (P.region x h) (P.height x h) (P.depth x/h) h K L := by
  obtain ⟨K,hK,hk⟩ := P.chart_plane
  obtain ⟨M,hM⟩ := X.lip P.depth_smooth
  have := P.pos
  have hL : 1 ≤ 1+(M:ℝ)*P.ellipticity⁻¹ := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,_,hL,?_⟩
  intro x hx h hh
  apply control_of_exit (P.direction_unit _) (div_nonneg (P.depth_nonneg _) hh.le) hh hK hL
    _ _ _ _ (P.exits x hx h)
  · exact fun _ => indicator_nonneg (fun _ _ => div_nonneg (P.depth_nonneg _) hh.le) _
  · exact fun _ hr => indicator_of_notMem hr _
  · rintro r ⟨y,hy,eq⟩
    have hm := P.lower_dist x.property hy
    change _ ≤ P.ellipticity⁻¹ * ‖P.chart x y‖ at hm
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hm
    have hu := hM.dist_le_mul _ x.property _ hy
    rw [Real.dist_eq,dist_comm,dist_eq_norm] at hu
    have hl := ((le_abs_self _).trans hu).trans (mul_le_mul_of_nonneg_left hm M.coe_nonneg)
    rw [P.hi_eq x hy eq,sub_le_comm,← sub_div,div_le_iff₀ hh]
    linarith only [hl,mul_nonneg hh.le (norm_nonneg r)]
  · rintro r ⟨y,hy,eq⟩
    have hm := hk _ hx _ hy
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hh,real_inner_smul_right] at hm
    rw [P.hi_eq x hy eq,show P.depth x/h-⟪P.direction x,r⟫-P.depth y/h =
      (P.depth x-h*⟪P.direction x,r⟫-P.depth y)/h by field_simp,abs_div,abs_of_pos hh,
      div_le_iff₀ hh]
    exact hm.trans_eq (by field_simp)

end NonAffineSinkhorn.Body.Gradient
