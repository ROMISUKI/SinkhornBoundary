module

public import Formalization.NonAffineSinkhorn.ImageDepth

/-! Convert the normalized source depth to the target depth along each
source ray. The ratio requires just one continuous derivative. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Cone Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def ratio (x : E) := P.model.speed X.F x / P.speed x
def edgePt := edge P.model X.o
def rayPt := line P.model X.o
def rateY (u : Dir E) := rate P.model X.F X.o u * P.ratio (P.edgePt u)
def accelY (u : Dir E) :=
  accel P.model X.F X.o u * P.ratio (P.edgePt u) +
    rate P.model X.F X.o u * fderiv ℝ P.ratio (P.edgePt u) (X.o-P.edgePt u)

theorem edge_memY (u : Dir E) : P.edgePt u ∈ X.U ∧ P.edgePt u ∉ interior X.U :=
  edge_mem (s := P.model) X.center u

theorem ratio_pos {x : E} (hx : x ∈ X.U) : 0 < P.ratio x :=
  div_pos (P.defining.speed_pos hx) (P.speed_pos hx)

theorem ratio_at {x : E} (hx : x ∈ X.U) : ContDiffAt ℝ 1 P.ratio x :=
  (P.defining.speed_at hx).div (P.speed_at hx) (P.speed_pos hx).ne'

theorem ratio_smooth : ContDiffOn ℝ 1 P.ratio X.U :=
  fun _ hx => (P.ratio_at hx).contDiffWithinAt

theorem rateY_pos (u : Dir E) : 0 < P.rateY u :=
  mul_pos (P.defining.rate_pos X.center u) (P.ratio_pos (P.edge_memY u).1)

theorem rateY_cont : Continuous P.rateY :=
  (P.defining.rate_cont X.center).mul
    (P.ratio_smooth.continuousOn.comp_continuous (edge_cont (s := P.model) X.center)
      (fun u => (P.edge_memY u).1))

theorem convert_depth {x : E} (hx : x ∈ X.U) :
    P.depth x = P.defining.normalized.R x * P.ratio x := by
  rw [P.depth_eq hx,P.defining.normalized_eq _ hx,ratio]
  have ha := P.defining.speed_pos hx
  field_simp

theorem normalized_def : P.defining.normalized.Defining X.F :=
  ⟨X.smooth,X.inside,X.zero,X.regular⟩

theorem lowerY : ∃ b > 0, ∀ u : Dir E, b ≤ P.rateY u ∧
    ∀ t ∈ Icc (0:ℝ) 1, b*t ≤ P.depth (P.rayPt u t) := by
  obtain ⟨b,hb,h⟩ := P.normalized_def.depth_lower X.center P.defining.normalized_eq
  obtain ⟨d,hd,h'⟩ := positive_min X.compact P.ratio_smooth.continuousOn (fun _ => P.ratio_pos)
  refine ⟨b*d,by positivity,fun u => ⟨mul_le_mul (h u).1 (h' _ (P.edge_memY u).1)
    hd.le (P.defining.rate_pos X.center u).le,?_⟩⟩
  intro t ht
  have hx : P.rayPt u t ∈ X.U := line_mem (s := P.model) X.center u ht
  rw [P.convert_depth hx,mul_right_comm]
  exact mul_le_mul ((h u).2 t ht) (h' _ hx) hd.le (P.defining.normalized.rn _)

theorem errorY : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Dir E, ∀ t ∈ Icc (0:ℝ) 1,
    |P.depth (P.rayPt u t) - P.rateY u*t| ≤ K*t^2 := by
  obtain ⟨B,hB,h⟩ := P.normalized_def.depth_error X.center P.defining.normalized_eq
  obtain ⟨D,hD⟩ := X.compact.exists_bound_of_continuousOn P.ratio_smooth.continuousOn
  obtain ⟨L,hL⟩ := X.lip P.ratio_smooth
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (P.defining.rate_cont X.center).continuousOn
  refine ⟨B * |D| + |A| * (L:ℝ) * diam X.U,by have := diam_nonneg (s := X.U); positivity,?_⟩
  intro u t ht
  let z := P.edgePt u
  let y := P.rayPt u t
  let a := rate P.model X.F X.o u
  have hy : y ∈ X.U := line_mem (s := P.model) X.center u ht
  have hz : z ∈ X.U := (P.edge_memY u).1
  have h₁ : |P.defining.normalized.R y-a*t| ≤ B*t^2 := h u t ht
  have h₂ : |P.ratio y-P.ratio z| ≤ L*(t*diam X.U) := by
    have e := hL.dist_le_mul y hy z hz
    rw [Real.dist_eq,dist_eq_norm,show y-z = t • (X.o-z) from add_sub_cancel_left _ _,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,← dist_eq_norm] at e
    exact e.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem X.compact.isBounded (interior_subset X.center) hz) ht.1) L.coe_nonneg)
  have h₃ : |a| ≤ |A| := (hA u trivial).trans (le_abs_self _)
  have h₄ : |P.ratio y| ≤ |D| := (hD _ hy).trans (le_abs_self _)
  change |P.depth y-a*P.ratio z*t| ≤ _
  rw [P.convert_depth hy,show P.defining.normalized.R y * P.ratio y - a*P.ratio z*t =
    (P.defining.normalized.R y-a*t)*P.ratio y + a*t*(P.ratio y-P.ratio z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_right h₃ ht.1) h₂ (abs_nonneg _)
      (by have := ht.1; positivity))).trans_eq (by ring)

theorem ray_tendsto (u : Dir E) (t : ℝ) :
    Tendsto (fun h => P.rayPt u (h*t)) (𝓝[>] 0) (𝓝 (P.edgePt u)) := by
  have h := (small.mul_const t).smul (tendsto_const_nhds (x := X.o-P.edgePt u))
  rw [zero_mul,zero_smul] at h
  simpa only [add_zero,rayPt,line,edgePt] using h.const_add (P.edgePt u)

theorem scaleY (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => P.depth (P.rayPt u (h*t))/h) (𝓝[>] 0) (𝓝 (P.rateY u*t)) := by
  have hd := P.normalized_def.depth_scale X.center P.defining.normalized_eq u ht
  have he := (P.ratio_at (P.edge_memY u).1).continuousAt.tendsto.comp (P.ray_tendsto u t)
  rw [rateY,mul_right_comm]
  apply (hd.mul he).congr'
  filter_upwards [(small_mul ht) (Ioc_mem_nhdsGT zero_lt_one)] with h hh
  have hx : P.rayPt u (h*t) ∈ X.U := line_mem (s := P.model) X.center u ⟨hh.1.le,hh.2⟩
  rw [P.convert_depth hx,div_mul_eq_mul_div]
  rfl

theorem slopeY (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => (P.depth (P.rayPt u (h*t))/h-P.rateY u*t)/h) (𝓝[>] 0)
      (𝓝 (P.accelY u*t^2)) := by
  let z := P.edgePt u
  let a := rate P.model X.F X.o u
  have hy := P.ray_tendsto u t
  have hv : Tendsto (fun h : ℝ => h⁻¹ • (P.rayPt u (h*t)-z)) (𝓝[>] 0) (𝓝 (t • (X.o-z))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change _ = h⁻¹ • (z+(h*t) • (X.o-z)-z)
    rw [add_sub_cancel_left,← smul_smul,inv_smul_smul₀ (show 0 < h from hh).ne']
  have hd := P.ratio_at (P.edge_memY u).1
  have he := Moving.first (x := fun _ => z) (h := id)
    (hd.hasStrictFDerivAt_fderiv one_ne_zero) tendsto_const_nhds hy
    (Eventually.mono self_mem_nhdsWithin fun i hi => (show 0 < i from hi).ne') hv
  have hk := P.normalized_def.depth_slope X.center P.defining.normalized_eq u ht
  have hl := (hk.mul (hd.continuousAt.tendsto.comp hy)).add (he.const_mul (a*t))
  rw [map_smul,smul_eq_mul] at hl
  have hq : P.accelY u*t^2 = accel P.defining.normalized X.F X.o u * t^2 * P.ratio z +
      a*t*(t*fderiv ℝ P.ratio z (X.o-z)) := by
    change (accel P.defining.normalized X.F X.o u*P.ratio z+
      a*fderiv ℝ P.ratio z (X.o-z))*t^2 = _
    ring
  rw [hq]
  apply hl.congr'
  filter_upwards [(small_mul ht) (Ioc_mem_nhdsGT zero_lt_one)] with h hh
  have hx : P.rayPt u (h*t) ∈ X.U := line_mem (s := P.model) X.center u ⟨hh.1.le,hh.2⟩
  rw [P.convert_depth hx]
  change (P.defining.normalized.R (P.rayPt u (h*t))/h-a*t)/h * P.ratio (P.rayPt u (h*t)) +
    a*t*(h⁻¹*(P.ratio (P.rayPt u (h*t))-P.ratio z)) = (_-a*P.ratio z*t)/h
  ring

end NonAffineSinkhorn.Body.Gradient
