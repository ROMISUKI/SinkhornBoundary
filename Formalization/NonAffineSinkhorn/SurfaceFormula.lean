module

public import Formalization.NonAffineSinkhorn.InvariantWall
public import Formalization.SinkhornBoundary.Supplement.AreaIdentity

/-! The three wall integrals in Euclidean surface measure on the source.
The two nontrivial metrics are DT and the pullback of the target metric. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body
open Cone Moving
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} {x : E}

namespace Gradient
variable (P : X.Gradient)

theorem ray_density (u : Dir E) :
    jacSlope P.model X.ext X.o u = DepthData.jacAt X (X.tip u) := by
  have he : EqOn X.ext X.f X.U := fun x => X.ext_eq x
  change fderivWithin ℝ X.ext X.U (X.tip u) _ - _ * X.ext (X.tip u) = _
  rw [fderivWithin_congr' he (X.tip_mem u).1,he (X.tip_mem u).1]
  rfl

theorem rate_image (u : Dir E) : P.rateY u = P.imageData.rateAt (X.tip u) := by
  let z := X.tip u
  have ha := P.defining.speed_pos (X.tip_mem u).1
  change X.levelRate z / P.model.speed X.F z * (P.model.speed X.F z / P.speed z) =
    X.levelRate z / P.speed z
  rw [← mul_div_assoc,div_mul_cancel₀ _ ha.ne']

theorem ratio_deriv (hx : x ∈ X.U) (v : E) :
    fderiv ℝ P.ratio x v =
      (fderiv ℝ (P.model.speed X.F) x v * P.speed x -
        P.model.speed X.F x * fderiv ℝ P.speed x v) / P.speed x ^ 2 := by
  have h₁ := ((P.defining.speed_at hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have h₂ := ((P.speed_at hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  have h₃ := ((P.ratio_at hx).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt v
  unfold HasLineDerivAt at h₁ h₂ h₃
  have h := h₃.unique (h₁.div h₂
    (by simpa using (P.speed_pos hx).ne'))
  simpa using h

theorem accel_image (u : Dir E) : P.accelY u = P.imageData.accelAt (X.tip u) := by
  let z := X.tip u
  let v := X.inward z
  have ha : 0 < P.model.speed X.F z := P.defining.speed_pos (X.tip_mem u).1
  have hb : 0 < P.speed z := P.speed_pos (X.tip_mem u).1
  change P.crossData.accelAt z * (P.model.speed X.F z / P.speed z) +
    P.crossData.rateAt z * fderiv ℝ P.ratio z v = _
  rw [P.ratio_deriv (X.tip_mem u).1]
  change (1/2*Hess X.F z v v - X.levelRate z/P.model.speed X.F z *
      fderiv ℝ (P.model.speed X.F) z v)/P.model.speed X.F z *
      (P.model.speed X.F z/P.speed z) + X.levelRate z/P.model.speed X.F z *
      ((fderiv ℝ (P.model.speed X.F) z v * P.speed z - P.model.speed X.F z *
        fderiv ℝ P.speed z v)/P.speed z^2) =
    (1/2*Hess X.F z v v - X.levelRate z/P.speed z * fderiv ℝ P.speed z v)/P.speed z
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem cross_surface (p : Frame P.model) :
    surface P.model X.o (P.crossWall p) = P.crossData.boundary (P.logVolume (1/2)) := by
  apply P.crossData.boundary_integral (P.logVolume_smooth _)
  intro u
  have h := P.cross_trace p (X.tip_mem u)
  unfold crossWall
  rw [P.ray_density]
  exact P.crossData.wall_point (P.logVolume_smooth _) (X.tip_mem u) h.1 h.2

theorem image_surface :
    surface P.model X.o P.targetWall = P.imageData.boundary (P.logVolume 1) := by
  apply P.imageData.boundary_integral (P.logVolume_smooth _)
  intro u
  have h := P.image_trace (X.tip_mem u)
  unfold targetWall
  rw [P.ray_density,P.rate_image,P.accel_image]
  exact P.imageData.wall_point (P.logVolume_smooth _) (X.tip_mem u) h.1 h.2

theorem leading_surface :
    P.leadingBias = surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T) := by
  obtain ⟨_,H⟩ := X.tube
  exact P.leading_area.trans (H.coefficient_eq _ _)

end Gradient

namespace DepthData
variable (Z : X.DepthData) [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def surfaceTerm (ω : E → ℝ) :=
  ∫ x, Z.areaRatio ω x * Z.boundaryDensity ω x ∂surfaceMeasure (interior X.U)

theorem boundary_eq (ω : E → ℝ) : Z.boundary ω = Z.surfaceTerm ω := by
  obtain ⟨_,H⟩ := X.tube
  rw [boundary,H.area_eq,surfaceTerm]

end DepthData
end NonAffineSinkhorn.Body
