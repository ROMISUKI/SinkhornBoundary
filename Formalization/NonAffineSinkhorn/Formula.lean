module

public import Formalization.NonAffineSinkhorn.Geometric

/-! The formula as a function of the two open domains, their densities and
the differential M of the transport. All boundary derivatives are taken
from inside. The signed distance is needed only in a neighbourhood of ∂U. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Hessian
variable (U : Set E) (f : E → ℝ) (M : E → E →L[ℝ] E)

def logDet (x : E) := log (M x).det
def logVol (x : E) := (1/2:ℝ) * logDet M x
def relative (x : E) := f x * exp (-logVol M x)
def dual (x : E) (l : E →L[ℝ] ℝ) :=
  l ((M x).inverse ((InnerProductSpace.toDual ℝ E).symm l))
def cubic (x u v w : E) := ⟪w,fderiv ℝ M x u v⟫

def cubicNormSq (x : E) :=
  let e := stdOrthonormalBasis ℝ E
  let v := fun i => (M x).inverse (e i)
  ∑ i, ∑ j, ∑ k, cubic M x (e i) (e j) (e k) * cubic M x (v i) (v j) (v k)

/-- Density with respect to Euclidean volume, used only in the open set U. -/
def bulk (x : E) :=
  f x * (dual M x (fderiv ℝ (fun y => log (relative f M y)) x)/16 +
    cubicNormSq M x / 48 - dual M x (fderiv ℝ (logDet M) x)/64)

/-- An extension of the outward unit normal whose squared metric length
has zero differential at the surface. -/
def normal (x : E) :=
  let l := fderiv ℝ (depth U) x
  let v := (M x).inverse ((InnerProductSpace.toDual ℝ E).symm l)
  (-(√(depth U x ^ 2 + l v))⁻¹) • v

def mean (x : E) :=
  trOp (fderivWithin ℝ (normal U M) (closure U) x) +
    fderivWithin ℝ (logVol M) (closure U) x (normal U M x)

/-- Density with respect to the normalized Euclidean Hausdorff measure. -/
def wall (x : E) :=
  normalScale (M x) (outwardNormal U x) * √|(M x).det| *
    (-2*C₁ * fderivWithin ℝ (relative f M) (closure U) x (normal U M x) +
      (1/8-2*C₁) * mean U M x * relative f M x)

theorem relative_eq_div {x : E} (hm : PositiveMap (M x)) :
    relative f M x = f x / √(M x).det := by
  have he : exp (logVol M x) = √(M x).det := by
    rw [← exp_log (sqrt_pos.mpr hm.det_pos),log_sqrt hm.det_pos.le,logVol,logDet]
    congr 1
    ring
  rw [relative,exp_neg,he,div_eq_mul_inv]

theorem normal_at {x : E} {r : ℝ} (w : Tube 1 U r) (hx : x ∈ frontier U) :
    normal U M x = (normalScale (M x) (outwardNormal U x))⁻¹ •
      (M x).inverse (outwardNormal U x) := by
  have he : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (outwardNormal U x)) =
      outwardNormal U x := (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  simp only [normal,he,depth_zero hx,zero_pow (by norm_num : 2 ≠ 0),zero_add,map_neg,
    (w.derivative (w.near hx)).fderiv,direction_frontier hx,neg_apply,innerSL_apply_apply,
    neg_neg,neg_smul,smul_neg]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def cross := (∫ x in U, bulk f M x) + ∫ x, wall U f M x ∂surfaceMeasure U

end Hessian

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The second coefficient depends only on f, g and M on the closed supports. -/
def secondCoefficient (U V : Set E) (f g : E → ℝ) (M : E → E →L[ℝ] E) :=
  Hessian.cross U f M - euclideanTerm U f / 2 - euclideanTerm V g / 2

namespace Body.Gradient
variable {X : Body E} (P : X.Gradient) {M : E → E →L[ℝ] E} {x : E}
  (hm : EqOn (fderiv ℝ P.T) M X.U)
include hm

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem open_bulk (hx : x ∈ interior X.U) :
    X.f x * (P.dualSq x (P.logSlope (1/2) x)/16 +
      P.normCubic x / 48 - P.dualSq x (fderiv ℝ P.logdet x)/64) =
      Hessian.bulk X.f M x := by
  have he : fderiv ℝ P.T =ᶠ[𝓝 x] M :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp hx) fun _ h => hm h
  have hd : P.logdet =ᶠ[𝓝 x] Hessian.logDet M := by
    filter_upwards [he] with z hz
    rw [logdet,Hessian.logDet,hz]
  have hr : (fun y => log (X.relativeDensity (P.logVolume (1/2)) y)) =ᶠ[𝓝 x]
      fun y => log (Hessian.relative X.f M y) := by
    filter_upwards [hd] with z hz
    rw [relativeDensity,logVolume,Hessian.relative,Hessian.logVol,hz]
  rw [logSlope,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
    hd.fderiv_eq,hr.fderiv_eq]
  simp only [Hessian.bulk,Hessian.dual,dualSq,inv,normCubic,Hessian.cubicNormSq,
    cubic,Hessian.cubic,Moving.Hess,he.fderiv_eq,hm (interior_subset hx)]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem normal_near (hf : X.F =ᶠ[𝓝 x] Collar.depth (interior X.U)) :
    P.crossData.normal =ᶠ[𝓝[X.U] x] Hessian.normal (interior X.U) M := by
  filter_upwards [self_mem_nhdsWithin,hf.filter_mono nhdsWithin_le_nhds,
    (hf.fderiv (𝕜 := ℝ)).filter_mono nhdsWithin_le_nhds] with y hy h₁ h₂
  change -(P.model.speed X.F y)⁻¹ • P.normalVector y = _
  rw [P.normal_image hy,chartGradient,inv]
  change -(√(X.F y^2 + fderiv ℝ X.F y ((fderiv ℝ P.T y).inverse
    ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ X.F y)))))⁻¹ • _ = _
  rw [h₁,h₂,hm hy]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem open_wall (hx : x ∈ frontier (interior X.U))
    (hf : X.F =ᶠ[𝓝 x] Collar.depth (interior X.U)) :
    P.crossData.areaRatio (P.logVolume (1/2)) x *
      P.crossData.boundaryDensity (P.logVolume (1/2)) x =
      Hessian.wall (interior X.U) X.f M x := by
  rw [X.frontier_int] at hx
  have hn := P.normal_near hm hf
  have hv : EqOn (P.logVolume (1/2)) (Hessian.logVol M) X.U := by
    intro z hz
    rw [logVolume,logdet,Hessian.logVol,Hessian.logDet,hm hz]
  have hr : EqOn (X.relativeDensity (P.logVolume (1/2))) (Hessian.relative X.f M) X.U := by
    intro z hz
    rw [relativeDensity,Hessian.relative,hv hz]
  rw [P.cross_area_ratio hx,vol,hm hx.1,DepthData.boundaryDensity,DepthData.mean,divOn,
    hr hx.1,fderivWithin_congr' hr hx.1,fderivWithin_congr' hv hx.1,
    hn.fderivWithin_eq_of_mem hx.1,hn.self_of_nhdsWithin hx.1,
    Hessian.wall,Hessian.mean,X.closure_int]

omit [Nontrivial E] in
theorem open_cross (hf : ∀ x ∈ frontier (interior X.U), X.F =ᶠ[𝓝 x] Collar.depth (interior X.U)) :
    P.hessianTerm = Hessian.cross (interior X.U) X.f M := by
  rw [hessianTerm,hessianBulk,Hessian.cross,DepthData.surfaceTerm,
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (X.convex.addHaar_frontier volume))]
  congr 1
  · exact integral_congr_ae ((Local.interior_ae X.compact X.convex).mono fun _ hx => P.open_bulk hm hx)
  exact integral_congr_ae ((surface_ae _).mono fun _ hx => P.open_wall hm hx (hf _ hx))

omit [Nontrivial E] in
theorem open_leading :
    surfaceCoefficient (interior X.U) X.f (fderiv ℝ P.T) =
      surfaceCoefficient (interior X.U) X.f M := by
  unfold surfaceCoefficient
  congr 1
  apply integral_congr_ae
  filter_upwards [surface_ae _] with x hx
  rw [X.frontier_int] at hx
  rw [hm hx.1]

end Body.Gradient
end NonAffineSinkhorn
