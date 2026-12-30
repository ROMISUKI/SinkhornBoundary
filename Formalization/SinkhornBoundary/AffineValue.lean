module

public import Formalization.SinkhornBoundary.HighValue
public import Formalization.SinkhornBoundary.MetricTensor

/-! ## Exact affine subtraction on arbitrary bounded open domains

The density, entropy and cost are transported separately. The affine
identity uses a diagonal competitor on the original domain; it does not
use a convexity assumption on that domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {f : E → ℝ} {A R : E →L[ℝ] E}

def affineImage (A : E →L[ℝ] E) (b : E) (U : Set E) := (fun x => A x+b) '' U

def affineDensity (A : E →L[ℝ] E) (b : E) (f : E → ℝ) (y : E) := f (A.inverse (y-b)) / A.det

namespace PositiveMap

variable (p : PositiveMap A)
include p

theorem square_pos : PositiveMap (A.comp A) := by
  constructor
  · intro v w
    change ⟪A (A v),w⟫ = ⟪v,A (A w)⟫
    rw [p.inner,p.inner v]
  · intro v hv
    rw [p.square_form]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hv (p.injective (h.trans (map_zero A).symm))))

variable [FiniteDimensional ℝ E]

theorem affine_homeo (b : E) : IsHomeomorph (fun x => A x+b) :=
  (Homeomorph.addRight b).isHomeomorph.comp p.invertible.isHomeomorph

theorem affine_regular (hd : RegularBoundary U) (b : E) : RegularBoundary (affineImage A b U) := by
  intro y hy
  rw [affineImage,← (p.affine_homeo b).image_frontier] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨F,hc,hn,he⟩ := hd x hx
  let W := fun z => A.inverse (z-b)
  have hi : W (A x+b) = x := by simp [W,p.invertible.inverse_apply_self]
  have hw : HasFDerivAt W A.inverse (A x+b) :=
    by simpa [W,Function.comp_def] using
      A.inverse.hasFDerivAt.comp (A x+b) ((hasFDerivAt_id (𝕜 := ℝ) _).sub_const b)
  have hc' : ContDiffAt ℝ 2 F (W (A x+b)) := hi.symm ▸ hc
  refine ⟨F ∘ W,hc'.comp _ (by unfold W; fun_prop),?_,?_⟩
  · rw [(((hc'.differentiableAt (by norm_num)).hasFDerivAt).comp _ hw).fderiv,hi]
    intro hz
    apply hn
    ext v
    have hv := congrArg (fun D : E →L[ℝ] ℝ => D (A v)) hz
    simpa only [ContinuousLinearMap.comp_apply,p.invertible.inverse_apply_self,
      zero_apply] using hv
  · have ht : Tendsto W (𝓝 (A x+b)) (𝓝 x) := by
      have ht' := hw.continuousAt.tendsto
      rw [hi] at ht'
      exact ht'
    filter_upwards [ht.eventually he] with z hz
    rw [Function.comp_apply,← hz]
    refine ⟨?_,fun h => ⟨W z,h,by simp [W,p.invertible.self_apply_inverse]⟩⟩
    rintro ⟨w,hm,rfl⟩
    simpa [W,p.invertible.inverse_apply_self] using hm

theorem density_apply (b : E) (f : E → ℝ) (x : E) :
    affineDensity A b f (A x+b) = f x/A.det := by
  rw [affineDensity,add_sub_cancel_right,p.invertible.inverse_apply_self]

variable [MeasurableSpace E] [BorelSpace E] (hf : DomainDensity U f)
include hf

theorem affine_density (b : E) : DomainDensity (affineImage A b U) (affineDensity A b f) := by
  have ha := p.affine_homeo b
  have hi : MapsTo (fun y => A.inverse (y-b)) (closure (affineImage A b U)) (closure U) := by
    rw [affineImage,← ha.image_closure]
    rintro _ ⟨x,hx,rfl⟩
    simpa [p.invertible.inverse_apply_self] using hx
  refine ⟨ha.isOpenMap U hf.opened,?_,(hf.cont.comp (by fun_prop) hi).div_const _,
    fun y hy => div_pos (hf.pos _ (hi hy)) p.det_pos,?_⟩
  · exact (hf.bounded.isCompact_closure.image ha.continuous).isBounded.subset
      (image_mono subset_closure)
  · rw [affineImage,integral_image_eq_integral_abs_det_fderiv_smul volume hf.opened.measurableSet
      (fun x _ => (A.hasFDerivAt.add_const b).hasFDerivWithinAt (x := x)) ha.injective.injOn,
      ← hf.mass]
    refine setIntegral_congr_fun hf.opened.measurableSet fun x _ => ?_
    rw [smul_eq_mul,abs_of_pos p.det_pos,p.density_apply,mul_div_cancel₀ _ p.det_pos.ne']

theorem affine_push (b : E) :
    (law volume U f).map (fun x => A x+b) =
      law volume (affineImage A b U) (affineDensity A b f) := by
  have ha := p.affine_homeo b
  have hj := jacobian_map hf.opened ha.continuous.continuousOn
    (fun x _ => (A.hasFDerivAt.add_const b).hasFDerivWithinAt (x := x)) ha.injective.injOn
    (affineDensity A b f)
  have he : (fun x => |A.det| * affineDensity A b f (A x+b)) = f := by
    ext x
    rw [abs_of_pos p.det_pos,p.density_apply,mul_div_cancel₀ _ p.det_pos.ne']
  rw [he,hf.push_lift ha.continuous.continuousOn] at hj
  exact hj

theorem affine_entropy (b : E) :
    entropy volume (affineImage A b U) (affineDensity A b f) = entropy volume U f - log A.det := by
  have hi : IntegrableOn (fun x => f x*log (f x)) U :=
    ((hf.cont.mul (hf.cont.log fun x hx => (hf.pos x hx).ne')).integrableOn_compact
      hf.bounded.isCompact_closure).mono_set subset_closure
  have hj : IntegrableOn (fun x => f x*log A.det) U :=
    ((hf.cont.mul continuousOn_const).integrableOn_compact
      hf.bounded.isCompact_closure).mono_set subset_closure
  rw [entropy,affineImage,integral_image_eq_integral_abs_det_fderiv_smul volume hf.opened.measurableSet
    (fun x _ => (A.hasFDerivAt.add_const b).hasFDerivWithinAt (x := x)) (p.affine_homeo b).injective.injOn,
    entropy,show log A.det = ∫ x in U, f x*log A.det by rw [integral_mul_const,hf.mass,one_mul],
    ← integral_sub hi hj]
  refine setIntegral_congr_fun hf.opened.measurableSet fun x hx => ?_
  rw [smul_eq_mul,abs_of_pos p.det_pos,p.density_apply,← mul_assoc,mul_div_cancel₀ _ p.det_pos.ne',
    log_div (hf.pos _ (subset_closure hx)).ne' p.det_pos.ne',mul_sub]

theorem affine_self (b : E) (ε : ℝ) :
    euclideanCost ε ((law volume U f).map (fun x => A x+b)) ((law volume U f).map (fun x => A x+b)) =
      transportCost ε (fun z : closure U × closure U => dist (A z.1) (A z.2)^2)
        (liftedLaw U f) (liftedLaw U f) := by
  let := hf.prob
  let τ := fun x : closure U => A x+b
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have hc : Continuous τ := (A.continuous.comp continuous_subtype_val).add continuous_const
  have hi : Function.Injective τ := (p.affine_homeo b).injective.comp Subtype.val_injective
  rw [← hf.push_lift (p.affine_homeo b).continuous.continuousOn]
  have hm := (hc.isClosedEmbedding hi).measurableEmbedding
  have he := embedding_cost (μ := liftedLaw U f) hm hm (F := squaredDist)
    (by unfold squaredDist; fun_prop) (w := 0) le_rfl
    (D := fun z : closure U × closure U => dist (A z.1) (A z.2)^2) (fun _ => sq_nonneg _)
    (fun _ _ => by simp [τ,squaredDist]) ε
  rwa [ENNReal.ofReal_zero,zero_add] at he

theorem affine_reduction (b : E) :
    let μ := law volume U f
    let ν := μ.map (fun x => A (A x)+b)
    let ρ := μ.map (fun x => A x+(0:E))
    euclideanW2Sq μ ν = ENNReal.ofReal (∫ x in U, f x * dist x (A (A x)+b)^2) ∧
      ∀ ε, euclideanCost ε μ ν = euclideanW2Sq μ ν + euclideanCost ε ρ ρ := by
  let := hf.prob
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  let u := fun x : closure U => ‖(x:E)‖^2 - ‖A x‖^2 - 2*⟪(x:E),b⟫
  let D := fun z : closure U × closure U => dist (A z.1) (A z.2)^2
  have ht := p.square_pos.affine_homeo b
  have he (x y : closure U) : dist (x:E) (A (A y)+b)^2 =
      dist (y:E) (A (A y)+b)^2 + u x - u y + D (x,y) := by
    simp only [u,D,dist_eq_norm,norm_sub_sq_real,inner_add_right,← p.inner]
    rw [show ⟪A (A y),(y:E)⟫ = ‖A y‖^2 from p.square_form _]
    ring
  have hc : Continuous (fun y : closure U => A (A y)+b) := ht.continuous.comp continuous_subtype_val
  have h := separable_cost (liftedLaw U f) continuous_subtype_val hc Subtype.val_injective
    (ht.injective.comp Subtype.val_injective) (u := u) (by unfold u; fun_prop) (D := D)
    (by unfold D; fun_prop) (fun _ => sq_nonneg _) (fun _ => by simp [D]) he
  rw [map_liftedLaw,hf.push_lift (F := fun y => A (A y)+b) ht.continuous.continuousOn] at h
  refine ⟨h.1.trans (congrArg ENNReal.ofReal ?_),fun ε => ?_⟩
  · rw [liftedLaw,hf.lift.integral,setIntegral_univ]
    exact domain_integral U (fun x => f x*dist x (A (A x)+b)^2)
  · rw [p.affine_self hf 0 ε]
    exact h.2 ε

end PositiveMap

def affineF (h : ℝ) (U : Set E) [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (A : E →L[ℝ] E) :=
  domainF h (affineImage A 0 U) (affineImage A 0 U) (affineDensity A 0 f) (affineDensity A 0 f)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem PositiveMap.affine_value (p : PositiveMap A) (hf : DomainDensity U f) (b : E) (h : ℝ) :
    domainF h U (affineImage (A.comp A) b U) f (affineDensity (A.comp A) b f) =
      affineF h U f A := by
  obtain ⟨hw,he⟩ := p.affine_reduction hf b
  have hw' : euclideanW2Sq (law volume U f) ((law volume U f).map (fun x => A (A x)+b)) ≠ ∞ :=
    hw ▸ ENNReal.ofReal_ne_top
  let := hf.prob
  dsimp only [affineF,domainF]
  rw [(p.affine_density hf 0).self_pull.1,p.square_pos.affine_entropy hf b,p.affine_entropy hf 0,
    ← p.square_pos.affine_push hf b,← p.affine_push hf 0,ENNReal.toReal_zero]
  simp only [ContinuousLinearMap.comp_apply]
  rw [he,p.affine_self hf,ENNReal.toReal_add hw' (cost_finite _ _ (liftedLaw U f))]
  have hd : log A.det = log (A.comp A).det / 2 :=
    (congrArg log p.square_det).symm.trans (log_sqrt p.square_pos.det_pos.le)
  rw [hd]
  ring

theorem affine_subtraction (p : PositiveMap A) (hf : DomainDensity U f) (b : E) :
    ∃ R : E →L[ℝ] E, PositiveMap R ∧ R.comp R = A ∧ ∀ h : ℝ, 0 < h →
      euclideanBias (h^2) (law volume U f) ((law volume U f).map (fun x => A x+b)) =
        h^2 * (affineF h U f R - domainF h U U f f / 2 - affineF h U f A / 2) := by
  obtain ⟨R,hR,rfl⟩ := p.root
  refine ⟨R,hR,rfl,fun h hh => ?_⟩
  have ht : domainF h (affineImage (R.comp R) b U) (affineImage (R.comp R) b U)
      (affineDensity (R.comp R) b f) (affineDensity (R.comp R) b f) = affineF h U f (R.comp R) := by
    dsimp only [affineF,domainF]
    rw [(p.affine_density hf b).self_pull.1,(p.affine_density hf 0).self_pull.1,
      p.affine_entropy hf b,p.affine_entropy hf 0,← p.affine_push hf b,← p.affine_push hf 0,
      p.affine_self hf b,p.affine_self hf 0]
  rw [p.affine_push hf b,domain_center hf (p.affine_density hf b) hh,hR.affine_value hf b,ht]

end SinkhornBoundary
