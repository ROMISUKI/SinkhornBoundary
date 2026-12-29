module

public import Formalization.SinkhornBoundary.Jacobian
public import Formalization.SinkhornBoundary.PushCost

/-! ## Pullback of the original ambient transport problem (§5.1) -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {U V : Set E} {f g Φ : E → ℝ} {T : E → E} {M : E → E →L[ℝ] E} {c L B h : ℝ}

def domainF (h : ℝ) (U V : Set E) (f g : E → ℝ) :=
  let μ := law volume U f
  let σ := law volume V g
  ((euclideanCost (h^2) μ σ).toReal - (euclideanW2Sq μ σ).toReal)/h^2 + gaussianShift E h +
    (entropy volume U f + entropy volume V g)/2

def bulkScale (U : Set E) (f : E → ℝ) (M : E → E →L[ℝ] E) (x : closure U) :=
  √(f x) * √(√((M x).det))

theorem DomainDensity.self_pull (hf : DomainDensity U f) :
    euclideanW2Sq (law volume U f) (law volume U f) = 0 ∧
    ∀ ε, euclideanCost ε (law volume U f) (law volume U f) =
      transportCost ε squaredDist (liftedLaw U f) (liftedLaw U f) := by
  let := hf.prob
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  obtain ⟨hw,he⟩ := separable_cost (liftedLaw U f) continuous_subtype_val continuous_subtype_val
    Subtype.val_injective Subtype.val_injective (u := fun _ => 0) (D := squaredDist)
    continuous_const (by unfold squaredDist; fun_prop) (fun _ => sq_nonneg _)
    (fun _ => by simp [squaredDist]) (fun s t => by simp [squaredDist]; rfl)
  simp only [map_liftedLaw,dist_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    integral_zero,ENNReal.ofReal_zero] at hw
  simp only [map_liftedLaw,hw,zero_add] at he
  exact ⟨hw,he⟩

theorem domain_center (hf : DomainDensity U f) (hg : DomainDensity V g) (hh : 0 < h) :
    euclideanBias (h^2) (law volume U f) (law volume V g) =
      h^2 * (domainF h U V f g - domainF h U U f f/2 - domainF h V V g g/2) := by
  dsimp only [euclideanBias,domainF]
  rw [hf.self_pull.1,hg.self_pull.1,ENNReal.toReal_zero]
  field_simp
  ring

namespace GradientMap

variable (p : GradientMap U Φ T M c L B) (hf : DomainDensity U f) (hg : DomainDensity V g)
include p hf

theorem reduction (hp : (law volume U f).map T = law volume V g) :
    euclideanW2Sq (law volume U f) (law volume V g) =
      ENNReal.ofReal (∫ x in U, f x * dist x (T x)^2) ∧
    ∀ ε, euclideanCost ε (law volume U f) (law volume V g) =
      euclideanW2Sq (law volume U f) (law volume V g) +
        transportCost ε (directed U Φ T) (liftedLaw U f) (liftedLaw U f) := by
  let := hf.prob
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have ht : Continuous (fun x : closure U => T x) :=
    continuousOn_iff_continuous_domRestrict.mp p.map_cont
  have hu : Continuous (fun x : closure U => ‖(x:E)‖^2 - 2*Φ x) :=
    (continuous_subtype_val.norm.pow 2).sub (continuous_const.mul
      (continuousOn_iff_continuous_domRestrict.mp p.potential_cont))
  have he (x y : closure U) : dist (x:E) (T y)^2 = dist (y:E) (T y)^2 +
      (‖(x:E)‖^2-2*Φ x) - (‖(y:E)‖^2-2*Φ y) + directed U Φ T (x,y) := by
    simp only [directed,gap,dist_eq_norm,norm_sub_sq_real,inner_sub_right,
      real_inner_comm (T y) (x:E),real_inner_comm (T y) (y:E)]
    ring
  have h := separable_cost (liftedLaw U f) continuous_subtype_val ht Subtype.val_injective
    (fun x y h => Subtype.ext (p.inj x.property y.property h)) hu p.cubic.cont p.cubic.nonneg
    (fun _ => by simp [directed,gap]) he
  rw [map_liftedLaw,hf.push_lift p.map_cont,hp] at h
  refine ⟨h.1.trans (congrArg ENNReal.ofReal ?_),h.2⟩
  rw [liftedLaw,hf.lift.integral,setIntegral_univ]
  exact domain_integral U (fun x => f x * dist x (T x)^2)

theorem bulk_cont : Continuous (bulkScale U f M) :=
  (continuousOn_iff_continuous_domRestrict.mp hf.cont).sqrt.mul
    (ContinuousLinearMap.continuous_det.comp
      (continuousOn_iff_continuous_domRestrict.mp p.jac_cont)).sqrt.sqrt

theorem bulk_pos (x : closure U) : 0 < bulkScale U f M x :=
  mul_pos (sqrt_pos.mpr (hf.pos _ x.property)) (sqrt_pos.mpr
    (sqrt_pos.mpr (p.det_pos _ x.property)))

include hg

theorem entropy_change (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g) :
    entropy volume V g = entropy volume U f - ∫ x in U, f x*log (M x).det := by
  have hj := p.jacobian hf hg hv hp
  have hm : MapsTo T (closure U) (closure V) := by
    rw [← hv]
    exact (mapsTo_image T U).closure_of_continuousOn p.map_cont
  have hi : IntegrableOn (fun x => f x*log (f x)) U :=
    ((hf.cont.mul (hf.cont.log fun x hx => (hf.pos x hx).ne')).integrableOn_compact
      hf.bounded.isCompact_closure).mono_set subset_closure
  have hk : IntegrableOn (fun x => f x*log (M x).det) U :=
    ((hf.cont.mul ((ContinuousLinearMap.continuous_det.comp_continuousOn p.jac_cont).log
      fun x hx => (p.det_pos x hx).ne')).integrableOn_compact
        hf.bounded.isCompact_closure).mono_set subset_closure
  unfold entropy
  rw [← hv,integral_image_eq_integral_abs_det_fderiv_smul volume hf.opened.measurableSet
    (fun x hx => (p.jac x (subset_closure hx)).mono subset_closure) (p.inj.mono subset_closure),
    ← integral_sub hi hk]
  refine setIntegral_congr_fun hf.opened.measurableSet fun x hx => ?_
  have hx' := subset_closure hx
  rw [smul_eq_mul,abs_of_pos (p.det_pos _ hx'),hj x hx',
    log_mul (p.det_pos _ hx').ne' (hg.pos _ (hm hx')).ne']
  ring

theorem bulk_identity (hv : T '' U = V) (hp : (law volume U f).map T = law volume V g)
    {a : closure U → ℝ} (ha : Continuous a) (ha₀ : ∀ x, 0 < a x) :
    2*(∫ x : closure U, f x*log (a x/bulkScale U f M x) ∂domainVolume U) =
      2*(∫ x : closure U, f x*log (a x) ∂domainVolume U) -
        2*entropy (domainVolume U) univ (fun x => f x) +
        (entropy volume U f + entropy volume V g)/2 := by
  let := domain_finite hf.bounded.isCompact_closure
  let := isCompact_iff_compactSpace.mp hf.bounded.isCompact_closure
  have hc : Continuous (fun x : closure U => f x) := continuousOn_iff_continuous_domRestrict.mp hf.cont
  have hd : Continuous (fun x : closure U => (M x).det) :=
    ContinuousLinearMap.continuous_det.comp (continuousOn_iff_continuous_domRestrict.mp p.jac_cont)
  have ia : Integrable (fun x : closure U => f x*log (a x)) (domainVolume U) :=
    compact_int (hc.mul (ha.log fun x => (ha₀ x).ne'))
  have ib : Integrable (fun x : closure U => f x*log (f x)) (domainVolume U) :=
    compact_int (hc.mul (hc.log fun x => (hf.pos _ x.property).ne'))
  have id : Integrable (fun x : closure U => f x*log (M x).det) (domainVolume U) :=
    compact_int (hc.mul (hd.log fun x => (p.det_pos _ x.property).ne'))
  have he : (∫ x : closure U, f x*log (a x/bulkScale U f M x) ∂domainVolume U) =
      (∫ x : closure U, f x*log (a x) ∂domainVolume U) -
      ((∫ x : closure U, f x*log (f x) ∂domainVolume U)/2 +
        (∫ x : closure U, f x*log (M x).det ∂domainVolume U)/4) := by
    rw [← integral_div,← integral_div,← integral_add (ib.div_const _) (id.div_const _),
      ← integral_sub ia ((ib.div_const _).fun_add (id.div_const _))]
    apply integral_congr_ae
    filter_upwards with x
    have h₁ := hf.pos _ x.property
    have h₂ := p.det_pos _ x.property
    rw [log_div (ha₀ x).ne' (p.bulk_pos hf x).ne',bulkScale,
      log_mul (by positivity) (by positivity),log_sqrt h₁.le,log_sqrt (sqrt_nonneg _),
      log_sqrt h₂.le]
    ring
  rw [he,p.entropy_change hf hg hv hp,entropy,entropy,setIntegral_univ,
    domain_integral U (fun x => f x*log (f x)),domain_integral U (fun x => f x*log (M x).det)]
  ring

end GradientMap
end SinkhornBoundary
