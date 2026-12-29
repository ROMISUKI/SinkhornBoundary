module

public import Formalization.NonAffineSinkhorn.ImageRays
public import Formalization.NonAffineSinkhorn.ImageJet
public import Formalization.NonAffineSinkhorn.ImageTrial

/-! Boundary coefficient of the target self cost. All radial integrals
are on the source; both the rate and the row polynomial use the
inverse differential of the map to the target. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Body.Gradient
open Slice Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Body E} (P : X.Gradient)

def leadY (u : Dir E) (t : ℝ) :=
  2*X.ext (P.edgePt u)*log (profile (max 0 (P.rateY u*t)))
def leadingY (u : Dir E) :=
  2*X.ext (P.edgePt u)*((P.rateY u)⁻¹ * Trace.zeroth profile)

theorem leadY_int (u : Dir E) :
    Integrable (P.leadY u) ν ∧ (∫ t, P.leadY u t ∂ν) = P.leadingY u := by
  have hr := P.rateY_pos u
  have he : P.leadY u =ᵐ[ν] fun t => 2*X.ext (P.edgePt u)*log (profile (P.rateY u*t)) := by
    filter_upwards [ae_ray] with t h
    rw [leadY,max_eq_right (mul_nonneg hr.le h)]
  constructor
  · obtain ⟨b,hb,A,_,h⟩ := isProfile_profile.log_decay
    rw [integrable_congr he]
    apply Integrable.const_mul
    apply integrable_of_exp_bound (A := A) (mul_pos hb hr)
      ((isProfile_profile.log_cont.comp (continuousOn_const.mul continuousOn_id)
        (fun _ h => mul_nonneg hr.le h)).aestronglyMeasurable measurableSet_Ici)
    intro t ht
    rw [← neg_mul,mul_assoc]
    exact h _ (mul_nonneg hr.le ht)
  rw [integral_congr_ae he,integral_const_mul,leadingY,Trace.zeroth,ν,ray,
    integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi]
  have h := integral_comp_mul_left_Ioi (fun y => log (profile y)) 0 hr
  rw [mul_zero,smul_eq_mul] at h
  rw [h]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def firstY := surface P.model X.o P.leadingY
def correctionY (u : Dir E) (t : ℝ) :=
  let z := P.edgePt u
  let a := P.rateY u*t
  2*(jacSlope P.model X.ext X.o u*t)*log (profile a) +
    2*X.ext z*(P.accelY u*t^2 * -flux profile a) +
    X.ext z * Approach.variation profile (P.direction z) a (P.heightPoly z a)
def boundaryY := surface P.model X.o (fun u => ∫ t, P.correctionY u t ∂ν)

def project (X : Body E) (x : E) : X.U := ⟨X.r x,X.rm x⟩
def layerDensity (h : ℝ) (x : E) := X.ext x *
  (2*log (profile (P.depth x/h)) + residual X.prob (P.flatY h) (project X x))

omit [Nontrivial E] in
theorem layer_error_eq {h t : ℝ} (u : Dir E) (ha : 0 < P.rateY u*t) (ht : h*t < 1) :
    error P.model X.o P.layerDensity P.leadY h u t =
      let J := jac P.model X.ext X.o u (h*t)
      let w := X.ext (P.edgePt u)
      let x := P.rayPt u (h*t)
      let a := P.rateY u*t
      2*((J-w)/h)*log (profile a) +
        2*J*((log (profile (P.depth x/h))-log (profile a))/h) +
        J*(residual X.prob (P.flatY h) (project X x)/h) := by
  rw [error,leadY,max_eq_right ha.le,sample,ite_eq_left ht]
  dsimp only [jac,layerDensity,rayPt]
  ring

theorem layer_error_limit (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => error P.model X.o P.layerDensity P.leadY h u t)
      (𝓝[>] 0) (𝓝 (P.correctionY u t)) := by
  let z := P.edgePt u
  let x := fun h => P.rayPt u (h*t)
  let a := P.rateY u*t
  obtain ⟨hz,hi⟩ := P.edge_memY u
  have hp := mul_pos (P.rateY_pos u) ht
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), (project X (x h)).val = x h ∧ x h ∈ interior X.U := by
    filter_upwards [(small_mul ht) (Ioc_mem_nhdsGT zero_lt_one)] with h hh
    have hx' := line_in (s := P.model) X.center u hh
    exact ⟨X.re _ (interior_subset hx'),hx'⟩
  have hd := P.scaleY u ht
  have hv : Tendsto (fun h => residual X.prob (P.flatY h) (project X (x h))/h)
      (𝓝[>] 0) (𝓝 (Approach.variation profile (P.direction z) a (P.heightPoly z a))) := by
    apply (P.deficit_limit hz hi (x := project X ∘ x)
      ((P.ray_tendsto u t).congr' (hu.mono fun _ h => h.1.symm))
      (hd.congr' (hu.mono fun _ h => by simp only [comp_apply,h.1]; rfl))
      (hu.mono fun _ h => by rw [comp_apply,h.1]; exact h.2) hp).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [P.flat_deficit hh]
    rfl
  have hl := log_difference isProfile_profile hp hd (P.slopeY u ht)
  have hj := jac_limit (s := P.model) X.center X.ext_smooth u ht
  have hj' : Tendsto (fun h => jac P.model X.ext X.o u (h*t)) (𝓝[>] 0) (𝓝 (X.ext z)) := by
    have hs := (hj.mul small).add_const (X.ext z)
    rw [mul_zero,zero_add] at hs
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [div_mul_cancel₀ _ (show 0 < h from hh).ne']
    exact sub_add_cancel _ _
  apply ((((hj.const_mul 2).mul_const (log (profile a))).add
    ((hj'.const_mul 2).mul hl)).add (hj'.mul hv)).congr'
  filter_upwards [(small_mul ht) (Ioo_mem_nhdsGT zero_lt_one)] with h hh
  exact (P.layer_error_eq u hp hh.2).symm

variable [IsProbabilityMeasure X.prob]

theorem layer_dom :
    ∃ M : ℝ → ℝ, Integrable M ν ∧ ∀ h : ℝ, 0 < h → ∀ u : Dir E, ∀ t : ℝ, 0 < t →
      |error P.model X.o P.layerDensity P.leadY h u t| ≤ M t := by
  obtain ⟨d,hd,hb⟩ := P.lowerY
  obtain ⟨K,hK,hk⟩ := P.errorY
  obtain ⟨A,hA,B,hB,hf⟩ := jac_bounds (s := P.model) X.center X.ext_smooth
  obtain ⟨a,ha,L,hL,hl⟩ := isProfile_profile.log_decay
  obtain ⟨b,hb',D,hD,hv⟩ := Radial.log_lip isProfile_profile
  obtain ⟨k,hk',C,hC,hw⟩ := P.flat_decay
  let M := fun t : ℝ => 2*((A+B)*t)*(L*exp (-(a*d)*t)) +
    2*A*(D*exp (-(b*d)*t)*(K*t^2)) + A*(C*exp (-(k*d)*t))
  refine ⟨M,?_,?_⟩
  · have h₁ := (poly_exp_int 1 (mul_pos ha hd)).const_mul (2*(A+B)*L)
    have h₂ := (poly_exp_int 2 (mul_pos hb' hd)).const_mul (2*A*D*K)
    have h₃ := (poly_exp_int 0 (mul_pos hk' hd)).const_mul (A*C)
    apply ((h₁.add h₂).add h₃).congr
    filter_upwards with t
    simp only [Pi.add_apply,M]
    ring
  intro h hh u t ht
  obtain ⟨h₁,h₂⟩ := hb u
  obtain ⟨h₃,h₄⟩ := hf u
  have h₅ := mul_le_mul_of_nonneg_right h₁ ht.le
  have ha' := (mul_pos hd ht).trans_le h₅
  have hlog := (hl _ ha'.le).trans (mul_le_mul_of_nonneg_left (exp_decrease ha h₅) hL.le)
  by_cases ht' : h*t < 1
  · have hs : h*t ∈ Icc (0:ℝ) 1 := ⟨(mul_pos hh ht).le,ht'.le⟩
    obtain ⟨hu,hj⟩ := h₄ _ hs
    let x := P.rayPt u (h*t)
    have hx : d*t ≤ P.depth x/h := by
      rw [le_div_iff₀ hh]
      exact le_trans (le_of_eq (by ring)) (h₂ _ hs)
    have hv' := hv _ _ _ (mul_pos hd ht).le hx h₅
    have hδ : |P.depth x/h-P.rateY u*t| ≤ K*t^2*h := by
      rw [div_sub' hh.ne',abs_div,abs_of_pos hh,div_le_iff₀ hh,
        show h*(P.rateY u*t) = P.rateY u*(h*t) by ring]
      exact (hk _ _ hs).trans_eq (by ring)
    have hw' := hw h hh (project X x)
    have hvx : (project X x).val = x := X.re _ (line_mem (s := P.model) X.center u hs)
    rw [hvx] at hw'
    rw [P.layer_error_eq u ha' ht']
    apply abs_triple
    · apply doubled _ hlog
      rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
      apply hj.trans
      rw [mul_comm h,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) ht.le) hh.le
    · apply doubled hu
      rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,mul_assoc _ (K*t^2)]
      rw [← neg_mul b d,mul_assoc (-b)]
      exact hv'.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
    rw [abs_mul]
    exact mul_le_mul hu (hw'.trans (mul_le_mul_of_nonneg_left (exp_decrease hk' hx) hC))
      (abs_nonneg _) hA
  rw [error,sample,ite_eq_right ht',zero_sub,leadY,max_eq_right ha'.le,abs_div,abs_neg,abs_of_pos hh]
  have hq : |X.ext (P.edgePt u)|/h ≤ (A+B)*t := by
    rw [div_le_iff₀ hh,mul_assoc,mul_comm t]
    exact h₃.trans ((le_add_of_nonneg_right hB).trans
      (le_mul_of_one_le_right (add_nonneg hA hB) (le_of_not_gt ht')))
  unfold M
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [← abs_of_pos hh,← abs_div,mul_div_right_comm,mul_div_assoc]
  apply doubled _ hlog
  rwa [abs_div,abs_of_pos hh]

theorem image_layer_limit :
    Tendsto (fun h => ((∫ x in X.U, P.layerDensity h x)-h*P.firstY)/h^2)
      (𝓝[>] 0) (𝓝 P.boundaryY) := by
  let _ : CompactSpace X.U := isCompact_iff_compactSpace.mp X.compact
  obtain ⟨M,hm,hb⟩ := P.layer_dom
  have hj (h : ℝ) (hh : 0 < h) : Continuous (P.layerDensity h) :=
    X.ext_cont.mul ((continuous_const.mul (isProfile_profile.log_cont.comp_continuous
      (P.depth_cont.div_const h) (fun x => div_nonneg (P.depth_nonneg x) hh.le))).add
        ((residual_cont X.prob (P.flat_cont hh)).comp (X.cr.subtype_mk _)))
  have hr := P.rateY_cont
  have he : Continuous P.edgePt := edge_cont (s := P.model) X.center
  have hl : Continuous (uncurry P.leadY) := by
    apply Continuous.mul (continuous_const.mul (X.ext_cont.comp (he.comp continuous_fst)))
    exact isProfile_profile.log_cont.comp_continuous
      (continuous_const.max ((hr.comp continuous_fst).mul continuous_snd)) (fun _ => le_max_left _ _)
  have ha : Continuous P.leadingY := (continuous_const.mul (X.ext_cont.comp he)).mul
    ((hr.inv₀ (fun u => (P.rateY_pos u).ne')).mul continuous_const)
  exact integrate_limit (s := P.model) X.center (B := P.correctionY) hj hl ha
    (fun u => (P.leadY_int u).1) (fun u => (P.leadY_int u).2) hm hb
    (ae_of_all _ fun u _ ht => P.layer_error_limit u ht)

end NonAffineSinkhorn.Body.Gradient
