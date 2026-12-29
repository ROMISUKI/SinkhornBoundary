module

public import Formalization.NonAffineSinkhorn.RayJet
public import Formalization.NonAffineSinkhorn.Surface
public import Formalization.NonAffineSinkhorn.Push
public import Formalization.NonAffineSinkhorn.BallLog

/-! The integrand of the second boundary coefficient. The first two
summands differentiate the polar density and depth, respectively.
The last is the signed variation of the truncated row. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {F f : E → ℝ} {c : E}
namespace Cone

def lead (s : Model E) (F f : E → ℝ) (c : E) (u : Dir E) (t : ℝ) :=
  2*f (edge s c u) * log (s.m (max 0 (rate s F c u*t)))

def leading (s : Model E) (F f : E → ℝ) (c : E) (u : Dir E) :=
  2*f (edge s c u) * ((rate s F c u)⁻¹ * Trace.zeroth s.m)

def correction [MeasurableSpace E] [BorelSpace E] (p : Frame s)
    (F f : E → ℝ) (c : E) (u : Dir E) (t : ℝ) :=
  let z := edge s c u
  let a := rate s F c u*t
  2*(jacSlope s f c u*t)*log (s.m a) +
    2*f z*(accel s F c u*t^2 * -flux s.m a) +
    f z * Approach.variation s.m (p.outer F z) a (p.quadraticHeight F z a)

theorem poly_exp_int (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => t^n * exp (-c*t)) ν := by
  have hs : (-1:ℝ) < (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [ν,ray,← IntegrableOn,integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [Real.rpow_one,Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hc

theorem lead_int (f : E → ℝ) (u : Dir E) (hr : 0 < rate s F c u) :
    Integrable (lead s F f c u) ν ∧ (∫ t, lead s F f c u t ∂ν) = leading s F f c u := by
  let a := rate s F c u
  have ht : 0 < a := hr
  have he : lead s F f c u =ᵐ[ν] fun t => 2*f (edge s c u)*log (s.m (a*t)) := by
    filter_upwards [ae_ray] with t h
    rw [lead,max_eq_right (mul_nonneg hr.le h)]
  constructor
  · obtain ⟨b,hb,A,hA,h⟩ := s.profile.log_decay
    rw [integrable_congr he]
    apply Integrable.const_mul
    apply integrable_of_exp_bound (A := A) (mul_pos hb ht)
      ((s.profile.log_cont.comp (continuousOn_const.mul continuousOn_id)
        (fun _ h => mul_nonneg ht.le h)).aestronglyMeasurable measurableSet_Ici)
    intro t ht'
    rw [← neg_mul,mul_assoc]
    exact h _ (mul_nonneg ht.le ht')
  rw [integral_congr_ae he,integral_const_mul,leading,Trace.zeroth,ν,ray,
    integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi]
  have h := integral_comp_mul_left_Ioi (fun y => log (s.m y)) 0 ht
  rw [mul_zero,smul_eq_mul] at h
  rw [h]

variable [MeasurableSpace E] [BorelSpace E]

def density (p : Frame s) (f : E → ℝ) (r : E → s.U) (h : ℝ) (x : E) :=
  f x * (2*log (s.m (s.R x/h)) + residual s.μ (p.chartP h) (r x))

attribute [local instance] Measure.Subtype.measureSpace
theorem density_integral [IsProbabilityMeasure s.μ] (p : Frame s)
    (hf : ∀ x : s.U, s.f x = f x) {r : E → s.U} (hr : ∀ x : s.U, r x = x)
    {h : ℝ} (hh : 0 < h) :
    (∫ x in s.U, density p f r h x) = p.layer h := by
  rw [← integral_subtype s.compact.measurableSet (density p f r h),p.layer_row hh,Model.μ,
    weighted_integral s.cf.measurable (fun x => (s.fp x).le)]
  apply integral_congr_ae
  filter_upwards with x
  rw [density,hf x,hr]
  rfl

theorem density_cont [IsProbabilityMeasure s.μ] (p : Frame s) (hf : Continuous f)
    {r : E → s.U} (hr : Continuous r) {h : ℝ} (hh : 0 < h) :
    Continuous (density p f r h) := by
  let _ : CompactSpace s.U := isCompact_iff_compactSpace.mp s.compact
  exact hf.mul ((continuous_const.mul (s.profile.log_cont.comp_continuous
    (s.cr.div_const h) (fun x => div_nonneg (s.rn x) hh.le))).add
      ((residual_cont s.μ (p.chartP_cont hh)).comp hr))

theorem error_eq (p : Frame s) (f : E → ℝ) (r : E → s.U)
    {h t : ℝ} (u : Dir E) (ha : 0 < rate s F c u*t) (ht : h*t < 1) :
    error s c (density p f r) (lead s F f c) h u t =
      let J := jac s f c u (h*t)
      let w := f (edge s c u)
      let x := line s c u (h*t)
      let a := rate s F c u*t
      2*((J-w)/h)*log (s.m a) +
        2*J*((log (s.m (s.R x/h))-log (s.m a))/h) +
        J*(residual s.μ (p.chartP h) (r x)/h) := by
  rw [error,lead,max_eq_right ha.le,sample,ite_eq_left ht]
  dsimp only [jac,density]
  ring

end Cone
open Cone
namespace Model.Defining
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (H : s.Defining F) (p : Frame s) (hc : c ∈ interior s.U)
  (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
include H hc he

theorem error_limit (hf : ContDiffOn ℝ 1 f s.U)
    {r : E → s.U} (hr' : ∀ x : s.U, r x = x)
    (u : Dir E) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h => error s c (density p f r) (lead s F f c) h u t)
      (𝓝[>] 0) (𝓝 (Cone.correction p F f c u t)) := by
  let z := edge s c u
  let x := fun h => line s c u (h*t)
  let a := rate s F c u*t
  obtain ⟨hz,hi⟩ := edge_mem hc u
  have hp := mul_pos (H.rate_pos hc u) ht
  have hx : Tendsto x (𝓝[>] 0) (𝓝 z) := by
    simpa only [x,line,zero_mul,zero_smul,add_zero,z] using
      tendsto_const_nhds (x := z) (f := 𝓝[>] (0:ℝ)) |>.add
        ((small.mul_const t).smul (tendsto_const_nhds (x := c-z)))
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), (r (x h)).val = x h ∧ x h ∈ interior s.U := by
    filter_upwards [(small_mul ht) (Ioc_mem_nhdsGT zero_lt_one)] with h hh
    have hx' := line_in hc u hh
    exact ⟨congrArg Subtype.val (hr' ⟨_,interior_subset hx'⟩),hx'⟩
  have hd := H.depth_scale hc he u ht
  have hv := H.residual_limit p he hz hi (x := r ∘ x)
    (hx.congr' (hu.mono fun _ h => h.1.symm))
    (hd.congr' (hu.mono fun _ h => by simp only [comp_apply,h.1]; rfl))
    (hu.mono fun _ h => by rw [comp_apply,h.1]; exact h.2) hp
  have hl := log_difference s.profile hp hd (H.depth_slope hc he u ht)
  have hj := jac_limit hc hf u ht
  have hj' : Tendsto (fun h => jac s f c u (h*t)) (𝓝[>] 0) (𝓝 (f z)) := by
    have hs := (hj.mul small).add_const (f z)
    rw [mul_zero,zero_add] at hs
    apply hs.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [div_mul_cancel₀ _ (show 0 < h from hh).ne']
    exact sub_add_cancel _ _
  apply ((((hj.const_mul 2).mul_const (log (s.m a))).add
    ((hj'.const_mul 2).mul hl)).add (hj'.mul hv)).congr'
  filter_upwards [(small_mul ht) (Ioo_mem_nhdsGT zero_lt_one)] with h hh
  exact (error_eq p f r u hp hh.2).symm

end Model.Defining
end NonAffineSinkhorn
