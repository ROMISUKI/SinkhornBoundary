module

public import Formalization.NonAffineSinkhorn.LayerBound

/-! Explicit coefficients for the centred cost on a compact convex
body. Neither coefficient contains a limit or a transport infimum. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Metric Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Cone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {s : Model E} {F f : E → ℝ} {c : E}
  [MeasurableSpace E] [BorelSpace E]

def Model.firstCoeff (s : Model E) (F f : E → ℝ) (c : E) :=
  surface s c (leading s F f c)

def Frame.surfaceCoeff (p : Frame s) (F f : E → ℝ) (c : E) :=
  surface s c (fun u => ∫ t, Cone.correction p F f c u t ∂ν)

def Frame.secondCoeff (p : Frame s) (F f : E → ℝ) (c : E) :=
  (∫ x in s.U, p.integrand (stdOrthonormalBasis ℝ E) x) + p.surfaceCoeff F f c

namespace Model.Defining
variable [Nontrivial E] [IsProbabilityMeasure s.μ]
  (H : s.Defining F) (p : Frame s) (hc : c ∈ interior s.U)
  (hf : ContDiffOn ℝ 1 f s.U) (hc' : Continuous f) (he : ∀ x : s.U, s.f x = f x)
include H hc hf hc' he

theorem layer_limit (hd : ∀ x ∈ s.U, s.R x = F x / s.speed F x) :
    Tendsto (fun h => (p.layer h - h*s.firstCoeff F f c)/h^2)
      (𝓝[>] 0) (𝓝 (p.surfaceCoeff F f c)) := by
  obtain ⟨r,hr,hr₁,hr₂⟩ := retract_convex ⟨c,interior_subset hc⟩ s.compact.isComplete s.convex
  let R := fun x => (⟨r x,hr₁ x⟩ : s.U)
  have hr' : ∀ x : s.U, R x = x := fun x => Subtype.ext (hr₂ _ x.property)
  obtain ⟨M,hm,hb⟩ := H.error_dom p hc hd hf hr'
  have hj (h : ℝ) (hh : 0 < h) := density_cont p hc' (show Continuous R from hr.subtype_mk _) hh
  have hr₃ := H.rate_cont hc
  have h₁ := edge_cont hc
  have hl : Continuous (uncurry (lead s F f c)) := by
    apply Continuous.mul (continuous_const.mul (hc'.comp (h₁.comp continuous_fst)))
    exact s.profile.log_cont.comp_continuous
      (continuous_const.max ((hr₃.comp continuous_fst).mul continuous_snd)) (fun _ => le_max_left _ _)
  have ha : Continuous (leading s F f c) := (continuous_const.mul (hc'.comp h₁)).mul
    ((hr₃.inv₀ (fun u => (H.rate_pos hc u).ne')).mul continuous_const)
  have hlim := integrate_limit hc (B := Cone.correction p F f c) hj hl ha
    (fun u => (lead_int f u (H.rate_pos hc u)).1)
    (fun u => (lead_int f u (H.rate_pos hc u)).2) hm hb
    (ae_of_all _ fun u _ ht => H.error_limit p hc hd hf hr' u ht)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [density_integral p he hr' hh]
  rfl

theorem expansion_at_depth (hd : ∀ x ∈ s.U, s.R x = F x / s.speed F x) :
    Tendsto (fun h => (s.value h - h*s.firstCoeff F f c)/h^2)
      (𝓝[>] 0) (𝓝 (p.secondCoeff F f c)) := by
  have h₁ := p.value_interior (stdOrthonormalBasis ℝ E) (H.depth p hd)
  have h₂ := H.layer_limit p hc hf hc' he hd
  apply (h₁.add h₂).congr
  intro h
  rw [← add_div,sub_add_sub_cancel]

/-- The value itself does not depend on the chosen trial depth.
The normalized depth only enters the proof of the boundary limit. -/
theorem expansion :
    Tendsto (fun h => (s.value h - h*s.firstCoeff F f c)/h^2)
      (𝓝[>] 0) (𝓝 (p.secondCoeff F f c)) := by
  have : IsProbabilityMeasure H.normalized.μ := ‹IsProbabilityMeasure s.μ›
  have h : H.normalized.Defining F := ⟨H.smooth,H.inside,H.zero,H.regular⟩
  let q : Frame H.normalized := ⟨p.A,p.B,p.ca,p.ci,p.cb,p.pair,p.factor,p.volume⟩
  exact h.expansion_at_depth q hc hf hc' he H.normalized_eq

end Model.Defining
end NonAffineSinkhorn
