module

public import Formalization.SinkhornBoundary.Quantile
public import Formalization.SinkhornBoundary.Skew

/-! ## The geometric-mean coordinate for two interval densities -/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace SinkhornBoundary

def geo (u v : ℝ → ℝ) (s : ℝ) := √(u s * v s)
def logRatio (u v : ℝ → ℝ) (s : ℝ) := (log (v s)-log (u s))/2

structure Common (u v : ℝ → ℝ) (M : ℝ) (ρ p : ℝ → ℝ) (Z : ℝ ≃o ℝ) : Prop where
  quant : Quantile M ρ Z
  smooth : ContDiffOn ℝ 2 p (seg M)
  mean : traceDensity ρ Z = geo u v
  ratio : p ∘ Z = logRatio u v

variable {L R M : ℝ} {f g u v ρ p : ℝ → ℝ} {X Y Z : ℝ ≃o ℝ}

theorem common_exists (q : Quantile L f X) (r : Quantile R g Y) :
    ∃ M ρ p Z, Common (traceDensity f X) (traceDensity g Y) M ρ p Z := by
  let u := traceDensity f X
  let v := traceDensity g Y
  let w := geo u v
  have hp (s : ℝ) (hs : s ∈ seg 1) : 0 < u s * v s := mul_pos (q.trace_pos _ hs) (r.trace_pos _ hs)
  have hw (s : ℝ) (hs : s ∈ seg 1) : 0 < w s := sqrt_pos.mpr (hp _ hs)
  have hd : ContDiffOn ℝ 2 w (seg 1) :=
    (q.trace_smooth.mul r.trace_smooth).sqrt fun s hs => (hp s hs).ne'
  have he : ContDiffOn ℝ 2 (logRatio u v) (seg 1) :=
    ((r.trace_smooth.log (fun s hs => (r.trace_pos _ hs).ne')).sub
      (q.trace_smooth.log (fun s hs => (q.trace_pos _ hs).ne'))).div_const 2
  have hi : ContDiffOn ℝ 2 (fun s => (w s)⁻¹) (seg 1) := hd.inv fun s hs => (hw s hs).ne'
  obtain ⟨Z,hZ⟩ := primitive_iso zero_lt_one hi.continuousOn fun s hs => inv_pos.mpr (hw s hs)
  let M := ∫ s, (w s)⁻¹ ∂dx 1
  let ρ := w ∘ Z.symm
  let p := logRatio u v ∘ Z.symm
  have hz : ContDiffOn ℝ 2 Z.symm (seg M) := hZ.inverse_smooth (hi.of_le (by norm_num))
  have hc : Parametrization M 1 ρ Z.symm := by
    have hc' := hZ.inverse
    simp only [inv_inv] at hc'
    exact hc'
  refine ⟨M,ρ,p,Z,⟨hc,hd.comp hz hZ.back⟩,he.comp hz hZ.back,?_,?_⟩
  · ext s
    simp [traceDensity,ρ,w,u,v]
  · ext s
    simp [p,u,v]

theorem mean_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (√(a*b)) = (log a+log b)/2 := by rw [log_sqrt (by positivity), log_mul ha.ne' hb.ne']

theorem mean_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    exp ((log b-log a)/2) = a⁻¹ * √(a*b) := by
  rw [show (log b-log a)/2 = -log a + log (√(a*b)) by rw [mean_log ha hb]; ring,
    exp_add,exp_neg,exp_log ha,exp_log (by positivity : 0 < √(a*b))]

theorem Quantile.position_deriv (q : Quantile L f X) (s : Quantile M ρ Z) (a : ℝ)
    (z : ℝ) (hz : z ∈ seg M) :
    HasDerivAt (position X Z a) ((traceDensity f X (Z.symm z))⁻¹ * ρ z) z :=
  ((q.forward.deriv _ (s.cdf.maps hz)).comp z (s.cdf.deriv _ hz)).add_const _

namespace Common

variable (q : Quantile L f X) (r : Quantile R g Y)
  (c : Common (traceDensity f X) (traceDensity g Y) M ρ p Z)
include c

theorem change (z : ℝ) :
    ρ z = geo (traceDensity f X) (traceDensity g Y) (Z.symm z) ∧
    p z = logRatio (traceDensity f X) (traceDensity g Y) (Z.symm z) := by
  rw [← c.mean,← c.ratio,traceDensity,Function.comp_apply,Z.apply_symm_apply]
  exact ⟨rfl,rfl⟩

include q r

theorem speed (s : ℝ) (hs : s ∈ seg 1) :
    HasDerivAt Z (√(deriv X s * deriv Y s)) s := by
  have h := c.quant.forward.deriv s hs
  rw [c.mean,geo] at h
  rw [(q.forward.deriv _ hs).deriv,(r.forward.deriv _ hs).deriv, ← mul_inv, sqrt_inv]
  exact h

theorem aligned (a b : ℝ) : Aligned M p (position X Z a) (position Y Z b) := by
  refine ⟨c.quant.length,c.smooth.continuousOn,?_,?_⟩
  · intro z hz
    have hs := c.quant.cdf.maps hz
    have ht := q.position_deriv c.quant a z hz
    rw [(c.change z).1,geo] at ht
    rw [(c.change z).2,logRatio,mean_exp (q.trace_pos _ hs) (r.trace_pos _ hs)]
    exact ht.hasDerivWithinAt
  · intro z hz
    have hs := c.quant.cdf.maps hz
    have ht := r.position_deriv c.quant b z hz
    rw [(c.change z).1,geo,mul_comm (traceDensity f X _)] at ht
    rw [(c.change z).2,logRatio,← neg_div,neg_sub,mean_exp (r.trace_pos _ hs) (q.trace_pos _ hs)]
    exact ht.hasDerivWithinAt

theorem entropy : intervalEnt M ρ = (intervalEnt L f + intervalEnt R g)/2 := by
  have hi : Integrable (fun s => log (traceDensity f X s)) (dx 1) :=
    (q.trace_smooth.continuousOn.log fun _ hs => (q.trace_pos _ hs).ne').integrableOn_Icc
  have hj : Integrable (fun s => log (traceDensity g Y s)) (dx 1) :=
    (r.trace_smooth.continuousOn.log fun _ hs => (r.trace_pos _ hs).ne').integrableOn_Icc
  rw [c.quant.entropy,q.entropy,r.entropy,c.mean,← integral_add hi hj,← integral_div]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
    mean_log (q.trace_pos s hs) (r.trace_pos s hs)

theorem reduction (a b ε : ℝ) :
    entropicCost ε (shiftedLaw L f a) (shiftedLaw R g b) =
      wassersteinSq (shiftedLaw L f a) (shiftedLaw R g b) +
        transportCost ε (oriented p) (intervalLaw M ρ) (intervalLaw M ρ) := by
  let : IsProbabilityMeasure (intervalLaw M ρ) := c.quant.density.prob
  exact ((c.aligned q r a b).reduction (μ := intervalLaw M ρ) c.quant.density.ae (q.reversible c.quant a)
    (r.reversible c.quant b)).2 ε

end Common
end SinkhornBoundary
