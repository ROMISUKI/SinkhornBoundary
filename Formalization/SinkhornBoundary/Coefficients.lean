module

public import Formalization.SinkhornBoundary.Common

/-! ## Both coefficients in the interval theorem, in quantile coordinates -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set

namespace SinkhornBoundary

def endpointA (u v : ℝ → ℝ) := (√(u 0) - √(v 0))^2 + (√(u 1) - √(v 1))^2
def endpointD (u v : ℝ → ℝ) :=
  (u 0-v 0)*(slope 1 u 0 - slope 1 v 0) - (u 1-v 1)*(slope 1 u 1 - slope 1 v 1)
def bulk (u v : ℝ → ℝ) (s : ℝ) :=
  (v s/(3*u s) - 1/2)*(slope 1 u s)^2 + (u s/(3*v s) - 1/2)*(slope 1 v s)^2 +
    slope 1 u s * slope 1 v s / 3
def coefficientB (u v : ℝ → ℝ) := (∫ s, bulk u v s ∂dx 1)/16 - C₁*endpointD u v

variable {L R M s : ℝ} {u v ρ p f g : ℝ → ℝ} {X Y Z : ℝ ≃o ℝ}

theorem geo_diff (hu : ContDiffOn ℝ 2 u (seg 1)) (hv : ContDiffOn ℝ 2 v (seg 1))
    (hs : s ∈ seg 1) (ha : 0 < u s) (hb : 0 < v s) :
    slope 1 (geo u v) s =
      (slope 1 u s*v s+u s*slope 1 v s)/(2*geo u v s) ∧
    slope 1 (logRatio u v) s =
      (slope 1 v s/v s - slope 1 u s/u s)/2 := by
  have du := (hu.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have dv := (hv.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hd := uniqueDiffOn_Icc zero_lt_one s hs
  exact ⟨((du.mul dv).sqrt (mul_pos ha hb).ne').derivWithin hd,
    (((dv.log hb.ne').sub (du.log ha.ne')).div_const 2).derivWithin hd⟩

theorem geo_endpoint (hu : ContDiffOn ℝ 2 u (seg 1)) (hv : ContDiffOn ℝ 2 v (seg 1))
    (hs : s ∈ seg 1) (ha : 0 < u s) (hb : 0 < v s) :
    2*geo u v s - u s - v s = -(√(u s)-√(v s))^2 ∧
    2*geo u v s*slope 1 (geo u v) s - u s*slope 1 u s - v s*slope 1 v s =
      -(u s-v s)*(slope 1 u s - slope 1 v s) := by
  constructor
  · rw [geo,sqrt_mul ha.le,sub_sq,sq_sqrt ha.le,sq_sqrt hb.le]; ring
  · have hw : 0 < geo u v s := sqrt_pos.mpr (mul_pos ha hb)
    rw [(geo_diff hu hv hs ha hb).1,mul_div_cancel₀ _ (by positivity : 2*geo u v s ≠ 0)]
    ring

theorem geo_bulk (hu : ContDiffOn ℝ 2 u (seg 1)) (hv : ContDiffOn ℝ 2 v (seg 1))
    (hs : s ∈ seg 1) (ha : 0 < u s) (hb : 0 < v s) :
    bulk u v s = (slope 1 (geo u v) s)^2 +
      (geo u v s * slope 1 (logRatio u v) s)^2/3 -
      (slope 1 u s)^2/2 - (slope 1 v s)^2/2 := by
  obtain ⟨h₁,h₂⟩ := geo_diff hu hv hs ha hb
  rw [bulk,h₁,h₂,div_pow, mul_pow, mul_pow, geo, sq_sqrt (mul_pos ha hb).le]
  field_simp
  ring

theorem slope_continuous {T : ℝ} {g : ℝ → ℝ} (hT : 0 < T) (hg : ContDiffOn ℝ 2 g (seg T)) :
    ContinuousOn (slope T g) (seg T) :=
  (hg.derivWithin (uniqueDiffOn_Icc hT) (m := 1) (by norm_num)).continuousOn

namespace Common

variable (q : Quantile L f X) (r : Quantile R g Y)
  (c : Common (traceDensity f X) (traceDensity g Y) M ρ p Z)
include c

theorem skew_change :
    skewIntegral M ρ p =
      ∫ s, (geo (traceDensity f X) (traceDensity g Y) s *
        slope 1 (logRatio (traceDensity f X) (traceDensity g Y)) s)^2 ∂dx 1 := by
  unfold skewIntegral
  rw [c.quant.change (fun x => slope M p x ^ 2)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [c.quant.slope_change c.smooth _ hs,c.mean,c.ratio]

include q r

theorem endpoints :
    2*endpointSum M ρ - endpointSum L f - endpointSum R g =
      -endpointA (traceDensity f X) (traceDensity g Y) ∧
    2*inwardSum M ρ - inwardSum L f - inwardSum R g =
      -endpointD (traceDensity f X) (traceDensity g Y) := by
  have he (s : ℝ) (hs : s ∈ seg 1) := geo_endpoint q.trace_smooth r.trace_smooth
    hs (q.trace_pos s hs) (r.trace_pos s hs)
  obtain ⟨h₁,h₂⟩ := he 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨h₃,h₄⟩ := he 1 (right_mem_Icc.mpr zero_le_one)
  constructor
  · unfold endpointA endpointSum
    rw [← c.quant.trace_left,← c.quant.trace_right,← q.trace_left,← q.trace_right,
      ← r.trace_left,← r.trace_right,c.mean]
    linarith only [h₁,h₃]
  · rw [c.quant.inward,q.inward,r.inward,c.mean,endpointD]
    linarith only [h₂,h₄]

theorem bulk_integral :
    ∫ s, bulk (traceDensity f X) (traceDensity g Y) s ∂dx 1 =
      fisher M ρ + skewIntegral M ρ p / 3 - fisher L f / 2 - fisher R g / 2 := by
  let u := traceDensity f X
  let v := traceDensity g Y
  have hgeo : ContDiffOn ℝ 2 (geo u v) (seg 1) := c.mean ▸ c.quant.trace_smooth
  have hp : ContDiffOn ℝ 2 (logRatio u v) (seg 1) := by
    rw [← show p ∘ Z = logRatio u v from c.ratio]
    exact c.smooth.comp c.quant.X_smooth c.quant.forward.maps
  have i₁ : Integrable (fun s => slope 1 (geo u v) s^2) (dx 1) :=
    ((slope_continuous zero_lt_one hgeo).pow 2).integrableOn_Icc
  have i₂ : Integrable (fun s => (geo u v s * slope 1 (logRatio u v) s)^2) (dx 1) :=
    ((hgeo.continuousOn.mul (slope_continuous zero_lt_one hp)).pow 2).integrableOn_Icc
  have i₃ : Integrable (fun s => slope 1 u s^2) (dx 1) :=
    ((slope_continuous zero_lt_one q.trace_smooth).pow 2).integrableOn_Icc
  have i₄ : Integrable (fun s => slope 1 v s^2) (dx 1) :=
    ((slope_continuous zero_lt_one r.trace_smooth).pow 2).integrableOn_Icc
  have i₅ : Integrable (fun s => slope 1 (geo u v) s^2 +
      (geo u v s * slope 1 (logRatio u v) s)^2/3 - slope 1 u s^2/2) (dx 1) :=
    (i₁.add (i₂.div_const _)).sub (i₃.div_const _)
  rw [c.quant.fisher_eq,c.mean,c.skew_change,q.fisher_eq,r.fisher_eq,
    ← integral_div,← integral_div,← integral_div,
    ← integral_add i₁ (i₂.div_const _), ← integral_sub (i₁.fun_add (i₂.div_const _)) (i₃.div_const _),
    ← integral_sub i₅ (i₄.div_const _)]
  exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
    geo_bulk q.trace_smooth r.trace_smooth hs (q.trace_pos _ hs) (r.trace_pos _ hs)

theorem second :
    coefficientB (traceDensity f X) (traceDensity g Y) =
      2*C₁*inwardSum M ρ + fisher M ρ/16 + skewIntegral M ρ p/48 -
      (2*C₁*inwardSum L f + fisher L f/16)/2 - (2*C₁*inwardSum R g + fisher R g/16)/2 := by
  rw [coefficientB,c.bulk_integral q r]
  linear_combination -C₁*(c.endpoints q r).2

end Common
end SinkhornBoundary
