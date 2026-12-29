module

public import Formalization.NonAffineSinkhorn.RowTrace

/-! Exact evaluation of the entire half-line integral for one ray. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Module SinkhornBoundary
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Cone
open Slice

/-- `a,b` are the first two Taylor coefficients of depth, `f,j` those
of the weighted ray Jacobian, `H` the tangential trace of the second
fundamental form and `q` the normal-normal entry of its half extension. -/
def wall (a b f j H q : ℝ) :=
  2*C₁*(j/a^2 - 2*f*b/a^3) + f/a*(H/8 + 4*C₁*q)

theorem wall_integral {a : ℝ} (ha : 0 < a) (b f j H q : ℝ) {V : ℝ → ℝ}
    (hi : Integrable V ν) (he : (∫ s, V s ∂ν) = H/8 + 4*C₁*q) :
    (∫ t, 2*(j*t)*log (profile (a*t)) + 2*f*(b*t^2 * -flux profile (a*t)) +
      f*V (a*t) ∂ν) = wall a b f j H q := by
  let A := fun s => s*log (profile s)
  let B := fun s => s^2 * flux profile s
  let R := fun s => 2*j/a * A s - 2*f*b/a^2 * B s + f*V s
  have hA : Integrable A ν := by
    simpa [A,ν,ray,IntegrableOn] using isProfile_profile.log_moment_integrable 1
  have hB : Integrable B ν := flux_moment isProfile_profile 2
  have hC : (∫ t, A t ∂ν) = C₁ := by simp [A,ν,ray,C₁,logMoment]
  have hd : (∫ s, R s ∂ν)/a = wall a b f j H q := by
    have h₁ := hA.const_mul (2*j/a)
    have h₂ := hB.const_mul (2*f*b/a^2)
    unfold R
    erw [integral_add (h₁.sub h₂) (hi.const_mul f),integral_sub h₁ h₂,integral_const_mul,
      integral_const_mul,integral_const_mul,hC,show (∫ t, B t ∂ν) = 2*C₁ from flux_second,he]
    unfold wall
    field_simp
  rw [← hd,ray_scale R ha]
  apply integral_congr_ae
  filter_upwards with t
  unfold R A B
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem evaluate {a : ℝ} (ha : 0 < a) (b f j : ℝ) {n : E} (hn : ‖n‖ = 1)
    (D : Quad E) (L : E →ₗ[ℝ] ℝ) (hl : L n = 2*D n n) :
    (∫ t, 2*(j*t)*log (profile (a*t)) + 2*f*(b*t^2 * -flux profile (a*t)) +
      f*Approach.variation profile n (a*t) (polynomial n D L (a*t)) ∂ν) =
      wall a b f j (2*tangentTrace n D) (D n n) := by
  obtain ⟨hi,he⟩ := variation_moment hn D L hl
  apply wall_integral ha b f j _ _ hi
  rw [he]
  ring

end NonAffineSinkhorn.Cone
