module

public import Formalization.SinkhornBoundary.Contraction

/-! ## Inverting the sum of the identity and a Markov kernel

For a kernel with a patch of overlap, the square of the affine map
`f ↦ (j + f - P f)/2` is a strict contraction on bounded continuous
functions. This gives a pointwise representative for the response.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BoundedContinuousFunction NNReal

namespace SinkhornBoundary.Overlap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {K : X → X → ℝ} (p : Overlap μ K)
  (mass : ∀ x, ∫ y, K x y ∂μ = 1)

def boundedField (f : X → ℝ) (hc : Continuous f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f,hc⟩ (B+B) fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hb x) (hb y))

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem fieldBound (f : X →ᵇ ℝ) (x : X) : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x

omit [OpensMeasurableSpace X] in
include p mass in
theorem markov_bound (f : X →ᵇ ℝ) (x : X) : |row μ K f x| ≤ ‖f‖ := by
  have he : (∫ y, K x y * ‖f‖ ∂μ) = ‖f‖ := by rw [integral_mul_const,mass,one_mul]
  apply le_trans _ he.le
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((p.int x).mul_const _)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (fieldBound _ _) (p.nonneg _ _)

def responseStep (j f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  boundedField (fun x => (j x + f x - row μ K f x)/2)
    (((j.continuous.add f.continuous).sub (p.cont _ f.continuous ⟨_,fieldBound f⟩)).div_const _)
    (B := (‖j‖ + ‖f‖ + ‖f‖)/2) (fun x => by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (fieldBound _ _) (fieldBound _ _)))
          (p.markov_bound mass f x))) (by norm_num))

def linearSlack (f g : X →ᵇ ℝ) (D : ℝ) (x : X) :=
  ∫ y in p.P x, D + (f y-g y) ∂μ

theorem linearSlack_int (f g : X →ᵇ ℝ) (D : ℝ) (x : X) :
    IntegrableOn (fun y => D + (f y-g y)) (p.P x) μ := by
  have hi (a : X →ᵇ ℝ) : IntegrableOn (fun y => a y) (p.P x) μ :=
    (integrableOn_const (p.finite x) : IntegrableOn (fun _ => ‖a‖) (p.P x) μ).mono'
      a.continuous.aestronglyMeasurable (.of_forall (fieldBound a))
  exact (integrableOn_const (p.finite x)).add ((hi f).sub (hi g))

theorem linearSlack_add (f g : X →ᵇ ℝ) (D : ℝ) (x : X) :
    p.linearSlack f g D x + p.linearSlack g f D x = p.m*(2*D) := by
  rw [linearSlack,linearSlack,← integral_add (p.linearSlack_int f g D x)
    (p.linearSlack_int g f D x)]
  simp_rw [show ∀ a b : ℝ, D+(a-b)+(D+(b-a)) = 2*D from fun _ _ => by ring,setIntegral_const,
    p.mass,smul_eq_mul]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem field_diff {f g : X →ᵇ ℝ} {D : ℝ} (hd : dist f g ≤ D) (x : X) : f x-g x ≤ D :=
  (le_abs_self _).trans (by rw [← Real.dist_eq]; exact
    (BoundedContinuousFunction.dist_coe_le_dist x).trans hd)

omit [OpensMeasurableSpace X] in
theorem linearSlack_nn {f g : X →ᵇ ℝ} {D : ℝ} (hd : dist f g ≤ D) (x : X) :
    0 ≤ p.linearSlack f g D x :=
  integral_nonneg fun y => by dsimp; linarith [field_diff ((dist_comm g f).trans_le hd) y]

variable (j : X →ᵇ ℝ) {f g : X →ᵇ ℝ} {D : ℝ}

theorem response_decrease (hd : dist f g ≤ D) (x z : X) (hz : z = x ∨ z ∈ p.P x) :
    (D - (f z-g z) + p.k * p.linearSlack f g D x)/2 ≤
      D - (p.responseStep mass j f z - p.responseStep mass j g z) := by
  have hi := (p.int z).mul_const D
  have hf := p.row_int f.continuous (fieldBound f) z
  have hg := p.row_int g.continuous (fieldBound g) z
  have h : p.k * p.linearSlack f g D x ≤ D + (row μ K f z - row μ K g z) := by
    have he : (∫ y, K z y * D ∂μ) = D := by rw [integral_mul_const,mass,one_mul]
    have hu : Integrable (fun y => K z y * f y - K z y * g y) μ := hf.sub hg
    rw [← show (∫ y, K z y * D ∂μ) + (row μ K f z - row μ K g z) =
      D + (row μ K f z - row μ K g z) by rw [he],row,row,← integral_sub hf hg,
      ← integral_add hi hu]
    have hn (y) : 0 ≤ D+(f y-g y) := by linarith [field_diff ((dist_comm g f).trans_le hd) y]
    apply p.lower_integral x (hi.fun_add hu) (p.linearSlack_int f g D x)
    · intro y
      linarith only [mul_nonneg (p.nonneg z y) (hn y)]
    · intro y hy
      linarith only [mul_le_mul_of_nonneg_right (p.lower x z hz y hy) (hn y)]
  change _ ≤ D - ((j z + f z - row μ K f z)/2 - (j z + g z - row μ K g z)/2)
  linarith only [h]

theorem response_dist (hd : dist f g ≤ D) :
    dist (p.responseStep mass j f) (p.responseStep mass j g) ≤ D := by
  have he {u v : X →ᵇ ℝ} (h : dist u v ≤ D) (x : X) :
      p.responseStep mass j u x - p.responseStep mass j v x ≤ D := by
    linarith only [p.response_decrease mass j h x x (.inl rfl),field_diff h x,
      mul_nonneg p.kpos.le (p.linearSlack_nn h x)]
  apply (BoundedContinuousFunction.dist_le (dist_nonneg.trans hd)).mpr
  intro x
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [he ((dist_comm g f).trans_le hd) x],he hd x⟩

theorem response_twice (hd : dist f g ≤ D) (x : X) :
    (p.responseStep mass j)^[2] f x - (p.responseStep mass j)^[2] g x ≤
      (1 - (p.k*p.m/2)^2)*D := by
  let F := p.responseStep mass j f
  let G := p.responseStep mass j g
  have h₁ : (p.k*p.linearSlack f g D x)/2 ≤ D - (F x-G x) := by
    unfold F G
    linarith only [p.response_decrease mass j hd x x (.inl rfl),field_diff hd x]
  have h₂ : p.m * (p.k*p.linearSlack g f D x/2) ≤ p.linearSlack F G D x := by
    rw [← p.mass x,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (integrableOn_const (p.finite x)) (p.linearSlack_int F G D x) (p.meas x)
    intro z hz
    have hd' := (dist_comm g f).trans_le hd
    unfold F G
    linarith only [p.response_decrease mass j hd' x z (.inr hz),field_diff hd' z]
  have h₃ := p.response_decrease mass j (p.response_dist mass j hd) x x (.inl rfl)
  have hk : p.k*p.m ≤ 1 := (p.mass_lower x).trans_eq (mass x)
  have h₄ := mul_le_mul_of_nonneg_left h₂ p.kpos.le
  have h₅ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg p.kpos.le (p.linearSlack_nn hd x))
  have h₆ := congrArg (fun a => p.k^2*p.m*a) (p.linearSlack_add f g D x)
  change p.responseStep mass j F x - p.responseStep mass j G x ≤ _
  dsimp only [F,G] at *
  linarith only [h₁,h₃,h₄,h₅,h₆,mul_nonneg (sq_nonneg (p.k*p.m)) (dist_nonneg.trans hd)]

theorem response_contracting :
    ∃ q : ℝ≥0, ContractingWith q (p.responseStep mass j)^[2] := by
  have ht : 0 < p.k*p.m := mul_pos p.kpos p.mpos
  let q := max 0 (1-(p.k*p.m/2)^2)
  have hq : 0 ≤ q := le_max_left _ _
  refine ⟨⟨q,hq⟩,NNReal.coe_lt_one.mp (show q < 1 from max_lt zero_lt_one
    (sub_lt_self _ (by positivity))),LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  apply (BoundedContinuousFunction.dist_le (mul_nonneg hq dist_nonneg)).mpr
  intro x
  have hb := mul_le_mul_of_nonneg_right (show 1-(p.k*p.m/2)^2 ≤ q from le_max_right _ _)
    (dist_nonneg (x := u) (y := v))
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [p.response_twice mass j (dist_comm v u).le x,hb],
    (p.response_twice mass j le_rfl x).trans hb⟩

end SinkhornBoundary.Overlap
