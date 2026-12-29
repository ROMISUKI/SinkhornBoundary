module

public import Formalization.NonAffineSinkhorn.Reduction

/-! Centre the full squared-distance infimum and isolate the mass,
Dirichlet and cubic contributions. Finite-scale estimates only. -/
@[expose] public noncomputable section
open MeasureTheory Real Function
open scoped RealInnerProductSpace

namespace NonAffineSinkhorn

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]

def ent (μ : Measure X) (f : X → ℝ) := ∫ x, log (f x) ∂μ

theorem ent_weighted {μ : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hp : ∀ x, 0 ≤ f x) : ent (weighted μ f) f = ∫ x, f x * log (f x) ∂μ :=
  weighted_integral hf hp _

def centered (μ : Measure X) (ν : Measure Y) (p : X → E) (q : Y → E)
    (f : X → ℝ) (g : Y → ℝ) (ε κ : ℝ) :=
  (cost μ ν (sqCost p q) ε - transport μ ν (sqCost p q)) / ε + κ +
    (ent μ f + ent ν g) / 2

def amplitude (f g v : X → ℝ) (κ : ℝ) (x : X) :=
  log (v x) - (log (f x) + log (g x))/4 - κ/2

def massDefect (μ : Measure X) (P : X × X → ℝ) (w : X → ℝ) :=
  1 - ∫ z, P z * w z.1 / w z.2 ∂μ.prod μ

def gradEnergy (μ : Measure X) (P : X × X → ℝ) (w : X → ℝ) :=
  (∫ z, P z * (w z.1 - w z.2)^2 / (w z.1 * w z.2) ∂μ.prod μ) / 2

def quadraticValue (μ : Measure X) (P V : X × X → ℝ) (w v : X → ℝ) :=
  2 * ent μ v + massDefect μ P w + gradEnergy μ P w -
    (∫ z, P z * V z ^ 2 ∂μ.prod μ) / 2

def expError (μ : Measure X) (P V : X × X → ℝ) :=
  ∫ z, P z * (4 * |V z|^3 * (1 + exp (-V z))) ∂μ.prod μ

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P V J : X × X → ℝ} {v w : X → ℝ} {p t : X → E}

theorem self_transport (μ : Measure X) [IsProbabilityMeasure μ] (hp : Continuous p) :
    transport μ μ (sqCost p p) = 0 := by
  simpa using transport_cert (μ := μ) (c := sqCost p p) (l := fun _ => 0) (r := fun _ => 0)
    (by unfold sqCost; fun_prop) continuous_const continuous_const
    (fun z => by rw [zero_add]; exact sq_nonneg _) (fun x => by simp [sqCost])

theorem centered_subtraction (hp : Continuous p) (ht : Continuous t) (f g : X → ℝ)
    {ε : ℝ} (hε : 0 < ε) (κ : ℝ) :
    sinkhorn μ μ p t ε - transport μ μ (sqCost p t) =
      ε * (centered μ μ p t f g ε κ - centered μ μ p p f f ε κ / 2 -
        centered μ μ t t g g ε κ / 2) := by
  unfold sinkhorn centered
  rw [self_transport μ hp, self_transport μ ht]
  field_simp
  ring

omit [SecondCountableTopology X] in
theorem amplitude_ent {f g : X → ℝ} (hf : Continuous (fun x => log (f x)))
    (hg : Continuous (fun x => log (g x))) (hv : Continuous (fun x => log (v x)))
    (κ : ℝ) :
    2 * (∫ x, amplitude f g v κ x ∂μ) + κ + (ent μ f + ent μ g)/2 = 2 * ent μ v := by
  have i := compact_int (μ := μ) hf
  have j := compact_int (μ := μ) hg
  have k := compact_int (μ := μ) hv
  unfold amplitude ent
  erw [integral_sub (k.sub ((i.add j).div_const 4)) (integrable_const _),
    integral_sub k ((i.add j).div_const 4), integral_div, integral_add i j, integral_const,
    probReal_univ, one_smul]
  ring

theorem symmetric_mass (hP : Continuous P) (hs : ∀ z, P z.swap = P z)
    (hw : Continuous w) (hp : ∀ x, 0 < w x) :
    1 - (∫ z, P z ∂μ.prod μ) = massDefect μ P w + gradEnergy μ P w := by
  let A := fun z : X × X => P z * w z.1 / w z.2
  have ha : Continuous A := (hP.mul (hw.comp continuous_fst)).div
    (hw.comp continuous_snd) fun z => (hp _).ne'
  have i := compact_int (μ := μ.prod μ) ha
  have j := compact_int (μ := μ.prod μ) (ha.comp continuous_swap)
  have k := (compact_int (μ := μ.prod μ) hP).const_mul 2
  have e (z : X × X) : P z * (w z.1 - w z.2)^2 / (w z.1 * w z.2) =
      A z + A z.swap - 2 * P z := by
    simp only [A, hs, Prod.fst_swap, Prod.snd_swap]
    have h₁ := hp z.1
    have h₂ := hp z.2
    field_simp
    ring
  unfold massDefect gradEnergy
  simp_rw [e]
  erw [integral_sub (i.add j) k, integral_add i j, integral_prod_swap A, integral_const_mul]
  unfold A
  ring

theorem tilt_mass (hP : Continuous P) (hp : ∀ z, 0 < P z) (hs : ∀ z, P z.swap = P z)
    (hV : Continuous V) (ha : ∀ z, V z.swap = -V z) :
    |(∫ z, P z * exp (-V z) ∂μ.prod μ) - (∫ z, P z ∂μ.prod μ) -
      (∫ z, P z * V z ^ 2 ∂μ.prod μ) / 2| ≤ expError μ P V := by
  let R := fun z => P z * exp (-V z) - P z + P z * V z - (P z * V z ^ 2) / 2
  have i := compact_int (μ := μ.prod μ) (hP.mul hV.neg.rexp)
  have j := compact_int (μ := μ.prod μ) hP
  have k := compact_int (μ := μ.prod μ) (hP.mul hV)
  have l := (compact_int (μ := μ.prod μ) (hP.mul (hV.pow 2))).div_const 2
  have hz : (∫ z, P z * V z ∂μ.prod μ) = 0 := by
    have e := integral_prod_swap (μ := μ) (ν := μ) (fun z => P z * V z)
    simp_rw [hs, ha, mul_neg, integral_neg] at e
    linarith
  have bound : |∫ z, R z ∂μ.prod μ| ≤ expError μ P V := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm R).trans
    apply integral_mono (compact_int (by unfold R; fun_prop)) (compact_int (by fun_prop))
    intro z
    have h := exp_cubic (-V z)
    rw [abs_neg] at h
    dsimp only
    rw [Real.norm_eq_abs, show R z = P z * (exp (-V z) - 1 - -V z - (-V z)^2/2)
      by unfold R; ring, abs_mul, abs_of_pos (hp z)]
    exact mul_le_mul_of_nonneg_left h (hp z).le
  unfold R at bound
  erw [integral_sub ((i.sub j).add k) l, integral_add (i.sub j) k,
    integral_sub i j, hz, add_zero, integral_div] at bound
  exact bound

def mismatch (μ : Measure X) (P J V : X × X → ℝ) :=
  ∫ z, P z * (J z / P z + V z)^2 ∂μ.prod μ

def errorBudget (μ : Measure X) (P J V : X × X → ℝ) (D δ : ℝ) :=
  3*D * (∫ x, residual μ P x ^ 2 ∂μ) + mismatch μ P J V +
    4*δ^3 * (∫ z, P z ∂μ.prod μ) + 2 * expError μ P V

variable {k : X → X → ℝ} {D δ : ℝ}

def domination (μ : Measure X) (k : X → X → ℝ) (P : X × X → ℝ) (D : ℝ) :=
  ∀ x y, k x y + k y x + Repair.mix μ k (fun _ => 1) x y ≤ D * P (x,y)

omit [SecondCountableTopology X] in
theorem variation_small (hk : Repair.Average μ k) (hP : Continuous P) (hp : ∀ z, 0 < P z)
    (hd : domination μ k P D) {A B : ℝ} (hA : 0 ≤ A)
    (he : ∀ x, |residual μ P x| ≤ A) (hj : ∀ z, |J z| ≤ B * P z) (z : X × X) :
    |variation μ k P J z| ≤ A*D + B := by
  rw [variation, abs_div, abs_of_pos (hp z), div_le_iff₀ (hp z), add_mul, mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add ((hk.uniform_bound (residual_cont μ hP) he _ _).trans
    (mul_le_mul_of_nonneg_left (hd z.1 z.2) hA)) (hj z))

theorem gap_budget (hk : Repair.Average μ k) (hP : Continuous P) (hp : ∀ z, 0 < P z)
    (hV : Continuous V) (hJ : Continuous J) (hD : 0 < D) (hd : domination μ k P D)
    (hb : ∀ z, |variation μ k P J z| ≤ δ) :
    (∫ z, P z * gapBound (variation μ k P J z) (V z) ∂μ.prod μ) + expError μ P V ≤
      errorBudget μ P J V D δ := by
  let R := uncurry (Repair.fixRow μ k (residual μ P))
  have hr : Continuous R := hk.cont_fix (residual_cont μ hP)
  have hv := variation_cont hk hP hp hJ
  have hq : Continuous (fun z => J z / P z) := hJ.div hP fun z => (hp z).ne'
  have i := compact_int (μ := μ.prod μ) ((hr.pow 2).div hP fun z => (hp z).ne')
  have j := compact_int (μ := μ.prod μ) (hP.mul ((hq.add hV).pow 2))
  have l := (compact_int (μ := μ.prod μ) hP).const_mul (4*δ^3)
  have m : Integrable (fun z => P z * (4*|V z|^3 * (1+exp (-V z)))) (μ.prod μ) :=
    compact_int (by fun_prop)
  have e : (∫ z, P z * gapBound (variation μ k P J z) (V z) ∂μ.prod μ) ≤
      ∫ z, R z^2/P z + P z*(J z/P z + V z)^2 + 4*δ^3 * P z +
        P z*(4*|V z|^3*(1+exp (-V z))) ∂μ.prod μ := by
    apply integral_mono (compact_int (by unfold gapBound; fun_prop)) (((i.add j).add l).add m)
    intro z
    have H := (hp z).le
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb z) 3) H
    have h₂ : P z * (variation μ k P J z + V z)^2 / 2 ≤
        R z^2 / P z + P z * (J z/P z + V z)^2 := by
      change P z * ((R z + J z)/P z + V z)^2 / 2 ≤ _
      have h₀ := hp z
      field_simp
      linarith only [sq_nonneg (R z - J z - P z * V z)]
    unfold gapBound
    simp only [Pi.add_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    linarith only [h₁, h₂]
  erw [integral_add ((i.add j).add l) m, integral_add (i.add j) l, integral_add i j,
    integral_const_mul] at e
  have er : (∫ z, R z^2 / P z ∂μ.prod μ) ≤ 3*D * (∫ x, residual μ P x ^ 2 ∂μ) :=
    hk.energy (P := curry P) (residual_cont μ hP) hP (fun _ _ => hp _) hD hd
  unfold errorBudget mismatch expError
  simp only [Pi.add_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply] at e
  linarith only [e, er]

variable [InnerProductSpace ℝ E]

def trialP (p t : X → E) (f g v : X → ℝ) (ε κ : ℝ) (z : X × X) :=
  exp (logSym p t (amplitude f g v κ) ε z)

/-- All quantities on the right are integrals of explicit kernels. The
choice `w=(fg)^(1/4)` gives the mass in the Hessian volume coordinates. -/
theorem centered_bound {φ j f g : X → ℝ} {ε κ : ℝ}
    (hp : Continuous p) (ht : Continuous t) (hφ : Continuous φ)
    (hs : ∀ x y, φ y + ⟪p x - p y,t y⟫ ≤ φ x) (hj : Continuous j)
    (hf : Continuous (fun x => log (f x))) (hg : Continuous (fun x => log (g x)))
    (hv : Continuous (fun x => log (v x))) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    (hε : 0 < ε) (hk : Repair.Average μ k) (hD : 0 < D)
    (hd : domination μ k (trialP p t f g v ε κ) D)
    (hJ : Continuous J) (hr : ∀ x, (∫ y, J (x,y) ∂μ) = 0)
    (hc : ∀ x, (∫ y, J (y,x) ∂μ) = 0)
    (hb : ∀ z, |variation μ k (trialP p t f g v ε κ) J z| ≤ δ) (hδ : δ ≤ 1/2) :
    let P := trialP p t f g v ε κ
    let V := tilt p t φ j ε
    |centered μ μ p t f g ε κ - quadraticValue μ P V w v| ≤ errorBudget μ P J V D δ := by
  intro P V
  have ha : Continuous (amplitude f g v κ) :=
    (hv.sub ((hf.add hg).div_const 4)).sub continuous_const
  have hP : Continuous P := by
    unfold P trialP logSym symCost
    fun_prop
  have hpos (z) : 0 < P z := exp_pos _
  have hsym (z : X × X) : P z.swap = P z := by
    simp only [P, trialP, logSym, symCost, Prod.fst_swap, Prod.snd_swap,
      inner_sub_right, inner_sub_left]
    congr 1
    ring
  have hV : Continuous V := by unfold V tilt bregman symCost; fun_prop
  let L := 2 * (∫ x, amplitude f g v κ x ∂μ) + 1 -
    ∫ z, P z * exp (-V z) ∂μ.prod μ
  let F := cost μ μ (sqCost p t) ε - transport μ μ (sqCost p t)
  let G := ∫ z, P z * gapBound (variation μ k P J z) (V z) ∂μ.prod μ
  have h : 0 ≤ F - ε * L ∧ F - ε * L ≤ ε * G := by
    have b := graph_cost_bound (MeasurableEquiv.refl X) Measure.map_id t rfl hp ht hφ hs ha hj
      hε hk hJ hr hc (fun z => (hb z).trans hδ)
    dsimp only at b
    simp_rw [sub_eq_add_neg (logSym _ _ _ _ _) (tilt _ _ _ _ _ _), exp_add] at b
    exact b
  have h₁ : L ≤ F / ε := (le_div_iff₀ hε).mpr (by linarith [h.1])
  have h₂ : F / ε ≤ L + G := (div_le_iff₀ hε).mpr (by linarith [h.2])
  have h₃ : G + expError μ P V ≤ errorBudget μ P J V D δ := gap_budget hk hP hpos hV hJ hD hd hb
  have h₄ := abs_le.mp (tilt_mass (μ := μ) hP hpos hsym hV (tilt_skew p t φ j ε))
  have h₅ := symmetric_mass (μ := μ) hP hsym hw hw'
  have h₆ := amplitude_ent (μ := μ) hf hg hv κ
  have h₇ : 0 ≤ G := by
    apply nonneg_of_mul_nonneg_right (h.1.trans h.2) hε
  unfold centered quadraticValue
  unfold F L at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄.1,h₄.2,h₅,h₆,h₇]

end NonAffineSinkhorn
