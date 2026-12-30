module

public import Formalization.NonAffineSinkhorn.Mesh
public import Formalization.NonAffineSinkhorn.Row

/-! Finite sums of exact zero-margin fluxes with a uniform relative
bound. The bound may depend on the finite approximation, but not on h. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Local NonAffineSinkhorn.Stream

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E}

namespace Stream

theorem scalar_flux {h a b c d u v q w R K δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hδ : 0 < δ) (hu : |u| ≤ K * exp R) (hw : -q+w ≤ 0-δ*R^2)
    {A : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A) (hd : |d| ≤ A) :
    let B := fun n : ℕ => K^n * exp ((n:ℝ)^2/(2*δ))
    |a*b*(wick v u * exp (-q)) + h*(a*d-c*b)*((v-2*u^2)*exp (-q)/4) -
      h^2*c*d*(u*exp (-q)/4)| ≤
      (A*A*(B 3 + 3*|v| * B 1 / 2) + (A*A+A*A)*((|v| * B 0 + 2*B 2)/4) +
        A*A*(B 1/4)) * exp (-w) := by
  intro B
  have hA := (abs_nonneg _).trans ha
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) (exp_pos _)
  have e (n : ℕ) : |u|^n * exp (-q) ≤ B n * exp (-w) := by
    have hz := gauss_envelope n hδ hu hw (show |(1:ℝ)| ≤ 1 by simp)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |u|^n*exp (-q+w)),
      one_mul, zero_add] at hz
    have he := hz.trans (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg R))))
    rw [exp_neg w, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_assoc, ← exp_add]
    exact he
  have e₀ := e 0
  have e₁ := e 1
  rw [pow_zero, one_mul] at e₀
  rw [pow_one] at e₁
  have ab {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) : |x*y| ≤ A*A :=
    (abs_mul x y).trans_le (mul_le_mul hx hy (abs_nonneg _) hA)
  have ec : |h*(a*d-c*b)| ≤ A*A+A*A := by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh').trans
      ((abs_sub _ _).trans (add_le_add (ab ha hd) (ab hc hb)))
  have ed : |h^2*c*d| ≤ A*A := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg h)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hh.le hh')).trans (ab hc hd)
  have e₂ : |wick v u * exp (-q)| ≤ (B 3 + 3*|v| * B 1/2) * exp (-w) := by
    rw [abs_mul, abs_of_pos (exp_pos _), wick]
    apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (exp_pos _).le).trans
    rw [abs_pow, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [e 3, mul_le_mul_of_nonneg_left e₁ (abs_nonneg v)]
  have e₃ : |(v-2*u^2)*exp (-q)/4| ≤ ((|v| * B 0 + 2*B 2)/4) * exp (-w) := by
    rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have ht := mul_le_mul_of_nonneg_right (abs_sub v (2*u^2)) (exp_pos (-q)).le
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    linarith only [ht, e 2, mul_le_mul_of_nonneg_left e₀ (abs_nonneg v)]
  have e₄ : |u*exp (-q)/4| ≤ B 1/4 * exp (-w) := by
    rw [abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [e₁]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul (a*b), abs_mul (h*_), abs_mul (h^2*c*d), add_mul, add_mul, mul_assoc (A*A),
    mul_assoc (A*A+A*A), mul_assoc (A*A) (B 1/4)]
  exact add_le_add (add_le_add (mul_le_mul (ab ha hb) e₂ (abs_nonneg _) (by positivity))
    (mul_le_mul ec e₃ (abs_nonneg _) (by positivity)))
      (mul_le_mul ed e₄ (abs_nonneg _) (by positivity))

end Stream

variable [MeasurableSpace E] [BorelSpace E]

structure Flow (s : Model E) (F : ℝ → E → E → ℝ) (G : E → E → ℝ) : Prop where
  cont : ∀ h : ℝ, 0 < h → Continuous (uncurry (F h))
  margins : ∀ h : ℝ, 0 < h → ∀ x ∈ s.U,
    (∫ y in s.U, F h x y) = 0 ∧ (∫ y in s.U, F h y x) = 0
  limit : ∀ x r, Tendsto (fun h : ℝ => F h x (x+h • r)) (𝓝[>] 0) (𝓝 (G x r))
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x ∈ s.U, ∀ r : E, x+h • r ∈ s.U →
    |F h x (x+h • r)| ≤ B * exp (-symCost id s.T (x,x+h • r)/h^2)

namespace Flow

theorem sum {F : ι → ℝ → E → E → ℝ} {G : ι → E → E → ℝ} (Z : Finset ι)
    (a : ι → ℝ) (hf : ∀ i ∈ Z, Flow s (F i) (G i)) :
    Flow s (fun h x y => ∑ i ∈ Z, a i * F i h x y) (fun x r => ∑ i ∈ Z, a i * G i x r) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h hh
    exact continuous_finsetSum _ fun i hi => continuous_const.mul ((hf i hi).cont h hh)
  · intro h hh x hx
    have hr (i) (hi : i ∈ Z) : IntegrableOn (fun y => a i * F i h x y) s.U :=
      (continuous_const.mul (((hf i hi).cont h hh).comp
        (continuous_const (y := x) |>.prodMk continuous_id)) : Continuous
        (fun y => a i * F i h x y)).continuousOn.integrableOn_compact s.compact
    have hc (i) (hi : i ∈ Z) : IntegrableOn (fun y => a i * F i h y x) s.U :=
      (continuous_const.mul (((hf i hi).cont h hh).comp
        (continuous_id.prodMk (continuous_const (y := x)))) : Continuous
        (fun y => a i * F i h y x)).continuousOn.integrableOn_compact s.compact
    rw [integral_finsetSum _ hr, integral_finsetSum _ hc]
    constructor
    · exact Finset.sum_eq_zero fun i hi => by
        rw [integral_const_mul, ((hf i hi).margins h hh x hx).1, mul_zero]
    · exact Finset.sum_eq_zero fun i hi => by
        rw [integral_const_mul, ((hf i hi).margins h hh x hx).2, mul_zero]
  · intro x r
    exact tendsto_finsetSum _ fun i hi => ((hf i hi).limit x r).const_mul (a i)
  · choose! B hb he using fun i hi => (hf i hi).bound
    refine ⟨∑ i ∈ Z, |a i| * B i,
      Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (hb i hi), ?_⟩
    intro h hh x hx r hy
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he i hi h hh _ hx r hy) (abs_nonneg _)

def single (M : Form E) (u : E) (η : E → ℝ) (h : ℝ) :=
  if h ≤ 1 then flux M u η (fun x => fderiv ℝ η x u) h else fun _ _ => 0

theorem atom {D : Set E} {η : E → ℝ} {M : Form E} {δ : ℝ}
    (u : E) (hη : ContDiff ℝ 1 η) (he : tsupport η ⊆ s.U ∩ D) (hδ : 0 < δ)
    (hs : ∀ x y, M x y = M y x)
    (hd : ∀ h : ℝ, 0 < h → ∀ x ∈ s.U ∩ D, ∀ r : E, x+h • r ∈ s.U ∩ D →
      -M r r + symCost id s.T (x,x+h • r)/h^2 ≤ 0-δ*‖r‖^2) :
    Flow s (single M u η) (fun x r => η x^2 * ψ₂ M u r) := by
  let η' := fun x => fderiv ℝ η x u
  have hk : HasCompactSupport η :=
    s.compact.of_isClosed_subset (isClosed_tsupport _) fun _ h => (he h).1
  have ha := cutoff_of_smooth u hη hk he
  have hb := cutoff_of_smooth u hη hk (show tsupport η ⊆ s.U from fun _ h => (he h).1)
  refine ⟨?_,?_,?_,?_⟩
  · intro h _
    unfold single
    split_ifs
    · have hc := ha.continuous
      have hc' : Continuous η' := ha.continuous'
      change Continuous (uncurry (flux M u η η' h))
      unfold uncurry flux disp ψ ψ₁ ψ₂ wick
      fun_prop
    exact continuous_const
  · intro h hh x _
    unfold single
    split_ifs
    · exact zero_margins hb hs hh.ne' _
    simp
  · intro x r
    apply (rescaled_limit ha M x r).congr'
    filter_upwards [(eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with h hh
    simp only [single, hh, ↓reduceIte]
  · obtain ⟨A,hA⟩ := s.compact.exists_bound_of_continuousOn ha.continuous.continuousOn
    obtain ⟨A',hA'⟩ := s.compact.exists_bound_of_continuousOn ha.continuous'.continuousOn
    let L := |A| + |A'|
    let B := fun n : ℕ => ‖M u‖^n * exp ((n:ℝ)^2/(2*δ))
    have hL : 0 ≤ L := by unfold L; positivity
    refine ⟨L*L*(B 3 + 3*|M u u| * B 1 / 2) + (L*L+L*L)*((|M u u| * B 0 + 2*B 2)/4) +
      L*L*(B 1/4), by unfold B; positivity, ?_⟩
    intro h hh x hx r hy
    have hl (z) (hz : z ∈ s.U) : |η z| ≤ L ∧ |η' z| ≤ L :=
      ⟨(hA z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
       (hA' z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
    have hu : |M u r| ≤ ‖M u‖ * exp ‖r‖ :=
      ((M u).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by linarith [add_one_le_exp ‖r‖]) (norm_nonneg _))
    unfold single
    split_ifs with h'
    · change |flux M u η η' h x (x+h • r)| ≤ _
      by_cases h₁ : x ∈ s.U ∩ D
      · by_cases h₂ : x+h • r ∈ s.U ∩ D
        · rw [flux, disp, add_sub_cancel_left, inv_smul_smul₀ hh.ne', neg_div]
          exact scalar_flux hh h' hδ hu (hd h hh _ h₁ r h₂)
            (hl _ hx).1 (hl _ hy).1 (hl _ hx).2 (hl _ hy).2
        have h₃ : η (x+h • r) = 0 ∧ η' (x+h • r) = 0 := ha.outside _ h₂
        simp only [flux, h₃.1, h₃.2, mul_zero, sub_zero, zero_mul, add_zero, abs_zero]
        unfold B
        positivity
      have h₃ : η x = 0 ∧ η' x = 0 := ha.outside _ h₁
      simp only [flux, h₃.1, h₃.2, mul_zero, sub_zero, zero_mul, add_zero, abs_zero]
      unfold B
      positivity
    rw [abs_zero]
    unfold B
    positivity

end Flow
end NonAffineSinkhorn
