module

public import Formalization.SinkhornBoundary.CubicCost

/-! ## The order h² loss in the rescaled cost under symmetrization -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Metric Module Filter Asymptotics
open scoped Topology

namespace SinkhornBoundary

def gaussianFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ((√π)^finrank ℝ E)⁻¹
def gaussianShift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) :=
  (finrank ℝ E:ℝ) * log (h*√π)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h c L B A : ℝ}
  {U : Set E} {D : closure U × closure U → ℝ}

theorem gaussianFactor_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    0 < gaussianFactor E := by unfold gaussianFactor; positivity

theorem shift_exp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hh : 0 < h) :
    exp (-gaussianShift E h) = gaussianFactor E/h^finrank ℝ E := by
  rw [gaussianShift,← log_pow,exp_neg,exp_log (by positivity),mul_pow,gaussianFactor]
  ring

def symmetricKernel (D : closure U × closure U → ℝ) (h : ℝ) :=
  gibbs (symmetrize D) (h^2) (gaussianShift E h)

namespace CubicCost

variable (d : CubicCost D c L B)
include d

theorem gaussian (hh : 0 < h) :
    GaussianBounds U (min c (gaussianFactor E)) (max L (gaussianFactor E)) h
      (symmetricKernel D h) := by
  have ha := gaussianFactor_pos E
  have hc := d.cpos
  have he (x y : closure U) : symmetricKernel D h x y =
      gaussianFactor E * (exp (-symmetrize D (x,y)/h^2) / h^finrank ℝ E) := by
    rw [symmetricKernel,gibbs,sub_eq_add_neg,exp_add,shift_exp E hh]
    ring
  refine ⟨gibbs_cont (symm_cont d.cont) _ _,fun x y => ?_,fun x y => ?_⟩
  · rw [he,radial,div_pow,← mul_div_assoc (-(max L (gaussianFactor E)))]
    apply mul_le_mul (min_le_right _ _) _ (by positivity) ha.le
    apply div_le_div_of_nonneg_right (exp_le_exp.mpr _) (by positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    rw [neg_mul]
    exact neg_le_neg ((d.sym_bounds x y).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · rw [he,radial,div_pow,← mul_div_assoc (-(min c (gaussianFactor E)))]
    apply mul_le_mul (le_max_right _ _) _ (by positivity) (ha.le.trans (le_max_right _ _))
    apply div_le_div_of_nonneg_right (exp_le_exp.mpr _) (by positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    rw [neg_mul]
    exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (d.sym_bounds x y).1)

theorem sym_pair (hh : 0 < h) {a : closure U → ℝ} (ha : ∀ x, 0 < a x)
    (hu : ∀ x, a x ≤ A) (z : closure U × closure U) :
    let F := CompactKernel.pair (gibbs D (h^2) (gaussianShift E h)) a
    (F z + F z.swap)/2 ≤ CompactKernel.pair (symmetricKernel D h) a z +
      (A^2*B^2*(6/c)^3*gaussianFactor E)*h^2 * radial (c/2) h (z.1:E) z.2 := by
  have ht := d.kernel_error hh (gaussianShift E h) z.1 z.2
  rw [shift_exp E hh] at ht
  have h₁ : a z.1*a z.2 ≤ A^2 := by
    rw [sq]
    exact mul_le_mul (hu z.1) (hu z.2) (ha z.2).le ((ha z.1).le.trans (hu z.1))
  have hc := d.cpos
  have hw := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ B^2*h^2*(6/c)^3 *
    (exp (-(c/2)*(dist z.1 z.2/h)^2)*(gaussianFactor E/h^finrank ℝ E)) by
      have := gaussianFactor_pos E; positivity)
  dsimp only [CompactKernel.pair,Prod.fst_swap,Prod.snd_swap,symmetricKernel,radial]
  rw [show dist (z.1:E) (z.2:E) = dist z.1 z.2 from rfl]
  simp only [div_eq_mul_inv] at ht hw ⊢
  linarith only [hw,mul_le_mul_of_nonneg_left ht (mul_pos (ha z.1) (ha z.2)).le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ a : closure U → ℝ}

theorem mass_bound (hk : IsCompact (closure U))
    (p : Density (domainVolume U) univ ρ) (hh : 0 < h)
    (ha : Scales (domainVolume U) (symmetricKernel D h) ρ a) (hu : ∀ x, a x ≤ A) :
    let μ := domainVolume U
    (∫ z, CompactKernel.pair (gibbs D (h^2) (gaussianShift E h)) a z ∂μ.prod μ) ≤
      1 + (A^2*B^2*(6/c)^3*gaussianFactor E * (μ.real univ * radialMass E (c/2))) * h^2 := by
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  let μ := domainVolume U
  let F := CompactKernel.pair (gibbs D (h^2) (gaussianShift E h)) a
  let G := CompactKernel.pair (symmetricKernel D h) a
  let J := fun z : closure U × closure U => radial (c/2) h (z.1:E) z.2
  let W := (A^2*B^2*(6/c)^3*gaussianFactor E)*h^2
  have hf : Integrable F (μ.prod μ) := compact_int (pair_continuous d.cont ha.cont _ _)
  have hs : Integrable (fun z => F z.swap) (μ.prod μ) := hf.swap
  have hg : Integrable G (μ.prod μ) := compact_int (pair_continuous (symm_cont d.cont) ha.cont _ _)
  have hj : Integrable J (μ.prod μ) := compact_int (by unfold J radial; fun_prop)
  have hmass : ∫ z, G z ∂μ.prod μ = 1 := by
    rw [integral_prod _ hg,← p.mass,setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G,CompactKernel.pair,integral_const_mul]
    exact ha.eq x
  have hrad : ∫ z, J z ∂μ.prod μ ≤ μ.real univ * radialMass E (c/2) := by
    rw [integral_prod _ hj,← smul_eq_mul,← integral_const]
    exact integral_mono hj.integral_prod_left (integrable_const _) fun x =>
      radial_row U (half_pos d.cpos) hh x
  have hpair : (∫ z, (F z+F z.swap)/2 ∂μ.prod μ) ≤ ∫ z, G z+W*J z ∂μ.prod μ :=
    integral_mono ((hf.fun_add hs).div_const _) (hg.fun_add (hj.const_mul _))
      (fun z => d.sym_pair hh ha.pos hu z)
  rw [integral_div,integral_add hf hs,integral_prod_swap F,integral_add hg (hj.const_mul _),
    integral_const_mul,hmass] at hpair
  have hw : 0 ≤ W := by
    have := d.cpos
    have := gaussianFactor_pos E
    unfold W
    positivity
  have h' := mul_le_mul_of_nonneg_left hrad hw
  unfold W at hpair h'
  change (∫ z, F z ∂μ.prod μ) ≤ 1+(A^2*B^2*(6/c)^3*gaussianFactor E *
    (μ.real univ * radialMass E (c/2))) * h^2
  linarith only [hpair,h']

theorem estimate (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : RegularBoundary U) (p : Density (domainVolume U) univ ρ) :
    let ν := law (domainVolume U) univ ρ
    ∃ C ≥ 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      0 ≤ (transportCost (h^2) (symmetrize D) ν ν).toReal/h^2 -
        (transportCost (h^2) D ν ν).toReal/h^2 ∧
      (transportCost (h^2) (symmetrize D) ν ν).toReal/h^2 -
        (transportCost (h^2) D ν ν).toReal/h^2 ≤ C*h^2 := by
  have hk := hb.isCompact_closure
  let := domain_finite hk
  let := isCompact_iff_compactSpace.mp hk
  have hc := d.cpos
  have hp := gaussianFactor_pos E
  obtain ⟨r,hr,_,_,A,_,hu⟩ := domain_scaling ho hb hn hd (lt_min hc hp)
    (hp.trans_le (le_max_right L _)) (continuousOn_univ.mp p.cont) (fun x => p.pos _ (mem_univ x))
  have hm := radial_mass_pos E (half_pos hc)
  have hn' : 0 ≤ (domainVolume U).real univ := measureReal_nonneg
  refine ⟨A^2*B^2*(6/c)^3*gaussianFactor E *
    ((domainVolume U).real univ * radialMass E (c/2)),by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr] with h hh
  obtain ⟨a,ha,hbox,_⟩ := hu h hh.1 hh.2 _ (d.gaussian hh.1)
  obtain ⟨ht,he⟩ := p.symmetric_test (sq_pos_of_pos hh.1) d.cont d.nonneg ha
  have hl := p.dual_lower (sq_pos_of_pos hh.1) d.cont d.nonneg ha.cont ha.pos (gaussianShift E h)
  have hmass := d.mass_bound hk p hh.1 ha (fun x => (hbox x).2)
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right ht (sq_nonneg _)),?_⟩
  rw [he]
  linarith only [hl,hmass]

end CubicCost
end SinkhornBoundary
