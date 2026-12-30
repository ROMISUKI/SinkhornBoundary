module

public import Formalization.SinkhornBoundary.MetricTensor
public import Formalization.SinkhornBoundary.Profile
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! ## Normal marginal of the frozen Gaussian and the exact flat wall equation -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory Module
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : E}
  {A : E →L[ℝ] E} {s : ℝ}

def normalScale (A : E →L[ℝ] E) (n : E) := √⟪n,A.inverse n⟫

def frozenGaussian (A : E →L[ℝ] E) (r : E) :=
  gaussianFactor E * √(A.det) * exp (-⟪A r,r⟫)

def isotropic (r : E) := gaussianFactor E * exp (-‖r‖^2)

variable [FiniteDimensional ℝ E]

theorem PositiveMap.scale_pos (ha : PositiveMap A) (hn : n ≠ 0) : 0 < normalScale A n := by
  rw [normalScale,real_inner_comm]
  exact sqrt_pos.mpr (ha.inverse.pos _ hn)

variable [MeasurableSpace E] [BorelSpace E]

theorem isotropic_mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ∫ r : E, isotropic r = 1 := by
  have h := radial_mass zero_lt_one zero_lt_one (0:E)
  simp only [radial,dist_zero_left,div_one,one_pow,neg_mul,one_mul,radialMass] at h
  rw [show (finrank ℝ E:ℝ)/2 = 1/2*(finrank ℝ E:ℝ) by ring,
    rpow_mul_natCast pi_pos.le,← sqrt_eq_rpow] at h
  unfold isotropic gaussianFactor
  rw [integral_const_mul,h,inv_mul_cancel₀ (by positivity)]

theorem normal_split (hn : ‖n‖ = 1) (F : E → ℝ) :
    (∫ r, F r) =
      ∫ z : ℝ × (ℝ ∙ n)ᗮ, F (z.1 • n + (z.2:E)) ∂volume.prod volume := by
  let K := ℝ ∙ n
  let e : ℝ ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.toSpanUnitSingleton n hn
  let g := Prod.map e (id : Kᗮ → Kᗮ)
  have hg : MeasurePreserving g (volume.prod volume) (volume.prod volume) :=
    e.measurePreserving.prod (MeasurePreserving.id _)
  have hge : MeasurableEmbedding g :=
    e.toMeasurableEquiv.measurableEmbedding.prodMap MeasurableEmbedding.id
  let W := WithLp 2 (K × Kᗮ)
  let a := K.orthogonalDecomposition.symm
  have ha := a.measurePreserving.integral_comp a.toMeasurableEquiv.measurableEmbedding F
  have hb := (WithLp.volume_preserving_toLp K Kᗮ).integral_comp
    (MeasurableEquiv.toLp 2 (K × Kᗮ)).measurableEmbedding (fun w : W => F (a w))
  have hc := hg.integral_comp hge (fun z => F (a (WithLp.toLp 2 z)))
  exact ha.symm.trans (hb.symm.trans hc.symm)

theorem normal_marginal (hn : ‖n‖ = 1) (F : ℝ → ℝ) :
    (∫ r : E, isotropic r * F ⟪n,r⟫) = ∫ t, G t*F t := by
  let K := (ℝ ∙ n)ᗮ
  let C := fun r : K => gaussianFactor E * √π * exp (-‖r‖^2)
  have aux (f : ℝ → ℝ) : (∫ r : E, isotropic r*f ⟪n,r⟫) =
      (∫ t, G t*f t)*(∫ r, C r) := by
    rw [normal_split hn,← integral_prod_mul (fun t => G t*f t) C]
    apply integral_congr_ae
    filter_upwards with z
    have he : ⟪n,(z.2:E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2.property
    have ht : ⟪n,z.1 • n + (z.2:E)⟫ = z.1 := by
      rw [inner_add_right,real_inner_smul_right,he,real_inner_self_eq_norm_sq,hn]
      ring
    have hw : ‖z.1 • n + (z.2:E)‖^2 = z.1^2 + ‖z.2‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_left,he,norm_smul,hn,Real.norm_eq_abs,mul_one,sq_abs]
      simp
    rw [ht,isotropic,hw,neg_add,exp_add,G]
    unfold C
    field_simp
  have h := aux (fun _ => 1)
  simp only [mul_one,isotropic_mass,G_mass,one_mul] at h
  rw [aux F,← h,mul_one]

namespace PositiveMap

variable (p : PositiveMap A)
include p

theorem frozen_change (F : E → ℝ) :
    (∫ r, frozenGaussian (A.comp A) r * F (A r)) = ∫ z, isotropic z * F z := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => A.hasFDerivAt.hasFDerivWithinAt (x := x)) p.injective.injOn
    (fun z => isotropic z * F z)
  rw [image_univ,p.invertible.surjective.range_eq,setIntegral_univ,setIntegral_univ] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with r
  rw [frozenGaussian,p.square_form,p.square_det,abs_of_pos p.det_pos,smul_eq_mul,isotropic]
  ring

theorem frozen_mass : ∫ r, frozenGaussian A r = 1 := by
  obtain ⟨R,hR,rfl⟩ := p.root
  simpa only [mul_one,isotropic_mass] using hR.frozen_change (fun _ => 1)

theorem projection (hn : n ≠ 0) (F : ℝ → ℝ) :
    (∫ r, frozenGaussian A r * F ⟪n,r⟫) = ∫ t, G t * F (normalScale A n * t) := by
  obtain ⟨R,hR,rfl⟩ := p.root
  let σ := normalScale (R.comp R) n
  let u := σ⁻¹ • R.inverse n
  have hσ : 0 < σ := p.scale_pos hn
  have hs : σ = ‖R.inverse n‖ := by
    unfold σ
    rw [normalScale,hR.inverse_length,sqrt_sq (norm_nonneg _)]
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),
      ← hs,inv_mul_cancel₀ hσ.ne']
  have he (r : E) : σ * ⟪u,R r⟫ = ⟪n,r⟫ := by
    unfold u
    rw [real_inner_smul_left,mul_inv_cancel_left₀ hσ.ne',← hR.inner,
      hR.invertible.self_apply_inverse]
  calc
    _ = ∫ r, frozenGaussian (R.comp R) r * F (σ * ⟪u,R r⟫) := by simp_rw [he]
    _ = ∫ r, isotropic r * F (σ * ⟪u,r⟫) := hR.frozen_change (fun z => F (σ * ⟪u,z⟫))
    _ = _ := normal_marginal hu (fun t => F (σ*t))

theorem flat_wall (hn : n ≠ 0) (hs : 0 ≤ s) {m : ℝ → ℝ} (hm : IsProfile m) :
    m (s / normalScale A n) *
      (∫ r in {r : E | ⟪n,r⟫ ≤ s}, frozenGaussian A r *
        m ((s-⟪n,r⟫) / normalScale A n)) = 1 := by
  let σ := normalScale A n
  have hσ : 0 < σ := p.scale_pos hn
  let F := (Iic s).indicator (fun t => m ((s-t)/σ))
  have he : (∫ r in {r : E | ⟪n,r⟫ ≤ s}, frozenGaussian A r * m ((s-⟪n,r⟫)/σ)) =
      ∫ t, G t * F (σ*t) := by
    refine Eq.trans ?_ (p.projection hn F)
    rw [← integral_indicator (measurableSet_le (by fun_prop) measurable_const)]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : ⟪n,r⟫ ≤ s <;> simp [indicator,F,hr]
  have ht : (∫ t, G t*F (σ*t)) = ∫ y in Ici 0, G (s/σ-y)*m y := by
    rw [← integral_sub_left_eq_self (fun t => G t*F (σ*t)) volume (s/σ),
      ← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with y
    have h : σ*(s/σ-y) = s-σ*y := by field_simp
    by_cases hy : 0 ≤ y
    · have hle : σ*(s/σ-y) ≤ s := h.trans_le (sub_le_self _ (mul_nonneg hσ.le hy))
      rw [indicator_of_mem (show y ∈ Ici 0 from hy),show F (σ*(s/σ-y)) = m y by
        unfold F
        rw [indicator_of_mem (show σ*(s/σ-y) ∈ Iic s from hle),h,
          sub_sub_cancel,mul_div_cancel_left₀ _ hσ.ne']]
    · have hgt : s < σ*(s/σ-y) := by
        rw [h]; linarith only [mul_neg_of_pos_of_neg hσ (lt_of_not_ge hy)]
      simp [F,indicator,hy,hgt.not_ge]
  rw [he,ht]
  exact hm.eq _ (div_nonneg hs hσ.le)

end PositiveMap
end SinkhornBoundary
