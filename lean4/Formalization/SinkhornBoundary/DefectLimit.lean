module

public import Formalization.SinkhornBoundary.WallDefect
public import Formalization.SinkhornBoundary.BoundaryTerm
public import Mathlib.Topology.Algebra.Polynomial

/-! ## First correction to every even polynomial displacement moment (§6.1) -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SinkhornBoundary

variable {m U F d : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {s t L c B h : ℝ}

theorem endpoint_dilation (hL : 0 < L) (hh : 0 < h) (F : ℝ → ℝ) (K : ℝ → ℝ → ℝ) :
    (∫ x, F x * K (x/h) ((L-x)/h) ∂dx L) / h =
      ∫ s, (seg L).indicator F (h*s) * K s (L/h-s) ∂ν := by
  have he := seg_scale hL.le hh (fun s => F (h*s) * K s (L/h-s))
  simp only [mul_div_cancel₀ _ hh.ne',← sub_div] at he
  have hs : seg (L/h) ⊆ ray := fun _ hx => hx.1
  rw [he,mul_div_cancel_left₀ _ hh.ne',dx,← Measure.restrict_restrict_of_subset hs,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [ae_ray] with s h₀
  have hi : h*s ∈ seg L ↔ s ∈ seg (L/h) := by
    simp only [seg,mem_Icc,mul_nonneg hh.le h₀,true_and,h₀,le_div_iff₀ hh,mul_comm s h]
  by_cases ht : s ∈ seg (L/h)
  · rw [indicator_of_mem ht,indicator_of_mem (hi.mpr ht)]
  simp only [indicator_of_notMem ht,indicator_of_notMem (mt hi.mp ht),zero_mul]

theorem endpoint_limit (hL : 0 < L) (hf : ContinuousOn F (seg L))
    (hk : Measurable (fun z : ℝ × ℝ => K z.1 z.2)) (hc : 0 < c)
    (hb : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → |K s t| ≤ B * exp (-c*s))
    (hd : ∀ s, 0 ≤ s → Tendsto (K s) atTop (𝓝 (d s))) :
    Integrable d ν ∧
    Tendsto (fun h => (∫ x, F x*K (x/h) ((L-x)/h) ∂dx L)/h)
      (𝓝[>] 0) (𝓝 (F 0 * ∫ s, d s ∂ν)) := by
  have ha : AEStronglyMeasurable d ν := aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun t s => K s t)
    (fun _ => (hk.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (ae_ray.mono hd)
  have hu (s) (hs : 0 ≤ s) : |d s| ≤ B * exp (-c*s) :=
    le_of_tendsto (hd s hs).abs ((eventually_ge_atTop 0).mono (hb s hs))
  refine ⟨integrable_of_exp_bound hc ha hu,?_⟩
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hf.abs
  let T := (seg L).indicator F
  have hm : Measurable T := by
    classical
    convert hf.measurable_piecewise (continuousOn_const (c := (0:ℝ))) measurableSet_Icc using 1
    ext x
    by_cases hx : x ∈ seg L <;> simp [T,hx]
  have hA' : 0 ≤ A := (abs_nonneg _).trans (hA (mem_image_of_mem _ (left_mem_Icc.mpr hL.le)))
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hb 0 le_rfl 0 le_rfl)
  let G := fun h s => T (h*s) * K s (L/h-s)
  have hg (h : ℝ) : Measurable (G h) :=
    (hm.comp (measurable_const.mul measurable_id)).mul
      (hk.comp (measurable_id.prodMk (measurable_const.sub measurable_id)))
  have hbound (h : ℝ) (hh : 0 < h) (s : ℝ) (hs : 0 ≤ s) :
      ‖G h s‖ ≤ A * B * exp (-c*s) := by
    unfold G T
    by_cases ht : h*s ∈ seg L
    · have hst : 0 ≤ L/h-s := sub_nonneg.mpr ((le_div_iff₀ hh).mpr (by rw [mul_comm]; exact ht.2))
      rw [indicator_of_mem ht,Real.norm_eq_abs,abs_mul,mul_assoc]
      exact mul_le_mul (hA (mem_image_of_mem _ ht)) (hb s hs _ hst) (abs_nonneg _) hA'
    rw [indicator_of_notMem ht,zero_mul,norm_zero]
    positivity
  have hlim (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun h => G h s) (𝓝[>] 0) (𝓝 (F 0*d s)) := by
    have hx : Tendsto (fun h => h*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const s
    have hy : ∀ᶠ h : ℝ in 𝓝[>] 0, h*s ∈ seg L := by
      filter_upwards [hx.eventually (gt_mem_nhds hL),self_mem_nhdsWithin] with h ht hh
      exact ⟨mul_nonneg (le_of_lt hh) hs,ht.le⟩
    have ht := (hf 0 (left_mem_Icc.mpr hL.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hx,hy⟩)
    have hv : Tendsto (fun h => L/h-s) (𝓝[>] (0:ℝ)) atTop := by
      have hw : Tendsto (fun h => L/h) (𝓝[>] (0:ℝ)) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hL
      exact tendsto_atTop.2 fun b => (hw.eventually (eventually_ge_atTop (b+s))).mono
        fun _ h => le_sub_iff_add_le.mpr h
    exact (ht.mul ((hd s hs).comp hv)).congr' (hy.mono fun _ h => by
      simp only [Function.comp_apply,G,T,indicator_of_mem h])
  have hi : Integrable (fun s => A*B*exp (-c*s)) ν :=
    integrable_of_exp_bound (A := A*B) hc (by fun_prop) fun s _ =>
      (abs_of_nonneg (by positivity)).le
  rw [← integral_const_mul]
  have h := tendsto_integral_filter_of_dominated_convergence (F := G)
    (fun s => A*B*exp (-c*s)) (.of_forall fun h => (hg h).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun _ hh => ae_ray.mono (hbound _ hh)) hi (ae_ray.mono hlim)
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ hh => (endpoint_dilation hL hh F K).symm)

theorem momentWeight_poly (P : Polynomial ℝ) (c : ℝ) :
    Integrable (momentWeight (fun r => P.eval r) c) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hm : Measurable (fun r => (p+q).eval r) := (p+q).continuous.measurable
    refine (hp.add hq).mono' (by unfold momentWeight G envelope; fun_prop) ?_
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (momentWeight_nn _ _ _),Pi.add_apply]
    simp only [momentWeight,Polynomial.eval_add,← add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (G_pos _).le) (envelope_pos _ _).le
  | monomial n a =>
    unfold momentWeight
    simpa only [Polynomial.eval_monomial,abs_mul,abs_pow,mul_assoc] using
      (envelope_int n c).const_mul |a|

theorem momentWeight_basic (hu : Continuous U) (hi : Integrable (momentWeight U c)) :
    Integrable (fun r => U r*G r) := by
  refine hi.mono' (hu.mul G_cont).aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (G_pos _),momentWeight]
  exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (G_pos _).le)
    ((le_add_of_nonneg_right (exp_pos _).le).trans (le_add_of_nonneg_right (exp_pos _).le))

def planMoment (m U : ℝ → ℝ) (L h x : ℝ) := ∫ y, J m L h x y * U ((x-y)/h) ∂dx L

theorem WallBounds.planMoment_eq (p : WallBounds m c B) (hu : Continuous U)
    (hi : Integrable (momentWeight U c)) (he : ∀ r, U (-r) = U r) (hh : 0 < h)
    {x : ℝ} (hx : x ∈ seg L) :
    planMoment m U L h x = (∫ r, U r*G r) +
      shareRow m U (x/h) ((L-x)/h) + shareRow m U ((L-x)/h) (x/h) := by
  rw [planMoment,dx,seg,J_scale m hh L x (fun y => U ((x-y)/h)),
    ← p.share_identity hu hi (momentWeight_basic hu hi) he (div_nonneg hx.1 hh.le)
      (div_nonneg (sub_nonneg.mpr hx.2) hh.le)]
  apply integral_congr_ae
  filter_upwards with r
  rw [show (x-(x-h*r))/h = r by field_simp; ring]
  ring

theorem moment_defect_limit (hm : IsProfile m) (hL : 0 < L) (hf : ContinuousOn F (seg L))
    (hu : Continuous U) (hi : ∀ c, Integrable (momentWeight U c)) (he : ∀ r, U (-r) = U r) :
    Integrable (momentDefect m U) ν ∧
    Tendsto (fun h => ((∫ x, F x * planMoment m U L h x ∂dx L) -
        (∫ x, F x ∂dx L) * (∫ r, U r*G r))/h)
      (𝓝[>] 0) (𝓝 ((F 0+F L) * ∫ s, momentDefect m U s ∂ν)) := by
  obtain ⟨c,B,p⟩ := hm.bounds_data
  let K := shareRow m U
  let A := B^2 * ∫ r, momentWeight U c r
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (integral_nonneg (momentWeight_nn U c))
  have hk := hm.share_meas hu
  have hb (s) (hs : 0 ≤ s) (t) (ht : 0 ≤ t) : |K s t| ≤ A*exp (-c*s) :=
    p.share_bound (hi c) hs ht
  have hd (s) (hs : 0 ≤ s) := p.share_tendsto hu (hi c) (momentWeight_basic hu (hi c)) hs
  have hf' : ContinuousOn (fun x => F (L-x)) (seg L) :=
    hf.comp (by fun_prop) fun _ hx => reflect_mem hx
  obtain ⟨h₁,h₂⟩ := endpoint_limit hL hf hk p.pos hb hd
  have h₃ := (endpoint_limit hL hf' hk p.pos hb hd).2
  rw [sub_zero] at h₃
  refine ⟨h₁,?_⟩
  rw [add_mul]
  apply (h₂.add h₃).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  have hbd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : ‖K s t‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (hb s hs t ht).trans (mul_le_of_le_one_right ha
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.pos.le) hs)))
  have i₀ : Integrable F (dx L) := hf.integrableOn_Icc
  have i₁ : Integrable (fun x => F x*K (x/h) ((L-x)/h)) (dx L) := by
    refine i₀.mul_bdd (c := A) (hk.comp (by fun_prop :
      Measurable (fun x : ℝ => (x/h,(L-x)/h)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbd _ _ (div_nonneg hx.1 hp.le) (div_nonneg (sub_nonneg.mpr hx.2) hp.le)
  have i₂ : Integrable (fun x => F x*K ((L-x)/h) (x/h)) (dx L) := by
    refine i₀.mul_bdd (c := A) (hk.comp (by fun_prop :
      Measurable (fun x : ℝ => ((L-x)/h,x/h)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hbd _ _ (div_nonneg (sub_nonneg.mpr hx.2) hp.le) (div_nonneg hx.1 hp.le)
  have hv := seg_reflect hL.le (fun x => F x*K ((L-x)/h) (x/h))
  simp only [sub_sub_cancel] at hv
  rw [hv,← add_div,← integral_add i₁ i₂,← integral_mul_const]
  congr 1
  rw [eq_sub_iff_add_eq,← integral_add (i₁.fun_add i₂) (i₀.mul_const _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [p.planMoment_eq hu (hi c) he hp hx]
  unfold K
  ring

theorem polynomial_defect (hm : IsProfile m) (hL : 0 < L) (hf : ContinuousOn F (seg L))
    (P : Polynomial ℝ) (he : ∀ r, P.eval (-r) = P.eval r) :
    let U := fun r => P.eval r
    Integrable (momentDefect m U) ν ∧
    Tendsto (fun h => ((∫ x, F x * (∫ y, J m L h x y * U ((x-y)/h) ∂dx L) ∂dx L) -
        (∫ x, F x ∂dx L) * (∫ r, U r*G r))/h)
      (𝓝[>] 0) (𝓝 ((F 0+F L) * ∫ s, momentDefect m U s ∂ν)) :=
  moment_defect_limit hm hL hf P.continuous (momentWeight_poly P) he

end SinkhornBoundary
