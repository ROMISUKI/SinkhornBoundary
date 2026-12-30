module
public import Formalization.SinkhornBoundary.Supplement.Nearest
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local normal coordinates by the inverse function theorem applied to
`(p,t) ↦ (p - t n(p), F(p))`, for an arbitrary positive defining function.
The local inverse coincides with the metric nearest point and signed depth. -/
@[expose] public noncomputable section
open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace
namespace SinkhornBoundary.Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x p : E} {F : E → ℝ} {k : ℕ}

def Boundary (k : ℕ) (U : Set E) : Prop :=
  ∀ p ∈ frontier U, ∃ F : E → ℝ, ContDiffAt ℝ (k+1) F p ∧ fderiv ℝ F p ≠ 0 ∧
    ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x

omit [FiniteDimensional ℝ E] in
theorem Boundary.regular (hd : Boundary k U) (hk : 1 ≤ k) : RegularBoundary U := by
  intro p hp
  obtain ⟨F,hf,hn,he⟩ := hd p hp
  exact ⟨F,hf.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega)),hn,he⟩

def chart (F : E → ℝ) (z : E × ℝ) := (z.1 - z.2 • chartNormal F z.1,F z.1)

theorem normal_reg (hf : ContDiffAt ℝ (k+1) F p) (hn : fderiv ℝ F p ≠ 0) :
    ContDiffAt ℝ k (chartNormal F) p := by
  have hg : ContDiffAt ℝ k (chartGradient F) p := by
    let J := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact J.contDiff.contDiffAt.comp p hf.fderiv_right_succ
  have hne : chartGradient F p ≠ 0 := by
    apply norm_pos_iff.mp
    rw [chartGradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hn
  exact (((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg).neg

theorem normal_pair (F : E → ℝ) (p v : E) :
    ⟪chartNormal F p,v⟫ = -(‖chartGradient F p‖⁻¹ * fderiv ℝ F p v) := by
  rw [chartNormal,inner_neg_left,real_inner_smul_left,chartGradient,toDual_symm_apply]

theorem chart_inv (hf : ContDiffAt ℝ (k+1) F p) (hn : fderiv ℝ F p ≠ 0)
    (hk : 1 ≤ k) (hu : ‖chartNormal F p‖ = 1) :
    ∃ ψ : E × ℝ → E × ℝ, ContDiffAt ℝ k ψ (chart F (p,0)) ∧
      ∀ᶠ z in 𝓝 (p,(0:ℝ)), ψ (chart F z) = z := by
  have h₀ : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hg := normal_reg hf hn
  have hf' : ContDiffAt ℝ k F p := hf.of_le (by simp)
  have hc : ContDiffAt ℝ k (chart F) (p,0) :=
    (contDiffAt_fst.sub (contDiffAt_snd.smul (hg.comp (p,0) contDiffAt_fst))).prodMk
      (hf'.comp (p,0) contDiffAt_fst)
  let D := fderiv ℝ (chart F) (p,0)
  have he (v : E × ℝ) : D v = (v.1 - v.2 • chartNormal F p,fderiv ℝ F p v.1) := by
    have hu' := (hg.differentiableAt h₀).hasFDerivAt.comp (p,(0:ℝ)) (f := Prod.fst) hasFDerivAt_fst
    have hv := (hf'.differentiableAt h₀).hasFDerivAt.comp (p,(0:ℝ)) (f := Prod.fst) hasFDerivAt_fst
    have hd := (hasFDerivAt_fst.sub (hasFDerivAt_snd.smul hu')).prodMk hv
    unfold D
    rw [show fderiv ℝ (chart F) (p,0) = _ from hd.fderiv]
    simp
  have hi : Function.Injective D.toLinearMap := by
    intro v w hvw
    have h : D (v-w) = 0 := by rw [map_sub,show D v = D w from hvw,sub_self]
    rw [he] at h
    have h₁ := sub_eq_zero.mp (show (v-w).1 - (v-w).2 • chartNormal F p = 0 from
      congrArg Prod.fst h)
    have h₂ : fderiv ℝ F p (v-w).1 = 0 := congrArg Prod.snd h
    have h₃ := normal_pair F p (v-w).1
    rw [h₂,h₁,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at h₃
    have ht : (v-w).2 = 0 := by simpa using h₃
    exact sub_eq_zero.mp (Prod.ext (by rw [h₁,ht,zero_smul]; rfl) ht)
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (chart F) (e : E × ℝ →L[ℝ] E × ℝ) (p,0) :=
    (hc.differentiableAt h₀).hasFDerivAt
  exact ⟨hc.localInverse hd h₀,hc.to_localInverse hd h₀,
    (hc.hasStrictFDerivAt hd h₀).eventually_left_inverse⟩

theorem chart_matches (ho : IsOpen U) (hf : ContDiffAt ℝ 2 F p)
    (hn : fderiv ℝ F p ≠ 0) (he : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x) :
    ∀ᶠ x in 𝓝 p, x ∈ frontier U → ∀ t, chart F (x,t) = (along U x t,0) := by
  filter_upwards [hf.eventually (by norm_num),eventually_eventually_nhds.mpr he,
    (hf.continuousAt_fderiv (by norm_num)).eventually (isOpen_ne.mem_nhds hn)]
    with x hc he' hn' hx t
  rw [chart,along,(chart_outward ho hx hc hn' he').normal_eq,defining_zero ho hx hc.continuousAt he']

theorem local_coords (ho : IsOpen U) (hd : Boundary k U) (hk : 1 ≤ k) (hp : p ∈ frontier U) :
    ContDiffAt ℝ k (foot U) p ∧ ContDiffAt ℝ k (depth U) p ∧
    ContDiffAt ℝ k (direction U) p ∧
    ∀ᶠ z : ℝ × E in 𝓝 (0,p), z.2 ∈ frontier U →
      foot U (along U z.2 z.1) = z.2 ∧ depth U (along U z.2 z.1) = z.1 := by
  obtain ⟨F,hf,hn,he⟩ := hd p hp
  have hf₂ : ContDiffAt ℝ 2 F p := hf.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
  have hr := chart_matches ho hf₂ hn he
  have h₀ : chart F (p,0) = (p,0) := by
    rw [hr.self_of_nhds hp,along,zero_smul,sub_zero]
  obtain ⟨ψ,hψ,hinv⟩ := chart_inv hf hn hk (chart_outward ho hp hf₂ hn he).unit
  rw [h₀] at hψ
  let g : E → E × ℝ := fun x ↦ (foot U x,depth U x)
  have hh := (foot_cont hp).tendsto
  have hd₀ := (depth_cont U).tendsto p
  rw [foot_eq hp] at hh
  rw [depth_zero hp] at hd₀
  have ht : Tendsto g (𝓝 p) (𝓝 (p,0)) := hh.prodMk_nhds hd₀
  have hi : ∀ᶠ x in 𝓝 p, g x = ψ (x,0) := by
    filter_upwards [ht.eventually hinv,hh.eventually hr] with x hx hw
    have hb := hw (nearest ⟨p,hp⟩ x).1 (depth U x)
    rw [recover ho (hd.regular hk) ⟨p,hp⟩] at hb
    exact hx.symm.trans (congrArg ψ hb)
  have hg : ContDiffAt ℝ k g p :=
    (hψ.comp p (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq hi
  have hq : ContDiffAt ℝ k (foot U) p := hg.fst
  refine ⟨hq,hg.snd,?_,?_⟩
  · have hn' := normal_reg hf hn
    have hc : ContDiffAt ℝ k (chartNormal F) (foot U p) := by rwa [foot_eq hp]
    apply (hc.comp p hq).congr_of_eventuallyEq
    filter_upwards [hh.eventually (hf₂.eventually (by norm_num)),
      hh.eventually (eventually_eventually_nhds.mpr he),
      hh.eventually ((hf₂.continuousAt_fderiv (by norm_num)).eventually (isOpen_ne.mem_nhds hn))]
      with x hc' he' hn''
    exact (chart_outward ho (nearest ⟨p,hp⟩ x).1 hc' hn'' he').normal_eq
  · have hs : Tendsto (Prod.swap : ℝ × E → E × ℝ) (𝓝 (0,p)) (𝓝 (p,0)) :=
      continuous_swap.continuousAt
    have ht' : Tendsto (fun z : ℝ × E ↦ z.2 - z.1 • chartNormal F z.2) (𝓝 (0,p)) (𝓝 p) := by
      have hφ := (normal_reg hf hn).comp ((0:ℝ),p) (f := Prod.snd) (g := chartNormal F)
        contDiffAt_snd
      have hc : ContDiffAt ℝ k (fun z : ℝ × E ↦ z.2 - z.1 • chartNormal F z.2) (0,p) :=
        contDiffAt_snd.sub (contDiffAt_fst.smul hφ)
      simpa using hc.continuousAt.tendsto
    filter_upwards [hs.eventually hinv, (continuous_snd.tendsto ((0:ℝ),p)).eventually hr,
      ht'.eventually hi] with z hz hm hj hz'
    have ha := hm hz' z.1
    have hb : z.2 - z.1 • chartNormal F z.2 = along U z.2 z.1 := congrArg Prod.fst ha
    rw [hb] at hj
    have h : g (along U z.2 z.1) = (z.2,z.1) := hj.trans ((congrArg ψ ha.symm).trans hz)
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end SinkhornBoundary.Collar
