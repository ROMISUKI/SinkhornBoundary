module

public import Formalization.SinkhornBoundary.NearestWall
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! ## Local inverse for the normal coordinates

At a boundary point the map `(t,q) ↦ (F(q), q-t n(q))` has invertible
differential. Applying its inverse to `(0,x)` identifies both coordinates
of the actual nearest-point construction. The same argument works for
two and three derivatives of the defining functions.
-/

@[expose] public section
noncomputable section

open InnerProductSpace Set Filter
open scoped RealInnerProductSpace Topology

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {p : E} {F : E → ℝ} {k : ℕ}

def SmoothWall (U : Set E) (k : ℕ) :=
  ∀ p ∈ frontier U, ∃ F : E → ℝ, ContDiffAt ℝ (k+1) F p ∧ fderiv ℝ F p ≠ 0 ∧
    ∀ᶠ x in 𝓝 p, (x ∈ U ↔ 0 < F x)

omit [FiniteDimensional ℝ E] in
theorem RegularBoundary.smooth (hd : RegularBoundary U) : SmoothWall U 1 := by
  unfold SmoothWall
  norm_num
  exact hd

omit [FiniteDimensional ℝ E] in
theorem SmoothWall.regular (hd : SmoothWall U k) (hk : 1 ≤ k) : RegularBoundary U := by
  intro x hx
  obtain ⟨G,hg,hn,he⟩ := hd x hx
  exact ⟨G,hg.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega)),hn,he⟩

theorem chartNormal_smooth (hc : ContDiffAt ℝ (k+1) F p) (hn : fderiv ℝ F p ≠ 0) :
    ContDiffAt ℝ k (chartNormal F) p := by
  have hg : ContDiffAt ℝ k (chartGradient F) p := by
    let J : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact J.contDiff.contDiffAt.comp p hc.fderiv_right_succ
  have he : chartGradient F p ≠ 0 := by
    apply norm_pos_iff.mp
    rw [chartGradient,LinearIsometryEquiv.norm_map]
    exact norm_pos_iff.mpr hn
  exact (((hg.norm ℝ he).inv (norm_ne_zero_iff.mpr he)).smul hg).neg

def normalChart (F : E → ℝ) (z : ℝ × E) :=
  (F z.2,z.2-z.1 • chartNormal F z.2)

theorem normalChart_inverse (hk : 1 ≤ k) (hc : ContDiffAt ℝ (k+1) F p)
    (hn : fderiv ℝ F p ≠ 0) (h₀ : F p = 0) :
    ∃ Ψ : ℝ × E → ℝ × E, ContDiffAt ℝ k Ψ (0,p) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),p), Ψ (normalChart F z) = z := by
  have hk' : 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have h₁ : ContDiffAt ℝ k F p := hc.of_le (by exact_mod_cast Nat.le_succ k)
  have h₂ := chartNormal_smooth hc hn
  let z : ℝ × E := (0,p)
  have hs : ContDiffAt ℝ k Prod.snd z := contDiffAt_snd
  have ht : ContDiffAt ℝ k Prod.fst z := contDiffAt_fst
  have hg := (h₁.comp z hs).prodMk (hs.sub (ht.smul (h₂.comp z hs)))
  have hG : ContDiffAt ℝ k (normalChart F) z :=
    hg
  let a := ContinuousLinearMap.fst ℝ ℝ E
  let b := ContinuousLinearMap.snd ℝ ℝ E
  let D := fderiv ℝ F p
  let n := chartNormal F p
  let L := (D.comp b).prod (b - a.smulRight n)
  have hD : D n ≠ 0 := by
    have hpos : 0 < ‖chartGradient F p‖ := by
      rw [chartGradient,LinearIsometryEquiv.norm_map]; exact norm_pos_iff.mpr hn
    have he : D n = ⟪chartGradient F p,n⟫ := by rw [chartGradient,toDual_symm_apply]
    rw [he,show n = -(‖chartGradient F p‖⁻¹ • chartGradient F p) from rfl,inner_neg_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact neg_ne_zero.mpr (by positivity)
  have hi : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨s,v⟩ hv
    change (D v,v-s • n) = (0,0) at hv
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj hv
    rw [sub_eq_zero] at h₄
    rw [h₄,map_smul,smul_eq_mul] at h₃
    rw [h₄,(mul_eq_zero.mp h₃).resolve_right hD,zero_smul]
    rfl
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hne : (k : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hk').ne'
  have he : HasFDerivAt (normalChart F) (e : (ℝ × E) →L[ℝ] (ℝ × E)) z := by
    have hs : HasFDerivAt Prod.snd b z := hasFDerivAt_snd
    have ht : HasFDerivAt Prod.fst a z := hasFDerivAt_fst
    have hF := (h₁.differentiableAt hne).hasFDerivAt.comp z hs
    have hN := (h₂.differentiableAt hne).hasFDerivAt.comp z hs
    have hv := ht.smul hN
    rw [show z.1 = 0 from rfl,zero_smul,zero_add] at hv
    exact hF.prodMk (hs.sub hv)
  have hg : normalChart F z = z := by simp [normalChart,z,h₀]
  refine ⟨hG.localInverse he hne,?_,(hG.hasStrictFDerivAt he hne).eventually_left_inverse⟩
  have h := hG.to_localInverse he hne
  rw [hg] at h
  exact h

theorem chart_wall_near (ho : IsOpen U) (hc : ContDiffAt ℝ 2 F p) (hn : fderiv ℝ F p ≠ 0)
    (he : ∀ᶠ x in 𝓝 p, x ∈ U ↔ 0 < F x) :
    ∀ᶠ q in 𝓝 p, q ∈ frontier U →
      F q = 0 ∧ outwardNormal U q = chartNormal F q := by
  filter_upwards [hc.eventually (by norm_num),eventually_eventually_nhds.mpr he,
    (hc.continuousAt_fderiv (by norm_num)).eventually (isOpen_ne.mem_nhds hn)] with q hq hq' hn'
  intro h
  exact ⟨defining_zero ho h hq.continuousAt hq',(chart_outward ho h hq hn' hq').normal_eq⟩

theorem SmoothWall.local_coords (h : SmoothWall U k) (hk : 1 ≤ k) (ho : IsOpen U)
    (hp : p ∈ frontier U) :
    ContDiffAt ℝ k (wallCoords U) p ∧ ContDiffAt ℝ k (extendedNormal U) p ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),p), z.2 ∈ frontier U → wallCoords U (normalRay U z) = z := by
  obtain ⟨F,hc,hn,he⟩ := h _ hp
  have hc' : ContDiffAt ℝ 2 F p := hc.of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))
  have hw := chart_wall_near ho hc' hn he
  obtain ⟨Ψ,hΨ,hleft⟩ := normalChart_inverse hk hc hn (defining_zero ho hp hc.continuousAt he)
  have hq := coords_tendsto hp
  have hproj : Tendsto (foot U) (𝓝 p) (𝓝 p) := hq.snd_nhds
  have hi : wallCoords U =ᶠ[𝓝 p] fun x => Ψ (0,x) := by
    filter_upwards [hq.eventually hleft,hproj.eventually hw] with x hx hx'
    obtain ⟨h₁,h₂⟩ := hx' (foot_spec ⟨p,hp⟩ x).1
    have h₃ : normalChart F (wallCoords U x) = (0,x) := by
      rw [normalChart,show (wallCoords U x).2 = foot U x from rfl,h₁,← h₂]
      exact Prod.ext rfl (normalRay_coords ho (h.regular hk) ⟨p,hp⟩ x)
    rw [← h₃,hx]
  have hC : ContDiffAt ℝ k (wallCoords U) p :=
    (hΨ.comp p (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hi
  have hfoot : ContDiffAt ℝ k (foot U) p := contDiffAt_snd.comp p hC
  have hN : ContDiffAt ℝ k (chartNormal F) (foot U p) := by
    rw [foot_wall hp]; exact chartNormal_smooth hc hn
  refine ⟨hC,(hN.comp p hfoot).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hproj.eventually hw] with x hx
    exact (hx (foot_spec ⟨p,hp⟩ x).1).2
  have hs : ContinuousAt Prod.snd ((0:ℝ),p) := continuousAt_snd
  have ht : ContinuousAt Prod.fst ((0:ℝ),p) := continuousAt_fst
  have hG : Tendsto (normalChart F) (𝓝 ((0:ℝ),p)) (𝓝 ((0:ℝ),p)) := by
    have ha := (hc.continuousAt.comp hs).prodMk
      (hs.sub (ht.smul ((chartNormal_smooth hc hn).continuousAt.comp hs)))
    have hb : ContinuousAt (normalChart F) ((0:ℝ),p) := ha
    have h₀ : normalChart F (0,p) = (0,p) := by
      simp [normalChart,defining_zero ho hp hc.continuousAt he]
    rw [ContinuousAt,h₀] at hb
    exact hb
  filter_upwards [hleft,hG.snd_nhds.eventually hi,
    hs.eventually hw] with z hz hi' hw'
  intro hq'
  obtain ⟨h₁,h₂⟩ := hw' hq'
  have h₃ : normalChart F z = (0,normalRay U z) := by rw [normalChart,h₁,normalRay,h₂]
  rw [h₃] at hz hi'
  exact hi'.trans hz

end SinkhornBoundary
