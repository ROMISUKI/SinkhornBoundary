module

public import Formalization.SinkhornBoundary.EndpointAverage

/-! ## Uniform bounds for the variable and frozen weights in displacement coordinates -/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set E}
  {T : E → E} {M : E → E →L[ℝ] E} {a f : E → ℝ} {x u : E} {c h N : ℝ} {K L : ℝ≥0}

def endWeight (a : E → ℝ) (M : E → E →L[ℝ] E) (u x : E) :=
  leftWeight (a x) (localEnergy M u x)

def chordWeight (a : E → ℝ) (T : E → E) (h : ℝ) (u x : E) :=
  mixedWeight (a x) (a (x+h • u)) (chordEnergy T h x u)

def chordLoss (a : E → ℝ) (T : E → E) (M : E → E →L[ℝ] E) (h : ℝ) (u x : E) :=
  chordWeight a T h u x - (endWeight a M u x + endWeight a M u (x+h • u))/2

def chordLinear (a : E → ℝ) (T : E → E) (M : E → E →L[ℝ] E) (h : ℝ) (u x : E) :=
  endWeight a M u x * (chordEnergy T h x u - (localEnergy M u x + localEnergy M u (x+h • u))/2)

structure AmplitudeBound (U : Set E) (a : E → ℝ) (K : ℝ≥0) (N : ℝ) : Prop where
  ge : (K:ℝ) ≤ N
  cont : ContinuousOn a (closure U)
  bound : ∀ x ∈ closure U, |a x| ≤ N
  lip : ∀ x ∈ closure U, ∀ y ∈ closure U, |a x-a y| ≤ N*dist x y

theorem amplitude_bound [FiniteDimensional ℝ E] (hb : Bornology.IsBounded U)
    (hl : LipschitzOnWith L a (closure U)) (K : ℝ≥0) : ∃ N, AmplitudeBound U a K N := by
  obtain ⟨A,hA⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hl.continuousOn
  refine ⟨max K (max A L),le_max_left _ _,hl.continuousOn,fun x hx =>
    (hA x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),fun x hx y hy => ?_⟩
  rw [← Real.dist_eq]
  exact (hl.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

omit [InnerProductSpace ℝ E] in
theorem grow_norm (u : E) {j : ℕ} (hj : 1 ≤ j) : ‖u‖ ≤ (1+‖u‖)^j :=
  (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by exact le_add_of_nonneg_right (norm_nonneg _)) (by omega))

omit [InnerProductSpace ℝ E] in
theorem AmplitudeBound.nn (b : AmplitudeBound U a K N) : 0 ≤ N := K.coe_nonneg.trans b.ge

namespace TransportChord

variable (p : TransportChord U T M c K) (b : AmplitudeBound U a K N)
include p

theorem end_cont (ha : ContinuousOn a (closure U)) (u : E) :
    ContinuousOn (endWeight a M u) (closure U) :=
  (ha.pow 2).mul (continuous_exp.comp_continuousOn
    ((p.energy_cont u).mono (subset_convexHull ℝ _)).neg)

theorem local_le (hx : x ∈ closure U) (u : E) : exp (-localEnergy M u x) ≤ exp (-c*‖u‖^2) := by
  rw [neg_mul]
  exact exp_le_exp.mpr (neg_le_neg (p.metric.coercive _ hx _))

include b

theorem end_bound (hx : x ∈ closure U) (u : E) :
    |endWeight a M u x| ≤ N^2*exp (-c*‖u‖^2) := by
  rw [endWeight,leftWeight,abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (b.bound _ hx) 2) (p.local_le hx _)
    (exp_pos _).le (sq_nonneg _)

theorem end_lip (u : E) (x) (hx : x ∈ closure U) (y) (hy : y ∈ closure U) :
    |endWeight a M u x - endWeight a M u y| ≤
      ((N^2+2*N)*N)*(1+‖u‖)^2*exp (-c*‖u‖^2)*dist x y := by
  have hn := b.nn
  have hl := p.energy_lip (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy) u
  rw [dist_comm] at hl
  have h₁ := hl.trans (show (K:ℝ)*‖u‖^2*dist x y ≤ N*(1+‖u‖)^2*dist x y by
    gcongr
    · exact b.ge
    exact le_add_of_nonneg_left zero_le_one)
  have h₂ := (b.lip _ hx _ hy).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hn (one_le_pow₀ (n := 2) (le_add_of_nonneg_right (norm_nonneg u)))) dist_nonneg)
  exact (weight_difference (b.bound _ hx) (b.bound _ hy) (p.local_le hx _) (p.local_le hy _) h₁ h₂).trans_eq
    (by ring)

theorem weights (hh : 0 < h) (hx : x ∈ closure U) (hy : x+h • u ∈ closure U) :
    let P := (1+‖u‖)^3
    let g := exp (-c*‖u‖^2)
    |chordWeight a T h u x-endWeight a M u x| ≤ (N^2+N)*(2*N)*h*P*g ∧
    |chordLoss a T M h u x| ≤ (N^2+N)*(2*N)*h*P*g ∧
    |chordLoss a T M h u x+chordLinear a T M h u x| ≤
      (1+2*N^2+2*N)*(2*N)^2*h^2*(1+‖u‖)^6*g := by
  have hn := b.nn
  have hk := b.ge
  let δ := N*h*(1+‖u‖)^3
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hsub : (K:ℝ)*h*‖u‖^3 ≤ δ := by
    unfold δ
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  have h₁ := (p.energy_close hh hx hy).trans hsub
  have h₂ := p.energy_lip (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy) u
  rw [step_dist hh,show (K:ℝ)*‖u‖^2*(h*‖u‖) = K*h*‖u‖^3 by ring] at h₂
  have h₃ := (abs_sub_le (localEnergy M u (x+h • u)) (localEnergy M u x) (chordEnergy T h x u))
  rw [abs_sub_comm (chordEnergy T h x u)] at h₁
  have h₄ := b.lip _ hy _ hx
  rw [step_dist hh] at h₄
  have h₅ : |a (x+h • u)-a x| ≤ 2*δ := by
    apply h₄.trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (grow_norm u (j := 3) (by decide)) (mul_nonneg hn hh.le)).trans
      (show δ ≤ 2*δ by linarith)
  have H₁ := h₁.trans (show δ ≤ 2*δ by linarith)
  have H₂ := (h₂.trans hsub).trans (show δ ≤ 2*δ by linarith)
  have H₃ := h₃.trans (by linarith only [h₁,h₂,hsub] : _ ≤ 2*δ)
  have h₆ : exp (-chordEnergy T h x u) ≤ exp (-c*‖u‖^2) := by
    rw [neg_mul]; exact exp_le_exp.mpr (neg_le_neg (p.lower _ hh _ hx _ hy))
  have ha := b.bound _ hx
  have hb := b.bound _ hy
  have hu := p.local_le hx u
  have hv := p.local_le hy u
  have H := mixed_difference ha hu h₆ H₁ h₅
  rw [abs_sub_comm] at h₅
  have J := mixed_difference hb hv h₆ H₃ h₅
  have W := averaged_difference ha hb hu hv h₆ H₁ H₃ H₂ h₅
  refine ⟨H.trans_eq (by unfold δ; ring),?_,W.trans_eq (by unfold δ; ring)⟩
  unfold chordLoss chordWeight endWeight
  unfold mixedWeight at H J ⊢
  unfold δ at H J
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp H,abs_le.mp J]

end TransportChord
end SinkhornBoundary
