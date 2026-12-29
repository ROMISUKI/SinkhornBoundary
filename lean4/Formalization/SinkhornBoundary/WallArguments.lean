module

public import Formalization.SinkhornBoundary.WallHeight

/-! ## Comparing the two arguments of the half-line profile -/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace SinkhornBoundary

theorem profile_difference :
    ∃ c > 0, ∃ A > 0, (∀ t, 0 ≤ t → |profile t-1| ≤ A*exp (-c*t)) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |profile x-profile y| ≤ A*exp (-c*min x y)*|x-y| := by
  obtain ⟨c,hc,A,hA,h⟩ := isProfile_profile.derivative_decay
  refine ⟨c,hc,A,hA,fun t ht => ?_,fun x y hx hy => ?_⟩
  · linarith only [h t ht,abs_nonneg (derivWithin profile ray t),abs_nonneg (flux profile t)]
  let S := Ici (min x y)
  have hs : S ⊆ ray := Ici_subset_Ici.mpr (le_min hx hy)
  have hd (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt profile (derivWithin profile ray t) S t :=
    ((isProfile_profile.hasDeriv t (hs ht)).differentiableWithinAt.hasDerivWithinAt).mono hs
  have hb (t : ℝ) (ht : t ∈ S) : ‖derivWithin profile ray t‖ ≤ A*exp (-c*min x y) := by
    rw [Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (show min x y ≤ t from ht)
        (neg_nonpos.mpr hc.le))) hA.le)
    linarith only [h t (hs ht),abs_nonneg (profile t-1),abs_nonneg (flux profile t)]
  exact (convex_Ici _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (min_le_right x y) (min_le_left x y)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {M : E → E →L[ℝ] E} {x y u : E}
  {k : ℕ} {r c h : ℝ}

def flatRate (U : Set E) (M : E → E →L[ℝ] E) (x : E) := normalRate U M (x,x)

def nearRate (U : Set E) (M : E → E →L[ℝ] E) (y : E) := (wallLength U M (foot U y))⁻¹

theorem Tube.foot_in (q : Tube U k r) (x : E) : foot U x ∈ collar U r :=
  (depth_wall (foot_spec q.ne x).1).trans_le q.pos.le

theorem Tube.flatRate_eq (q : Tube U k r) (M : E → E →L[ℝ] E) (x : E) :
    flatRate U M x = normalRate U M (x,foot U x) := by
  simp only [flatRate,normalRate,extendedNormal_wall (foot_spec q.ne x).1]; rfl

theorem Tube.nearRate_eq (q : Tube U k r) (M : E → E →L[ℝ] E) (x : E) :
    nearRate U M x = normalRate U M (foot U x,foot U x) := by
  simp only [nearRate,wallLength,normalRate,extendedNormal_wall (foot_spec q.ne x).1]

namespace WallMetric

variable (m : WallMetric U M c) (q : Tube U k r) (hb : Bornology.IsBounded U)
include m q hb

theorem global_rates : ∃ a > 0, ∃ b ≥ a,
    (∀ x ∈ closure U, flatRate U M x ∈ Icc a b) ∧ (∀ y, nearRate U M y ∈ Icc a b) := by
  obtain ⟨a,ha,b,hb',h⟩ := m.rate_bounds q hb
  refine ⟨a,ha,b,hb',fun x hx => ?_,fun y => ?_⟩
  · rw [q.flatRate_eq]
    exact h x hx _ (q.foot_in x)
  rw [q.nearRate_eq]
  exact h _ (foot_spec q.ne y).1.1 _ (q.foot_in y)

theorem rate_difference : ∃ K ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
    |nearRate U M (x+h • u)-flatRate U M x| ≤ K*h*(depth U x/h+‖u‖) := by
  obtain ⟨K,hK⟩ := m.rate_lip q hb
  refine ⟨2*K,by positivity,fun h hh x hx u => ?_⟩
  let y := x+h • u
  have hy : depth U y ≤ depth U x + h*‖u‖ := by
    have H := (depth_lip U).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,step_dist hh] at H
    linarith only [(abs_le.mp H).2]
  have h₁ : dist (foot U y) x ≤ depth U y + h*‖u‖ := by
    apply (dist_triangle _ y _).trans_eq
    rw [dist_comm (foot U y),← (foot_spec q.ne y).2,step_dist hh]
  have h₂ := dist_triangle (foot U y) x (foot U x)
  rw [← (foot_spec q.ne x).2] at h₂
  have hd : dist (foot U y,foot U y) (x,foot U x) ≤ 2*(depth U x+h*‖u‖) := by
    rw [Prod.dist_eq]
    exact max_le (by linarith only [h₁,hy,depth_nonneg U x]) (by linarith only [h₁,h₂,hy])
  have he := hK.dist_le_mul (foot U y,foot U y) ⟨(foot_spec q.ne y).1.1,q.foot_in y⟩
    (x,foot U x) ⟨hx,q.foot_in x⟩
  rw [q.nearRate_eq,q.flatRate_eq,← Real.dist_eq]
  exact he.trans ((mul_le_mul_of_nonneg_left hd K.coe_nonneg).trans_eq (by field_simp))

theorem argument_error : ∃ K ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
    x+h • u ∈ closure U → 0 ≤ wallHeight U h x u →
    |depth U (x+h • u)/h * nearRate U M (x+h • u) - wallHeight U h x u*flatRate U M x| ≤
      K*h*(depth U x/h+‖u‖)^2 := by
  obtain ⟨a,ha,b,hb',_,hr⟩ := m.global_rates q hb
  obtain ⟨A,hA,hd⟩ := q.height_close
  obtain ⟨K,hK,hl⟩ := m.rate_difference q hb
  have hB := ha.trans_le hb'
  refine ⟨A*b+K,by positivity,fun h hh x hx u hy hw => ?_⟩
  let y := x+h • u
  let w := wallHeight U h x u
  have he := hd h hh x hx u
  rw [depth_on_closure q.opened hy] at he
  have hs := div_nonneg (depth_nonneg U x) hh.le
  have h₁ := mul_le_mul he (hr y).2 (ha.le.trans (hr y).1) (by positivity)
  have h₂ := mul_le_mul (q.height_bounds h x u).2 (hl _ hh x hx u) (abs_nonneg _)
    (add_nonneg hs (norm_nonneg _))
  rw [show depth U y/h*nearRate U M y - w*flatRate U M x =
    (depth U y/h-w)*nearRate U M y + w*(nearRate U M y-flatRate U M x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (ha.trans_le (hr y).1),abs_of_nonneg hw]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end WallMetric
end SinkhornBoundary
