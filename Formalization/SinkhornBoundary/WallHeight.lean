module

public import Formalization.SinkhornBoundary.WallMetric

/-! ## Signed displacement from the tangent half-space

The comparison is made at the normal of the nearest point, with the
Gaussian frozen at the row centre. On a disagreement of the indicators
the displacement has length at least the depth of the row centre.
-/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace SinkhornBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E} {x y u : E} {r h : ℝ} {k : ℕ}

def wallHeight (U : Set E) (h : ℝ) (x u : E) :=
  depth U x/h - ⟪extendedNormal U x,u⟫

theorem step_dist (hh : 0 < h) (x u : E) : dist (x+h • u) x = h*‖u‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh]

theorem depth_step (U : Set E) (hh : 0 < h) (x u : E) :
    |depth U (x+h • u)/h - depth U x/h| ≤ ‖u‖ := by
  have he := (depth_lip U).dist_le_mul (x+h • u) x
  rw [Real.dist_eq,step_dist hh,NNReal.coe_one,one_mul,mul_comm] at he
  rwa [← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh]

variable [FiniteDimensional ℝ E]

namespace Tube

variable (q : Tube U k r)
include q

theorem height_bounds (h : ℝ) (x u : E) :
    depth U x/h - ‖u‖ ≤ wallHeight U h x u ∧ wallHeight U h x u ≤ depth U x/h + ‖u‖ := by
  have he := abs_real_inner_le_norm (extendedNormal U x) u
  rw [extendedNormal_unit q.opened q.regular q.ne,one_mul] at he
  unfold wallHeight
  constructor <;> linarith only [abs_le.mp he]

theorem height_close :
    ∃ A > 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
      |signedDepth U (x+h • u)/h - wallHeight U h x u| ≤ A*h*(depth U x/h + ‖u‖)^2 := by
  obtain ⟨D,hD,hd⟩ := q.depth_taylor
  have hr := q.pos
  refine ⟨D + 2/r,by positivity,fun h hh x hx u => ?_⟩
  let s := depth U x/h
  have hs : 0 ≤ s := div_nonneg (depth_nonneg U x) hh.le
  have he : depth U x + ‖h • u‖ = h*(s+‖u‖) := by
    unfold s
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_add,mul_div_cancel₀ _ hh.ne']
  by_cases hnear : depth U x + ‖h • u‖ ≤ r
  · have H := hd _ _ hnear
    rw [depth_on_closure q.opened hx,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hh,mul_pow] at H
    rw [wallHeight,show signedDepth U (x+h • u)/h - (depth U x/h - ⟪extendedNormal U x,u⟫) =
        (signedDepth U (x+h • u)-depth U x+h*⟪extendedNormal U x,u⟫)/h by field_simp; ring,
      abs_div,abs_of_pos hh]
    refine (div_le_div_of_nonneg_right H hh.le).trans ?_
    rw [show D*(h^2*‖u‖^2)/h = D*h*‖u‖^2 by field_simp]
    have : 0 ≤ depth U x/h := hs
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    exact le_add_of_nonneg_left hs
  have ht : r ≤ h*(s+‖u‖) := (le_of_not_ge hnear).trans_eq he
  have hu := q.height_bounds h x u
  have hy : |signedDepth U (x+h • u)/h| ≤ s+‖u‖ := by
    rw [abs_div,abs_of_pos hh,abs_signedDepth]
    unfold s
    linarith only [(abs_le.mp (depth_step U hh x u)).2]
  have hz : |wallHeight U h x u| ≤ s+‖u‖ := by
    apply abs_le.mpr
    exact ⟨by unfold s at *; linarith only [hs,hu.1],hu.2⟩
  apply (abs_sub _ _).trans
  have H := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2/r*(s+‖u‖) by positivity)
  rw [show 2/r*(s+‖u‖)*r = 2*(s+‖u‖) by field_simp] at H
  change _ ≤ (D+2/r)*h*(s+‖u‖)^2
  linarith only [H,hy,hz,mul_nonneg (mul_nonneg hD hh.le) (sq_nonneg (s+‖u‖))]

theorem mismatch :
    ∃ A > 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
      ¬ (x+h • u ∈ U ↔ 0 ≤ wallHeight U h x u) →
      depth U x/h ≤ ‖u‖ ∧ |wallHeight U h x u| ≤ A*h*‖u‖^2 := by
  obtain ⟨A,hA,ha⟩ := q.height_close
  refine ⟨4*A,by positivity,fun h hh x hx u he => ?_⟩
  have hs := div_nonneg (depth_nonneg U x) hh.le
  have ht : depth U x/h ≤ ‖u‖ := by
    by_contra! hlt
    have hd : dist x (x+h • u) < depth U x := by
      rw [dist_comm,step_dist hh,mul_comm]
      exact (lt_div_iff₀ hh).mp hlt
    have hx' : x ∈ U := by
      by_contra hn
      have hw : x ∈ frontier U := ⟨hx,by rwa [q.opened.interior_eq]⟩
      rw [depth_wall hw] at hd
      exact hd.not_ge dist_nonneg
    exact he (iff_of_true ((depth_ball q.opened hd).mp hx')
      ((sub_nonneg.mpr hlt.le).trans (q.height_bounds h x u).1))
  refine ⟨ht,?_⟩
  have h₀ : 0 < signedDepth U (x+h • u)/h ↔ x+h • u ∈ U := by
    rw [lt_div_iff₀ hh,zero_mul,signedDepth_pos q.opened q.ne]
  have hl : |wallHeight U h x u| ≤ |signedDepth U (x+h • u)/h - wallHeight U h x u| := by
    by_cases hy : x+h • u ∈ U
    · have hw := not_le.mp (fun hl => he (iff_of_true hy hl))
      rw [abs_of_neg hw,abs_of_pos (sub_pos.mpr (hw.trans (h₀.mpr hy)))]
      linarith [h₀.mpr hy]
    have hw := le_of_not_gt (fun hl => he (iff_of_false hy (not_le.mpr hl)))
    have hd := le_of_not_gt (mt h₀.mp hy)
    rw [abs_of_nonneg hw,abs_of_nonpos (sub_nonpos.mpr (hd.trans hw))]
    linarith
  apply (hl.trans (ha h hh x hx u)).trans
  rw [show 4*A*h*‖u‖^2 = A*h*(‖u‖+‖u‖)^2 by ring]
  gcongr

end Tube
end SinkhornBoundary
