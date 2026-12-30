module

public import Formalization.SinkhornBoundary.WallArguments

/-! ## Pointwise freezing of the normal profile on the common interior -/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace

namespace SinkhornBoundary

def wallEnvelope (d s R : ℝ) := (1+s+R)^2 * exp (-d*(s-R))

theorem wallEnvelope_pos {s R : ℝ} (d : ℝ) (hs : 0 ≤ s) (hR : 0 ≤ R) :
    0 < wallEnvelope d s R := by unfold wallEnvelope; positivity

theorem wallEnvelope_mono {d s R : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hR : 0 ≤ R) :
    wallEnvelope d s 0 ≤ wallEnvelope d s R := by
  unfold wallEnvelope
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) _
    (exp_pos _).le (sq_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hd.le))

theorem rate_exp {a b s u t : ℝ} (hb : 0 < b) (he : b ≤ a)
    (ht : 0 ≤ t) (h : s-u ≤ t) : exp (-a*t) ≤ exp (-b*(s-u)) :=
  exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_neg he) ht).trans
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb.le)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {M : E → E →L[ℝ] E} {v : ℝ → E → ℝ}
  {k : ℕ} {r c h : ℝ}

theorem NormalLayer.profile_comparison (l : NormalLayer U (wallLength U M) r v)
    (m : WallMetric U M c) (q : Tube U k r) (hb : Bornology.IsBounded U) :
    ∃ d > 0, ∃ A ≥ 0, ∀ h, 0 < h → ∀ x ∈ closure U, ∀ u : E,
      x+h • u ∈ closure U → 0 ≤ wallHeight U h x u →
      |v h (x+h • u) - profile (wallHeight U h x u*flatRate U M x)| ≤
        A*h*wallEnvelope d (depth U x/h) ‖u‖ := by
  obtain ⟨a,ha,_,_,hf,hn⟩ := m.global_rates q hb
  obtain ⟨D,hD,he⟩ := m.argument_error q hb
  obtain ⟨b,hb',B,hB,h₁,h₂⟩ := profile_difference
  obtain ⟨e,he',L,hL,hl⟩ := l.decay
  let d := min e (b*a)
  have hd := lt_min he' (mul_pos hb' ha)
  have hr := q.pos
  refine ⟨d,hd,(L+B)/r + B*D,by positivity,fun h hh x hx u hy hw => ?_⟩
  let s := depth U x/h
  let y := x+h • u
  let t := depth U y/h
  let w := wallHeight U h x u
  let α := nearRate U M y
  let β := flatRate U M x
  let g := exp (-d*(s-‖u‖))
  have hs : 0 ≤ s := div_nonneg (depth_nonneg U x) hh.le
  have ht : 0 ≤ t := div_nonneg (depth_nonneg U y) hh.le
  have hu : s-‖u‖ ≤ t := by
    unfold s t y
    linarith only [(abs_le.mp (depth_step U hh x u)).1]
  have hv : t ≤ s+‖u‖ := by
    unfold s t y
    linarith only [(abs_le.mp (depth_step U hh x u)).2]
  have ha₁ : a ≤ α := (hn y).1
  have ha₂ : a ≤ β := (hf _ hx).1
  have hta : 0 ≤ t*α := mul_nonneg ht (ha.le.trans ha₁)
  have hwb : 0 ≤ w*β := mul_nonneg hw (ha.le.trans ha₂)
  have hm : (s-‖u‖)*a ≤ min (t*α) (w*β) := le_min
    ((mul_le_mul_of_nonneg_right hu ha.le).trans (mul_le_mul_of_nonneg_left ha₁ ht))
    ((mul_le_mul_of_nonneg_right (q.height_bounds h x u).1 ha.le).trans
      (mul_le_mul_of_nonneg_left ha₂ hw))
  have hg : exp (-b*min (t*α) (w*β)) ≤ g := by
    apply exp_le_exp.mpr
    have hda : d ≤ b*a := min_le_right _ _
    have hmin := le_min hta hwb
    rcases le_total 0 (s-‖u‖) with h|h
    · linarith only [mul_le_mul_of_nonneg_right hda h,mul_le_mul_of_nonneg_left hm hb'.le]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb'.le) hmin).trans
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le) h)
  have hg' : 0 < g := exp_pos _
  have hdiff : |profile (t*α) - profile (w*β)| ≤ B*D*h*wallEnvelope d s ‖u‖ := by
    apply (h₂ _ _ hta hwb).trans
    have hpow : (s+‖u‖)^2 ≤ (1+s+‖u‖)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have harg := (he h hh x hx u hy hw).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hg hB.le) harg (abs_nonneg _) (by positivity)).trans_eq
    unfold wallEnvelope g
    ring
  have hcut : |v h y - profile (t*α)| ≤ (L+B)/r*h*wallEnvelope d s ‖u‖ := by
    by_cases hnear : y ∈ collar U r
    · rw [l.exact_near _ hh _ hnear,show depth U y/(h*wallLength U M (foot U y)) = t*α by
        unfold t α nearRate; rw [← div_eq_mul_inv,div_div],sub_self,abs_zero]
      exact mul_nonneg (by positivity) (wallEnvelope_pos _ hs (norm_nonneg u)).le
    have ht' : r ≤ h*(1+s+‖u‖)^2 := by
      have h₀ : r ≤ h*t := by
        rw [show h*t = depth U y from mul_div_cancel₀ _ hh.ne']
        exact le_of_not_ge hnear
      have hsq : s+‖u‖ ≤ (1+s+‖u‖)^2 := by linarith only [sq_nonneg (s+‖u‖),hs,norm_nonneg u]
      exact h₀.trans (mul_le_mul_of_nonneg_left (hv.trans hsq) hh.le)
    have hl' : |v h y-1| ≤ L*g := (hl _ hh y).trans (mul_le_mul_of_nonneg_left
      (rate_exp hd (min_le_left _ _) ht hu) hL)
    have hm' : |profile (t*α)-1| ≤ B*g := (h₁ _ hta).trans
      (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (min_le_left _ _) (neg_nonpos.mpr hb'.le))).trans hg) hB.le)
    apply (abs_sub_le _ 1 _).trans
    rw [abs_sub_comm 1]
    apply (add_le_add hl' hm').trans
    rw [← add_mul]
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht'
      (show 0 ≤ (L+B)/r by positivity)) hg'.le
    rw [div_mul_cancel₀ _ hr.ne'] at h₃
    exact h₃.trans_eq (by unfold wallEnvelope g; ring)
  exact (abs_sub_le _ (profile (t*α)) _).trans
    ((add_le_add hcut hdiff).trans_eq (by unfold s; ring))

end SinkhornBoundary
