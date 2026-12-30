module

public import Formalization.SinkhornBoundary.Envelopes

/-! ## The true self-plan: uniform bounds and comparison with frozen density -/

@[expose] public section
noncomputable section

open MeasureTheory Real Set Filter

namespace SinkhornBoundary

structure Localized (L A h : ℝ) (ρ a : ℝ → ℝ) : Prop where
  length : 0 < L
  density : Density volume (seg L) ρ
  size : 1 ≤ A
  pos : 0 < h
  small : h ≤ 1
  scale : GaussianScaling (seg L) h ρ a
  lower : ∀ x ∈ seg L, 1 ≤ A * a x
  upper : ∀ x ∈ seg L, a x ≤ A
  smooth : SmoothBounds L (root ρ) A
  error : (∫ x, loss L h ρ a x ∂dx L) ≤ A*h

variable {L A h B : ℝ} {ρ a f : ℝ → ℝ}

theorem SmoothBounds.enlarge (p : SmoothBounds L f B) (hb : B ≤ A) :
    SmoothBounds L f A :=
  ⟨p.pos.trans_le hb, p.cont, p.slope_cont, fun _ hx => (p.size _ hx).trans hb,
    fun _ hx => (p.slope_size _ hx).trans hb,
    fun _ hx _ hy => (p.lip _ hx _ hy).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)),
    fun _ hx _ hy => (p.taylor _ hx _ hy).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

theorem localized (hL : 0 < L) (hp : Density volume (seg L) ρ)
    (hf : ContDiffOn ℝ 2 ρ (seg L)) :
    ∃ A ≥ 1, ∀ h : ℝ, 0 < h → h ≤ min L 1 →
      (∃ a, GaussianScaling (seg L) h ρ a) ∧
      ∀ a, GaussianScaling (seg L) h ρ a → Localized L A h ρ a := by
  obtain ⟨m, hm, M, _, hs⟩ := interval_scaling hL hp.cont hp.pos
  obtain ⟨B, hb⟩ := smooth_bounds hL (root_smooth hp hf)
  obtain ⟨D, _, hd⟩ := loss_integral hL hp hf
  let A := max (max 1 (1/m)) (max M (max B D))
  have ha : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have ha' : 1/m ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hu : M ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hq : max B D ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, ha, fun h hh h₁ => ?_⟩
  obtain ⟨b, hi, hj, hk⟩ := hs h hh (le_min_iff.mp h₁).1
  refine ⟨⟨b,hi⟩, fun a ha₁ => ⟨hL,hp,ha,hh,(le_min_iff.mp h₁).2,ha₁,?_,?_,
    hb.enlarge ((le_max_left _ _).trans hq), (hd h hh h₁ a ha₁).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hq) hh.le)⟩⟩
  · intro x hx
    rw [hk a ha₁ hx]
    exact ((div_le_iff₀ hm).mp ha').trans
      (mul_le_mul_of_nonneg_left (hj x hx).1 (zero_le_one.trans ha))
  · intro x hx
    rw [hk a ha₁ hx]
    exact (hj x hx).2.trans hu

theorem loss_parts (hh : 0 < h) (ρ a : ℝ → ℝ) (L x : ℝ) :
    h ≤ loss L h ρ a x ∧ stripWeight 1 L h x ≤ loss L h ρ a x ∧
    |a x-root ρ x| ≤ loss L h ρ a x := by
  unfold loss
  have := stripWeight_pos 1 L h x
  constructor
  · linarith [abs_nonneg (a x-root ρ x)]
  constructor <;> linarith [abs_nonneg (a x-root ρ x)]

theorem losses_parts (hh : 0 < h) (ρ a : ℝ → ℝ) (L : ℝ) (z : ℝ × ℝ) :
    h ≤ losses L h ρ a z ∧
    stripWeight 1 L h z.1 + stripWeight 1 L h z.2 ≤ losses L h ρ a z ∧
    |a z.1-root ρ z.1| + |a z.2-root ρ z.2| ≤ losses L h ρ a z := by
  obtain ⟨hx, hy, hu⟩ := loss_parts hh ρ a L z.1
  obtain ⟨_, hv, hw⟩ := loss_parts hh ρ a L z.2
  exact ⟨hx.trans (le_add_of_nonneg_right (loss_nn hh L ρ a _)), add_le_add hy hv, add_le_add hu hw⟩

theorem disp_dist (hh : 0 < h) (z : ℝ × ℝ) : |z.1-z.2| = h*|disp h z| := by
  rw [disp, abs_div, abs_of_pos hh, mul_div_cancel₀ _ hh.ne']

def freezeBound (A r : ℝ) := A + A^2 * |r|

theorem freezeWeight (ha : 0 ≤ A) : Weight (freezeBound A) :=
  (Weight.const ha).add ((Weight.const (sq_nonneg A)).mul Weight.linear)

namespace Localized

variable (u : Localized L A h ρ a)
include u

theorem Apos : 0 < A := zero_lt_one.trans_le u.size

theorem mul_pos (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) : 0 < a z.1 * a z.2 :=
  _root_.mul_pos (u.scale.pos _ hz.1) (u.scale.pos _ hz.2)

theorem mul_le (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) : a z.1 * a z.2 ≤ A^2 := by
  rw [sq]
  exact mul_le_mul (u.upper _ hz.1) (u.upper _ hz.2) (u.scale.pos _ hz.2).le u.Apos.le

theorem mul_lower (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) : 1 ≤ A^2 * (a z.1 * a z.2) := by
  rw [sq, mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le (u.lower _ hz.1) (u.lower _ hz.2)

theorem rho_le (x : ℝ) (hx : x ∈ seg L) : |ρ x| ≤ A^2 := by
  rw [← root_sq u.density hx, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (u.smooth.size _ hx) 2

theorem freeze (z : ℝ × ℝ) (hz : z ∈ seg L ×ˢ seg L) :
    |a z.1 * a z.2 - ρ z.1| ≤ losses L h ρ a z * freezeBound A (disp h z) := by
  let q := root ρ
  have he : a z.1 * a z.2 - ρ z.1 = (a z.1-q z.1)*a z.2 +
      q z.1*(a z.2-q z.2) + q z.1*(q z.2-q z.1) := by
    rw [← root_sq u.density hz.1]
    unfold q; ring
  have hl : |q z.2-q z.1| ≤ A * (h*|disp h z|) := by
    rw [← disp_dist u.pos, abs_sub_comm z.1 z.2]
    exact u.smooth.lip _ hz.1 _ hz.2
  have hq : |q z.1| ≤ A := u.smooth.size _ hz.1
  have ha : |a z.2| ≤ A := by rw [abs_of_pos (u.scale.pos _ hz.2)]; exact u.upper _ hz.2
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left ha (abs_nonneg (a z.1-q z.1))
  have h₂ := mul_le_mul_of_nonneg_right hq (abs_nonneg (a z.2-q z.2))
  have h₃ := mul_le_mul hq hl (abs_nonneg _) u.Apos.le
  obtain ⟨hs,_,ht⟩ := losses_parts u.pos ρ a L z
  have h₄ := mul_le_mul_of_nonneg_right ht u.Apos.le
  have h₅ := mul_le_mul_of_nonneg_right hs (show 0 ≤ A^2*|disp h z| by positivity)
  unfold freezeBound
  unfold q at *
  linarith only [h₁,h₂,h₃,h₄,h₅]

omit u in
theorem plan_formula (h : ℝ) (a : ℝ → ℝ) (z : ℝ × ℝ) :
    planDensity h a z = (a z.1 * a z.2) * (G (disp h z)/h) := by
  unfold planDensity CompactKernel.pair gaussian disp
  ring

theorem estimate {K : ℝ → ℝ} (hk : Majorant K) {F : ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (he : ∀ z ∈ seg L ×ˢ seg L, |F z| ≤ s * losses L h ρ a z * (K (disp h z)/h)) :
    |∫ z, F z ∂(dx L).prod (dx L)| ≤ s * (2*A*(∫ r, K r))*h := by
  apply (hk.both_le u.pos (loss_cont u.density u.scale) (fun x _ => loss_nn u.pos L ρ a x) hs he).trans
  have h₁ := mul_le_mul_of_nonneg_right u.error (mul_nonneg hs hk.mass)
  linarith only [h₁]

end Localized
end SinkhornBoundary
