module

public import Formalization.NonAffineSinkhorn.ThreeScales

/-! A fixed-ratio version for testing convergence. The three scales are
on the same fourth-root mesh, so all round counts grow linearly in n. -/
@[expose] public noncomputable section
open Real Set Filter Function Asymptotics
open scoped Topology
namespace NonAffineSinkhorn.Recovery

def shift (n : ℕ) := 256*n + 255

theorem shift_ge (n : ℕ) : n ≤ shift n := by unfold shift; omega

theorem shift_tendsto : Tendsto shift atTop atTop :=
  tendsto_atTop_mono shift_ge tendsto_id

theorem shift_sample (n : ℕ) : 4*sample (shift n) = sample n := by
  have hh : (4*sample (shift n))^4 = sample n ^ 4 := by
    rw [mul_pow,sample_fourth,sample_fourth,shift]
    push_cast
    field_simp
    ring
  have h := sample_pos (shift n)
  exact le_antisymm (le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (sample_pos n).le hh.le)
    (le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity) hh.ge)

theorem sample_rounds (n : ℕ) : Iteration.rounds (sample n) = n+1 := by
  rw [Iteration.rounds,sample_fourth,one_div_one_div,← Nat.cast_add_one,Nat.ceil_natCast]

theorem comparable_rounds (n : ℕ) :
    Iteration.rounds (sample n) = n+1 ∧
    Iteration.rounds (sample (shift n)) = 256*(n+1) ∧
    Iteration.rounds (sample (shift (shift n))) = 65536*(n+1) := by
  rw [sample_rounds,sample_rounds,sample_rounds]
  unfold shift
  exact ⟨rfl,by ring,by ring⟩

def comparable (J : ℝ → ℝ) (n : ℕ) :=
  (J (sample n) - 9*J (sample (shift n)) + 8*J (sample (shift (shift n)))) /
    (120*sample (shift (shift n))^2)

def difference (q : ℕ → ℝ) (n : ℕ) :=
  (32*q n - 18*q (shift n) + q (shift (shift n)))/15

theorem comparable_eq (J : ℝ → ℝ) (w a : ℝ) :
    comparable J = difference (fun n => residual J w a (sample n)) := by
  funext n
  rw [comparable,difference]
  simp only [← shift_sample n,← shift_sample (shift n)]
  have ht := sample_pos (shift (shift n))
  generalize sample (shift (shift n)) = t at ht ⊢
  unfold residual
  rw [four_power (by positivity : 0 < 4*t),four_power ht]
  field_simp
  ring

/-- Inverting the second difference on bounded sequences. The two
off-diagonal coefficients have total absolute value 19, less than 32. -/
theorem difference_iff {q : ℕ → ℝ} (hb : ∃ C, ∀ᶠ n in atTop, |q n| ≤ C) (b : ℝ) :
    Tendsto (difference q) atTop (𝓝 b) ↔ Tendsto q atTop (𝓝 b) := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := hb
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (hC.and (Metric.tendsto_nhds.mp h (δ/2) (half_pos hδ)))
    let S := (fun n => |q n-b|) '' Ici N
    have hn : S.Nonempty := nonempty_Ici.image _
    have hu : BddAbove S := by
      refine ⟨C+|b|,?_⟩
      rintro _ ⟨n,hₙ,rfl⟩
      exact (abs_sub _ _).trans (add_le_add_left (hN n hₙ).1 _)
    have hm (n : ℕ) (hₙ : N ≤ n) : |q n-b| ≤ sSup S := le_csSup hu ⟨n,hₙ,rfl⟩
    have hd : sSup S ≤ (15*(δ/2)+19*sSup S)/32 := by
      apply csSup_le hn
      rintro _ ⟨n,hₙ,rfl⟩
      have hk := (hN n hₙ).2
      rw [Real.dist_eq,difference] at hk
      have hl : N ≤ shift n := le_trans hₙ (shift_ge n)
      rw [abs_le]
      constructor <;> linarith only [abs_lt.mp hk,abs_le.mp (hm _ hl),
        abs_le.mp (hm _ (hl.trans (shift_ge _)))]
    filter_upwards [eventually_ge_atTop N] with n hₙ
    rw [Real.dist_eq]
    exact (hm n hₙ).trans_lt (by linarith only [hd,hδ])
  intro h
  have hs := h.comp shift_tendsto
  have hh := (((h.const_mul 32).sub (hs.const_mul 18)).add (hs.comp shift_tendsto)).div_const 15
  rwa [show (32*b-18*b+b)/15 = b by ring] at hh

theorem comparable_iff {F J : ℝ → ℝ} {w a H : ℝ}
    (hs : (fun t => F t - a*t^(3/2:ℝ)) =O[𝓝[>] (0:ℝ)] (fun t => t^2))
    (hc : ∀ t > 0, |F t + w - J t| ≤ H*t^3) (b : ℝ) :
    Tendsto (comparable J) atTop (𝓝 b) ↔
      Tendsto (fun n => residual F 0 a (sample n)) atTop (𝓝 b) := by
  obtain ⟨C,_,hC⟩ := bounded hs hc
  rw [comparable_eq J w a,difference_iff ⟨C,sample_tendsto.eventually hC⟩]
  have h : Tendsto (fun n => residual F 0 a (sample n) - residual J w a (sample n))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun n => H*sample n) atTop (𝓝 0) := by
      simpa using (sample_tendsto.mono_right nhdsWithin_le_nhds).const_mul H
    apply squeeze_zero_norm' _ hh
    exact .of_forall fun n => by
      rw [norm_eq_abs]
      exact perturbation a (sample_pos n) (hc _ (sample_pos n))
  constructor
  · intro ht
    simpa only [sub_add_cancel,zero_add] using h.add ht
  intro ht
  simpa only [sub_sub_cancel,sub_zero] using ht.sub h

end NonAffineSinkhorn.Recovery
