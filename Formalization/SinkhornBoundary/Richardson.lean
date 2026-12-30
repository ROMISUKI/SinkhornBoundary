module

public import Formalization.SinkhornBoundary.Interval

/-! ## Population extrapolation at a fixed geometric ratio (§6.2) -/

@[expose] public section
noncomputable section

open Real Filter Asymptotics MeasureTheory
open scoped Topology

namespace SinkhornBoundary

def richardson (r α : ℝ) (S : ℝ → ℝ) (ε : ℝ) :=
  (r^α * S ε - S (r*ε))/(r^α - 1)

def richFactor (r α β : ℝ) := (r^α - r^β)/(r^α - 1)

namespace Richardson

variable {r α β γ : ℝ} {S T : ℝ → ℝ}

theorem scale_right (hr : 0 < r) : Tendsto (fun ε => r*ε) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ h => mul_pos hr h⟩
  simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0))).const_mul r

theorem scale_bound (hr : 1 < r) (γ : ℝ) :
    (fun ε : ℝ => (r*ε)^γ) =O[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  have h := (isBigO_refl (fun ε : ℝ => ε^γ) (𝓝[>] 0)).const_mul_left (r^γ)
  apply h.congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Real.mul_rpow (zero_le_one.trans hr.le) (le_of_lt hε)).symm

theorem bigO (hr : 1 < r) (h : S =O[𝓝[>] 0] (fun ε : ℝ => ε^γ)) (α : ℝ) :
    richardson r α S =O[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  have ht := (h.comp_tendsto (scale_right (zero_lt_one.trans hr))).trans (scale_bound hr γ)
  exact (((h.const_mul_left (r^α)).sub ht).const_mul_left (r^α-1)⁻¹).congr_left
    fun ε => by simp only [Function.comp_apply,richardson,div_eq_inv_mul]

theorem littleO (hr : 1 < r) (h : S =o[𝓝[>] 0] (fun ε : ℝ => ε^γ)) (α : ℝ) :
    richardson r α S =o[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  have ht := (h.comp_tendsto (scale_right (zero_lt_one.trans hr))).trans_isBigO (scale_bound hr γ)
  exact (((h.const_mul_left (r^α)).sub ht).const_mul_left (r^α-1)⁻¹).congr_left
    fun ε => by simp only [Function.comp_apply,richardson,div_eq_inv_mul]

theorem sub (r α : ℝ) (S T : ℝ → ℝ) (ε : ℝ) :
    richardson r α (fun t => S t - T t) ε = richardson r α S ε - richardson r α T ε := by
  unfold richardson; ring

theorem power (hr : 1 < r) (ha : 0 < α) (w A β : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    richardson r α (fun t => w + A*t^β) ε = w + (A*richFactor r α β)*ε^β := by
  have hd := (sub_pos.mpr (Real.one_lt_rpow hr ha)).ne'
  rw [richardson,Real.mul_rpow (zero_le_one.trans hr.le) he,richFactor]
  field_simp
  ring

theorem cancel (hr : 1 < r) (ha : 0 < α) (w A : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    richardson r α (fun t => w + A*t^α) ε = w := by
  simp [power hr ha w A α he,richFactor]

theorem one_step (hr : 1 < r) (ha : 0 < α) {w A : ℝ}
    (h : (fun ε => S ε - (w + A*ε^α)) =O[𝓝[>] 0] (fun ε : ℝ => ε^γ)) :
    (fun ε => richardson r α S ε - w) =O[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  apply (bigO hr h α).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [sub, cancel hr ha w A (le_of_lt hε)]

theorem first_error (hr : 1 < r) (ha : 0 < α) (S : ℝ → ℝ) (w A B β : ℝ)
    {ε : ℝ} (he : 0 ≤ ε) :
    richardson r α (fun t => S t - (w + A*t^α + B*t^β)) ε =
      richardson r α S ε - (w + B*richFactor r α β*ε^β) := by
  rw [sub]
  congr 1
  have hc := cancel hr ha w A he
  have hp := power hr ha 0 B β he
  unfold richardson at *
  linear_combination hc + hp

theorem three_scale (hr : 1 < r) (ha : 0 < α) (hb : 0 < β) {w A B : ℝ}
    (h : (fun ε => S ε - (w + A*ε^α + B*ε^β)) =O[𝓝[>] 0] (fun ε : ℝ => ε^γ)) :
    (fun ε => richardson r β (richardson r α S) ε - w) =O[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  apply one_step hr hb (A := B*richFactor r α β)
  apply (bigO hr h α).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact first_error hr ha S w A B β (le_of_lt hε)

/-- The algebraic four-scale implication, with the third term explicit in the hypothesis. -/
theorem four_scale (hr : 1 < r) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) {w A B D : ℝ}
    (h : (fun ε => S ε - (w + A*ε^α + B*ε^β + D*ε^γ)) =o[𝓝[>] 0] (fun ε : ℝ => ε^γ)) :
    (fun ε => richardson r γ (richardson r β (richardson r α S)) ε - w)
      =o[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
  have h₁ : (fun ε => richardson r α S ε -
      (w + B*richFactor r α β*ε^β + D*richFactor r α γ*ε^γ)) =o[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
    apply (littleO hr h α).congr' _ .rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hv := first_error hr ha S w A B β (le_of_lt hε)
    have hp := power hr ha 0 D γ (le_of_lt hε)
    unfold richardson at *
    linear_combination hv - hp
  have h₂ : (fun ε => richardson r β (richardson r α S) ε -
      (w + D*richFactor r α γ*richFactor r β γ*ε^γ)) =o[𝓝[>] 0] (fun ε : ℝ => ε^γ) := by
    apply (littleO hr h₁ β).congr' _ .rfl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact first_error hr hb _ _ _ _ γ (le_of_lt hε)
  apply (littleO hr h₂ γ).congr' _ .rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [sub, cancel hr hc w _ (le_of_lt hε)]

theorem leading (hr : 1 < r) (ha : 0 < α) {w A : ℝ}
    (h : Tendsto (fun ε : ℝ => (S ε - w)/ε^β) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun ε : ℝ => (richardson r α S ε - w)/ε^β)
      (𝓝[>] 0) (𝓝 (A*richFactor r α β)) := by
  have hs := h.comp (scale_right (zero_lt_one.trans hr))
  rw [richFactor,← mul_div_assoc,mul_sub, mul_comm A, mul_comm A]
  apply (((h.const_mul (r^α)).sub (hs.const_mul (r^β))).div_const (r^α-1)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hp := zero_lt_one.trans hr
  have hd := (sub_pos.mpr (Real.one_lt_rpow hr ha)).ne'
  simp only [Function.comp_apply,richardson,Real.mul_rpow hp.le he.le]
  field_simp
  ring

end Richardson

theorem interval_richardson {L R r : ℝ} {f g : ℝ → ℝ} (hr : 1 < r)
    (hL : 0 < L) (hR : 0 < R) (hf : Density volume (seg L) f) (hg : Density volume (seg R) g)
    (hdf : ContDiffOn ℝ 2 f (seg L)) (hdg : ContDiffOn ℝ 2 g (seg R)) (a b : ℝ) :
    let μ := shiftedLaw L f a
    let σ := shiftedLaw R g b
    let S := fun ε => sinkhorn ε μ σ
    let w := (wassersteinSq μ σ).toReal
    ((fun ε => richardson r 2 (richardson r (3/2) S) ε - w) =O[𝓝[>] 0]
      (fun ε : ℝ => ε^((5:ℝ)/2))) ∧
    (¬ (f 0 = g 0 ∧ f L = g R) →
      ∃ A < 0, Tendsto (fun ε => (S ε - w)/ε^((3:ℝ)/2)) (𝓝[>] 0) (𝓝 A) ∧
        0 < richFactor r 2 (3/2) ∧
        Tendsto (fun ε => (richardson r 2 S ε - w)/ε^((3:ℝ)/2))
          (𝓝[>] 0) (𝓝 (A * richFactor r 2 (3/2)))) := by
  obtain ⟨X,q⟩ := quantile_exists hL hf hdf
  obtain ⟨Y,t⟩ := quantile_exists hR hg hdg
  let A := -C * endpointA (traceDensity f X) (traceDensity g Y)
  let B := coefficientB (traceDensity f X) (traceDensity g Y)
  dsimp only
  constructor
  · apply Richardson.three_scale hr (by norm_num) (by norm_num) (A := A) (B := B)
    apply (q.expansion t a b).congr_left
    intro ε
    simp only [A,B,intervalBias,Real.rpow_two]
    ring
  intro hne
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  have hu : 0 < endpointA (traceDensity f X) (traceDensity g Y) :=
    lt_of_le_of_ne (by unfold endpointA; positivity) (Ne.symm (mt (q.endpoint_iff t).mp hne))
  have h := q.limit t a b
  exact ⟨A,mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hu,h,
    div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num)))
      (sub_pos.mpr (Real.one_lt_rpow hr (by norm_num))),
    Richardson.leading hr (by norm_num) (S := fun ε => sinkhorn ε (shiftedLaw L f a)
      (shiftedLaw R g b)) h⟩

end SinkhornBoundary
