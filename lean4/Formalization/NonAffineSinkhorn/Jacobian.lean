module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

/-! Second variation of the midpoint Jacobian using *only* a first
variation of the Hessian. The determinant comparison is a two-point limit. -/
@[expose] public noncomputable section
open Matrix Filter Finset Real
open scoped Topology

namespace NonAffineSinkhorn.Jacobian

variable {ι α : Type*} [DecidableEq ι] {l : Filter α}
  {s : α → ℝ}

theorem prod_difference (S : Finset ι) {f g : ι → α → ℝ} {v d : ι → ℝ}
    (hf : ∀ i, Tendsto (f i) l (𝓝 (v i)))
    (hg : ∀ i, Tendsto (g i) l (𝓝 (v i)))
    (hd : ∀ i, Tendsto (fun t => (f i t - g i t) / s t) l (𝓝 (d i))) :
    Tendsto (fun t => ((∏ i ∈ S, f i t) - ∏ i ∈ S, g i t) / s t) l
      (𝓝 (∑ i ∈ S, d i * ∏ j ∈ S.erase i, v j)) := by
  induction S using Finset.induction_on with
  | empty => simp; exact tendsto_const_nhds
  | @insert a S ha ih =>
    have he : (∑ i ∈ S, d i * ∏ j ∈ (insert a S).erase i, v j) =
        v a * ∑ i ∈ S, d i * ∏ j ∈ S.erase i, v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, he]
    have hp := tendsto_finsetProd S (fun i _ => hf i)
    apply ((hd a |>.mul hp).add ((hg a).mul ih)).congr
    intro t
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    ring

variable [Fintype ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

theorem determinant_linear_part (D : Mat ι) :
    (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i, D (σ i) i * ∏ j ∈ univ.erase i, (1 : Mat ι) (σ j) j) = D.trace := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · have id1 (j : ι) : (1 : Mat ι) ((1 : Equiv.Perm ι) j) j = 1 :=
      Matrix.one_apply_eq _
    simp [Matrix.trace, id1]
  · intro σ _ hσ
    suffices (∑ i, D (σ i) i * ∏ j ∈ univ.erase i, (1 : Mat ι) (σ j) j) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hn
      have hi : σ i = i := by
        by_contra h
        exact h (σ.injective (hn (σ i) h))
      apply hσ
      ext j
      change σ j = j
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact hn j hj
    obtain ⟨j, hji, hj⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (by simp [hj]), mul_zero]
  · simp

omit [DecidableEq ι] [Fintype ι] in
theorem entry_limit {F : α → Mat ι} {A : Mat ι} (h : Tendsto F l (𝓝 A)) (i j : ι) :
    Tendsto (fun t => F t i j) l (𝓝 (A i j)) :=
  ((continuous_id.matrix_elem i j).tendsto A).comp h

theorem det_difference {F G : α → Mat ι} {D : Mat ι}
    (hf : Tendsto F l (𝓝 1)) (hg : Tendsto G l (𝓝 1))
    (hd : Tendsto (fun t => (s t)⁻¹ • (F t - G t)) l (𝓝 D)) :
    Tendsto (fun t => ((F t).det - (G t).det) / s t) l (𝓝 D.trace) := by
  have hp (σ : Equiv.Perm ι) := prod_difference (s := s) univ
    (fun i => entry_limit hf (σ i) i) (fun i => entry_limit hg (σ i) i)
    (d := fun i => D (σ i) i) (fun i => by
      simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_inv_mul]
        using entry_limit hd (σ i) i)
  have h := tendsto_finsetSum univ (fun σ _ =>
    (hp σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
  rw [determinant_linear_part] at h
  apply h.congr
  intro t
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  ring

def mid (L : Mat ι) := 1 + (1/2 : ℝ) • (L-1)

def ratio (L : Mat ι) : ℝ := √L.det / (mid L).det

theorem mid_square (L : Mat ι) :
    mid L * mid L - L = (1/4 : ℝ) • ((L-1) * (L-1)) := by
  unfold mid
  rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  module

theorem det_limit {F : α → Mat ι} (hf : Tendsto F l (𝓝 1)) :
    Tendsto (fun t => (F t).det) l (𝓝 1) := by
  simpa [Function.comp_def] using! (continuous_id.matrix_det.tendsto (1 : Mat ι)).comp hf

theorem ratio_limit {L : α → Mat ι} {D : Mat ι}
    (hL : Tendsto L l (𝓝 1))
    (hd : Tendsto (fun t => (s t)⁻¹ • (L t - 1)) l (𝓝 D)) :
    Tendsto (fun t => (1 - ratio (L t)) / (s t)^2) l (𝓝 ((D*D).trace / 8)) := by
  have hm : Tendsto (fun t => mid (L t)) l (𝓝 1) := by
    simpa [mid] using (tendsto_const_nhds (x := (1 : Mat ι))).add
      ((hL.sub (tendsto_const_nhds (x := (1 : Mat ι)))).const_smul (1/2 : ℝ))
  have hmm : Tendsto (fun t => mid (L t) * mid (L t)) l (𝓝 1) := by
    simpa using hm.mul hm
  have hd' : Tendsto (fun t => ((s t)^2)⁻¹ • (mid (L t)*mid (L t) - L t)) l
      (𝓝 ((1/4:ℝ) • (D*D))) := by
    apply ((hd.mul hd).const_smul (1/4:ℝ)).congr
    intro t
    rw [mid_square, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
    simp [sq, mul_comm, mul_assoc]
  have hn := det_difference (s := fun t => (s t)^2) hmm hL hd'
  have h₁ := det_limit hm
  have h₂ := det_limit hL
  have hden := h₁.mul (h₁.add h₂.sqrt)
  have h := hn.div hden (by norm_num)
  rw [Matrix.trace_smul, smul_eq_mul, Real.sqrt_one,
    show (1/4:ℝ) * (D*D).trace / (1*(1+1)) = (D*D).trace/8 by ring] at h
  apply h.congr'
  filter_upwards [h₁.eventually_const_lt zero_lt_one, h₂.eventually_const_lt zero_lt_one]
    with t ht ht'
  simp only [Pi.div_apply, Matrix.det_mul, ratio]
  have hpos := add_pos ht (Real.sqrt_pos.mpr ht')
  rw [div_right_comm]
  congr 1
  field_simp
  nlinarith only [Real.sq_sqrt ht'.le]

end NonAffineSinkhorn.Jacobian
