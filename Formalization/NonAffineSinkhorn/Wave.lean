module

public import Formalization.NonAffineSinkhorn.Subtraction
public import Formalization.NonAffineSinkhorn.Counterexample

/-! The constant-density control has a second coefficient, so it is
the specified oscillating density that fails, for every leading term. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric
open scoped Topology
namespace NonAffineSinkhorn.Radial
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smooth_flat : ContDiff ℝ 1 (F E flat) ∧ ContDiff ℝ 1 (G E flat) := by
  have h : ContDiff ℝ 1 (root E flat) := by
    unfold root raw
    simp only [flat,zero_mul,add_zero]
    exact contDiff_const
  have hi := (inverse_smooth E).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have ht := h.comp hi
  have hv := (smooth_vol.inv (fun x : E => (vol_pos x).ne')).comp hi
  exact ⟨contDiff_const.mul (h.pow 2),contDiff_const.mul ((ht.mul hv).pow 2)⟩

variable [Nontrivial E]

theorem flat_limit : ∃ A B : ℝ, Tendsto (second E flat A) (𝓝[>] 0) (𝓝 B) := by
  have := probability E flat
  have := cross_prob E flat
  have := target_prob E flat
  have hc : (0:E) ∈ interior (body E) := by
    rw [body,interior_closedBall _ one_ne_zero]
    exact mem_ball_self one_pos
  obtain ⟨hf,hg⟩ := smooth_flat E
  have H := regular_ball E flat
  have J : (cross E flat).Defining (fun x => 1-‖x‖^2) :=
    ⟨H.smooth,H.inside,H.zero,H.regular⟩
  have K : (target E flat).Defining (fun x => 1-‖x‖^2) :=
    ⟨H.smooth,H.inside,H.zero,H.regular⟩
  have hx := J.expansion (crossFrame E flat) hc hf.contDiffOn hf.continuous
    (fun x => congrFun (cross_density E flat) x)
  have hs := H.expansion (euclidean E flat) hc hf.contDiffOn hf.continuous (fun _ => rfl)
  have hy := K.expansion (targetFrame E flat) hc hg.contDiffOn hg.continuous (fun _ => rfl)
  exact ⟨_,_,subtract_limits (D := bias E flat) (fun _ hh => bias_eq E flat hh) hx hs hy⟩

theorem wave_no_limit (A L : ℝ) :
    ¬ Tendsto (second E wave A) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B,M,hf⟩ := flat_limit E
  exact fun hw => incompatible E A B L M hw hf

theorem explicit_counterexample :
    let μ := law E (F E wave)
    let ν := law E (G E wave)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ.map T = ν ∧
      ∀ A B : ℝ, ¬ Tendsto (fun ε : ℝ =>
        (sinkhorn μ ν id id ε - transport μ ν (sqCost id id) - A*ε^(3/2:ℝ))/ε^2)
        (𝓝[>] 0) (𝓝 B) := by
  obtain ⟨hμ,hν,hp⟩ := ambient_push E wave
  refine ⟨hμ,hν,hp,?_⟩
  intro A B
  simp_rw [ambient_bias E wave]
  exact wave_no_limit E A B

end NonAffineSinkhorn.Radial
