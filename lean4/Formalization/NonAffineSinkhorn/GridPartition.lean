module

public import Formalization.NonAffineSinkhorn.AmbientIteration

/-! A common measurable partition for both laws at each positive scale. -/
@[expose] public noncomputable section
open MeasureTheory Set Metric SinkhornBoundary
open scoped Topology
namespace NonAffineSinkhorn
namespace Grid

def radius (ε : ℝ) := ε^3 / (4*(Iteration.rounds ε : ℝ) + 1)

theorem radius_pos {ε : ℝ} (hε : 0 < ε) : 0 < radius ε := by
  unfold radius
  positivity

section
variable {E : Type*} [MetricSpace E]

def budget (U V : Set E) := 8 * diam (closure U ∪ closure V)

theorem squared_error {K : Set E} (hK : Bornology.IsBounded K) {r : ℝ} {P : E → E}
    (hP : ∀ x ∈ K, P x ∈ K ∧ dist (P x) x ≤ r) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    |squaredDist (x,y) - squaredDist (P x,P y)| ≤ 4 * diam K * r := by
  obtain ⟨hx',hdx⟩ := hP x hx
  obtain ⟨hy',hdy⟩ := hP y hy
  have hd : |dist x y - dist (P x) (P y)| ≤ r + r := by
    rw [abs_sub_comm,← Real.dist_eq]
    exact (dist_dist_dist_le _ _ _ _).trans (add_le_add hdx hdy)
  simp only [squaredDist,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  calc
    _ ≤ (diam K + diam K) * (r + r) :=
      mul_le_mul (add_le_add (dist_le_diam_of_mem hK hx hy) (dist_le_diam_of_mem hK hx' hy'))
        hd (abs_nonneg _) (add_nonneg diam_nonneg diam_nonneg)
    _ = _ := by ring

variable [MeasurableSpace E]

/-- Only cells meeting the supports need accurate representatives. -/
def Valid (P : SimpleFunc E E) (U V : Set E) (ε : ℝ) : Prop :=
  ∀ x ∈ closure U ∪ closure V, P x ∈ closure U ∪ closure V ∧ dist (P x) x ≤ radius ε

variable [BorelSpace E] [Zero E]

/-- Select a covering centre by successively assigning the points of each ball. -/
theorem select_centres {s : Set E} (hs : s.Finite) (r : ℝ) :
    ∃ P : SimpleFunc E E, ∀ x, (∃ z ∈ s, x ∈ ball z r) → P x ∈ s ∧ dist (P x) x ≤ r := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    refine ⟨SimpleFunc.const E 0,?_⟩
    rintro x ⟨z,hz,_⟩
    exact (notMem_empty z hz).elim
  | @insert a s _ _ ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨SimpleFunc.piecewise (ball a r) measurableSet_ball (SimpleFunc.const E a) P,?_⟩
    rintro x ⟨z,hz,hxz⟩
    rw [SimpleFunc.piecewise_apply]
    by_cases hx : x ∈ ball a r
    · rw [ite_eq_left hx]
      exact ⟨mem_insert _ _,(dist_comm a x).trans_le (mem_ball.mp hx).le⟩
    rw [ite_eq_right hx]
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact (hx hxz).elim
    obtain ⟨hm,hd⟩ := hP x ⟨z,hz,hxz⟩
    exact ⟨mem_insert_of_mem _ hm,hd⟩

theorem exists_of_compact {U V : Set E} (hK : IsCompact (closure U ∪ closure V))
    {ε : ℝ} (hε : 0 < ε) : ∃ P : SimpleFunc E E, Valid P U V ε := by
  obtain ⟨s,hs,hf,hc⟩ := hK.finite_cover_balls (radius_pos hε)
  obtain ⟨P,hP⟩ := select_centres hf (radius ε)
  refine ⟨P,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hc hx)
  obtain ⟨hm,hd⟩ := hP x ⟨z,hz,hxz⟩
  exact ⟨hs hm,hd⟩

end
end Grid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U V : Set E} {f g : E → ℝ} {ε : ℝ}

theorem Grid.exists (hf : DomainDensity U f) (hg : DomainDensity V g) (hε : 0 < ε) :
    ∃ P : SimpleFunc E E, Grid.Valid P U V ε :=
  Grid.exists_of_compact (hf.bounded.isCompact_closure.union hg.bounded.isCompact_closure) hε

end NonAffineSinkhorn
