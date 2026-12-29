module

public import Formalization.NonAffineSinkhorn.Coefficient

/-! Return from the centred costs to the original ε variable. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function
open scoped Topology
namespace NonAffineSinkhorn

def subtract (x y z : ℝ) := x-y/2-z/2

theorem subtract_limits {X Y Z D : ℝ → ℝ} {x y z a b c : ℝ}
    (hd : ∀ h, 0 < h → D (h^2) = h^2 * (X h - Y h/2 - Z h/2))
    (hx : Tendsto (fun h => (X h-h*x)/h^2) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (fun h => (Y h-h*y)/h^2) (𝓝[>] 0) (𝓝 b))
    (hz : Tendsto (fun h => (Z h-h*z)/h^2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun ε => (D ε - subtract x y z * ε^(3/2:ℝ))/ε^2)
      (𝓝[>] 0) (𝓝 (subtract a b c)) := by
  have ht : Tendsto (fun ε => √ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using Slice.small.sqrt,
      Eventually.mono self_mem_nhdsWithin fun _ h => sqrt_pos.mpr h⟩
  apply (((hx.sub (hy.div_const 2)).sub (hz.div_const 2)).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  have h := hd _ (sqrt_pos.mpr hp)
  rw [sq_sqrt hp.le] at h
  rw [comp_apply,h,rpow_div_two_eq_sqrt _ hp.le,rpow_ofNat,subtract,sq_sqrt hp.le,
    pow_succ, sq_sqrt hp.le]
  field_simp
  ring

theorem unique_coefficients {X : ℝ → ℝ} {x y a b : ℝ}
    (hx : Tendsto (fun h => (X h-h*x)/h^2) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (fun h => (X h-h*y)/h^2) (𝓝[>] 0) (𝓝 b)) :
    x = y ∧ a = b := by
  have ht := (hy.sub hx).mul Slice.small
  rw [mul_zero] at ht
  have he : Tendsto (fun _ : ℝ => x-y) (𝓝[>] 0) (𝓝 0) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    field_simp
    ring
  have h : x = y := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)
  subst y
  exact ⟨rfl,tendsto_nhds_unique hx hy⟩

namespace Model.Defining
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {s : Model E} [IsProbabilityMeasure s.μ] {F G f : E → ℝ} {c d : E}

/-- Independence of centre, defining function, and continuous linear frame. -/
theorem independent (H : s.Defining F) (J : s.Defining G)
    (p q : Frame s) (hc : c ∈ interior s.U) (hd : d ∈ interior s.U)
    (hf : ContDiffOn ℝ 1 f s.U) (hc' : Continuous f) (he : ∀ x : s.U, s.f x = f x) :
    s.firstCoeff F f c = s.firstCoeff G f d ∧ p.secondCoeff F f c = q.secondCoeff G f d :=
  unique_coefficients (H.expansion p hc hf hc' he) (J.expansion q hd hf hc' he)

end Model.Defining
end NonAffineSinkhorn
