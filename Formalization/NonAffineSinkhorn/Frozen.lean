module

public import Formalization.NonAffineSinkhorn.Flux

/-! Freeze the metric on small balls, making each Gaussian slightly narrower
than the chord Gaussian. The perturbation tends to zero with the radius. -/
@[expose] public noncomputable section
open MeasureTheory Real Module Set Filter Function Metric
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open NonAffineSinkhorn.Stream Local Cubes
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Model E} {e : ℝ}
namespace Model

def radius (s : Model E) (e : ℝ) := if 0 < e then e*s.c/(2*(s.K+1:ℝ)) else 1

theorem radius_pos (s : Model E) (e : ℝ) : 0 < s.radius e := by
  have := s.cpos
  unfold radius
  split <;> positivity

theorem radius_limit (s : Model E) : Tendsto s.radius (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t*s.c/(2*(s.K+1:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const
      s.c).div_const (2*(s.K+1:ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [radius, show 0 < t from ht]

theorem slack (s : Model E) (he : 0 < e) : s.K * s.radius e ≤ e*s.c/2 := by
  simp only [radius, he, ↓reduceIte]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*(s.K+1:ℝ))]
  linarith only [mul_pos he s.cpos]

theorem near_chord {z x y : E} (hz : z ∈ s.U)
    (hx : x ∈ s.U ∩ closedBall z (s.radius e)) (hy : y ∈ s.U ∩ closedBall z (s.radius e)) :
    symCost id s.T (x,y) ≤
      ⟪y-x,s.M z (y-x)⟫ + s.K * s.radius e * ‖y-x‖^2 := by
  have hv := s.convex.inter (convex_closedBall z (s.radius e))
  have hb (v : E) (h : v ∈ s.U ∩ closedBall z (s.radius e)) :
      ‖s.M v - s.M z‖ ≤ s.K * s.radius e := by
    rw [← dist_eq_norm]
    exact (s.lipM.dist_le_mul _ h.1 _ hz).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp h.2) s.K.coe_nonneg)
  have hd := hv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (s := s.U ∩ closedBall z (s.radius e)) (f' := s.M)
    (fun v h => (s.deriv v h.1).hasFDerivWithinAt) hb hx hy
  have h := (real_inner_le_norm (y-x) _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  rw [inner_sub_right] at h
  rw [symCost, id_eq, id_eq, ← neg_sub y x, ← neg_sub (s.T y) (s.T x), inner_neg_left,
    inner_neg_right, neg_neg]
  linarith only [h]

end Model

namespace Frame
variable (p : Frame s)

def form (e : ℝ) (z : E) : Form E :=
  (1+e) • ((innerSL ℝ (E := E)).comp (s.M z))

theorem form_eq {z : E} (hz : z ∈ s.U) (u v : E) :
    form (s := s) e z u v = (1+e) * ⟪p.A z u,p.A z v⟫ := by
  change (1+e) * ⟪s.M z u,v⟫ = _
  rw [← p.factor _ hz u, real_inner_comm v, real_inner_comm (p.A z v), p.pair _ hz]

theorem form_symm {z : E} (hz : z ∈ s.U) (u v : E) :
    form (s := s) e z u v = form (s := s) e z v u := by
  change (1+e) * ⟪s.M z u,v⟫ = (1+e) * ⟪s.M z v,u⟫
  rw [← (s.deriv _ hz).fderiv, s.symmetric]

theorem form_gap (he : 0 < e) {z : E} (hz : z ∈ s.U) (h : ℝ) (hh : 0 < h)
    (x : E) (hx : x ∈ s.U ∩ closedBall z (s.radius e)) (r : E)
    (hy : x+h • r ∈ s.U ∩ closedBall z (s.radius e)) :
    -form (s := s) e z r r + symCost id s.T (x,x+h • r)/h^2 ≤ 0-(e*s.c/2)*‖r‖^2 := by
  have hq := s.near_chord hz hx hy
  rw [add_sub_cancel_left, map_smul, real_inner_smul_right, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hh] at hq
  have ht : symCost id s.T (x,x+h • r)/h^2 ≤
      ⟪r,s.M z r⟫ + s.K * s.radius e * ‖r‖^2 := by
    rw [div_le_iff₀ (by positivity : 0 < h^2)]
    linarith only [hq]
  change -((1+e)*⟪s.M z r,r⟫) + _ ≤ _
  rw [real_inner_comm r]
  linarith only [ht, mul_le_mul_of_nonneg_right (s.slack he) (sq_nonneg ‖r‖),
    mul_le_mul_of_nonneg_left (s.elliptic _ hz r) he.le]

theorem quadratic_gap (he : 0 < e) {x z : E} (hx : x ∈ s.U) (hz : z ∈ s.U)
    (h : dist x z ≤ s.radius e) (r : E) :
    ‖p.A x r‖^2 ≤ (1+e) * ‖p.A z r‖^2 := by
  have hd := (s.lipM.dist_le_mul _ hx _ hz).trans
    ((mul_le_mul_of_nonneg_left h s.K.coe_nonneg).trans (s.slack he))
  rw [dist_eq_norm] at hd
  have hb := ((s.M x - s.M z).le_opNorm r).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hu := (real_inner_le_norm r _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [sub_apply, inner_sub_right, p.metric _ hx, p.metric _ hz] at hu
  have hv := mul_le_mul_of_nonneg_left (s.elliptic _ hz r) he.le
  rw [p.metric _ hz] at hv
  linarith only [hu,hv,mul_nonneg he.le (sq_nonneg ‖p.A z r‖)]

variable [Fintype ι] (b : OrthonormalBasis ι ℝ E)

def coefficient (z : E) (i : Idx ι) :=
  (s.d z * s.q z)^2 * weights b (p.multilinear z) i / 6
def polynomial (e : ℝ) (z r : E) :=
  ∑ i, p.coefficient b z i *
    wick ((1+e) * ⟪dirs b i,dirs b i⟫) ((1+e) * ⟪dirs b i,p.A z r⟫)
def frozen (e : ℝ) (z r : E) :=
  p.polynomial b e z r * exp (-((1+e) * ‖p.A z r‖^2))

theorem coefficient_cont (i : Idx ι) : Continuous (fun z => p.coefficient b z i) := by
  have ha := p.continuous_action (b i.1) (b i.2.1)
  have hd := s.cd
  have hq := s.cq
  unfold coefficient weights
  fun_prop

theorem frozen_cont : Continuous (fun z : ℝ × E × E => p.frozen b z.1 z.2.1 z.2.2) := by
  have hc := p.coefficient_cont b
  have hv : Continuous (fun z : ℝ × E × E => p.A z.2.1 z.2.2) :=
    (p.ca.comp (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  unfold frozen polynomial wick
  apply Continuous.mul _ (by fun_prop)
  apply continuous_finsetSum
  intro i _
  exact ((hc i).comp (continuous_fst.comp continuous_snd)).mul (by fun_prop)

theorem frozen_zero {x : E} (hx : x ∈ interior s.U) (r : E) :
    p.frozen b 0 x r = (s.d x * s.q x)^2 * exp (-‖p.A x r‖^2) * W s.φ s.j x r := by
  rw [p.projected_W b hx]
  simp only [frozen, polynomial, coefficient, add_zero, one_mul, Gaussian.projected, Gaussian.H,
    Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [MeasurableSpace E] [BorelSpace E] {g : E → ℝ}

theorem local_flow (a : Mesh s.U (s.radius e) g) (he : 0 < e) (z : E) (hz : z ∈ s.U) :
    ∃ F, Flow s F (fun x r => a.η z x^2 * p.frozen b e z r) := by
  let u (i : Idx ι) := (p.A z).symm (dirs b i)
  let M := form (s := s) e z
  have hm : ∀ i : Idx ι, Flow s (Flow.single M (u i) (a.η z))
      (fun x r => a.η z x^2 * ψ₂ M (u i) r) :=
    fun i => Flow.atom (u i) (a.smooth _) (a.supp _) (half_pos (mul_pos he s.cpos))
      (form_symm hz) (form_gap he hz)
  have eq : (fun x r => a.η z x^2 * p.frozen b e z r) =
      fun x r => ∑ i, p.coefficient b z i * (a.η z x^2 * ψ₂ M (u i) r) := by
    funext x r
    simp only [frozen, polynomial, ψ₂, M, u, p.form_eq hz, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq]
  exact ⟨_, Flow.sum Finset.univ (p.coefficient b z) fun i _ => hm i⟩

theorem mesh_flow (a : Mesh s.U (s.radius e) g) (he : 0 < e) :
    ∃ F, Flow s F (fun x r => a.avg x (fun z => p.frozen b e z r)) := by
  choose! F hf using p.local_flow b a he
  have h := Flow.sum (F := F) (G := fun z x r => a.η z x^2 * p.frozen b e z r)
    a.centers (fun _ => 1) (fun z hz => hf z (a.inside hz))
  simp only [one_mul] at h
  exact ⟨_,h⟩

end Frame
end NonAffineSinkhorn
