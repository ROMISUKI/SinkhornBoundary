module

public import Formalization.NonAffineSinkhorn.Moving
public import Formalization.NonAffineSinkhorn.Stop

/-! Two orders of the inverse midpoint displacement in an actual domain.
The inverse is evaluated only at points belonging to the moving image. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Moving Slice
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Model E}
namespace Frame
variable (p : Frame s) {x : ℝ → s.U} {z u : E} {r y : ℝ → E}

theorem secant (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
    (hr : Tendsto r (𝓝[>] 0) (𝓝 u))
    (hy : ∀ᶠ h in 𝓝[>] (0:ℝ), y h ∈ s.U ∧ p.mid (x h) (y h) = h • r h) :
    Tendsto y (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun h => h⁻¹ • (y h - (x h).val)) (𝓝[>] 0) (𝓝 ((p.A z).symm u)) := by
  let b := (√s.c)⁻¹
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖y h - (x h).val‖ ≤ b*(h*‖r h‖) := by
    filter_upwards [hy,self_mem_nhdsWithin] with h ⟨hm,he⟩ hh
    have hu := p.mid_lower (x h) hm
    rwa [he,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < h from hh)] at hu
  have hc := (small.mul hr.norm).const_mul b
  rw [zero_mul,mul_zero] at hc
  have ht := (squeeze_zero_norm' hb hc).add hx
  simp only [sub_add_cancel,zero_add] at ht
  refine ⟨ht,?_⟩
  obtain ⟨B,hB,hd⟩ := p.delta_bound
  have hk : Tendsto (fun h => h⁻¹ • p.k (x h) (y h)) (𝓝[>] 0) (𝓝 0) := by
    have hm := (small.mul ((hr.norm.const_mul b).pow 2)).const_mul B
    rw [zero_mul,mul_zero] at hm
    apply squeeze_zero_norm' _ hm
    filter_upwards [hy,hb,self_mem_nhdsWithin] with h hy' h₁ hh
    have hh' : 0 < h := hh
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hh',← div_eq_inv_mul,div_le_iff₀ hh']
    apply (hd _ (x h).property _ hy'.1).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hB).trans_eq
      (by ring)
  have ha : Continuous (fun q : E × E => (p.A q.1).symm q.2) :=
    (p.ci.comp continuous_fst).clm_apply continuous_snd
  have hd' := hr.sub hk
  rw [sub_zero] at hd'
  apply ((ha.tendsto (z,u)).comp (hx.prodMk_nhds hd')).congr'
  filter_upwards [hy,self_mem_nhdsWithin] with h ⟨_,he⟩ hh
  change (p.A (x h)).symm (r h - h⁻¹ • p.k (x h) (y h)) = _
  have hi : p.mid (x h) (y h) - p.k (x h) (y h) = p.A (x h) (y h - (x h).val) := by
    unfold mid k Chart.coord Chart.delta
    module
  rw [he] at hi
  apply (p.A (x h)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,map_smul,← hi,smul_sub,
    inv_smul_smul₀ (show 0 < h from hh).ne']

def quadraticMid (z v : E) := (1/2:ℝ) • p.B z ((1/2:ℝ) • Hess s.T z v v)

theorem k_limit (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 z)) {v : E}
    (hv : Tendsto (fun h => h⁻¹ • (y h - (x h).val)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun h => (h^2)⁻¹ • p.k (x h) (y h)) (𝓝[>] 0) (𝓝 (p.quadraticMid z v)) := by
  have ht := Moving.second (h := id) s.smooth hx hy
    (Eventually.mono self_mem_nhdsWithin fun h hh => (show 0 < h from hh).ne') hv
  have hc : Continuous (fun q : E × E => (1/2:ℝ) • p.B q.1 q.2) :=
    ((p.cb.comp continuous_fst).clm_apply continuous_snd).const_smul _
  apply ((hc.tendsto _).comp (hx.prodMk_nhds ht)).congr
  intro h
  simp only [comp_apply,id_eq,(s.deriv _ (x h).property).fderiv,k,Chart.delta]
  rw [map_smul,map_sub,p.factor _ (x h).property]
  module

end Frame
end NonAffineSinkhorn
