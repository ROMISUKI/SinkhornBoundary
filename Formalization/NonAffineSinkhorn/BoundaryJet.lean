module

public import Formalization.NonAffineSinkhorn.Conormal
public import Formalization.NonAffineSinkhorn.RowVariation

/-! Actual first variation at every regular boundary point for the
normalized defining function. No limit of a row is included in the data. -/
@[expose] public noncomputable section
open Real MeasureTheory Function Set Filter Metric
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn
open Moving Slice

theorem difference_identity {h X Y D W Z f g u k d : ℝ} (hh : h ≠ 0) (hd : d ≠ 0)
    (hf : D*X = f) (hg : d*Y = g) (hu : u = -W*(h*Z-k)) :
    ((-((g-f-u) / h^2) - W*(k/h^2) + (W-D)/h*Z +
      (d-D)/h*(X/h-Z))/d) = (X/h-Z-Y/h)/h := by
  rw [← hf,← hg,hu]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Model E} {F : E → ℝ} {z : E}

namespace Frame
variable (p : Frame s)

def quadraticHeight (F : E → ℝ) (z : E) (a : ℝ) (u : E) :=
  let v := (p.A z).symm u
  let N := p.outer F z
  (-((1/2:ℝ) * Hess F z v v) - ‖p.omega F z‖ * ⟪N,p.quadraticMid z v⟫ +
    fderiv ℝ (s.speed F) z v * (a - ⟪N,u⟫)) / s.speed F z

theorem gradient_mid (F : E → ℝ) (x : s.U) (y r : E) {h : ℝ} (he : p.mid x y = h • r) :
    fderiv ℝ F x (y-x.val) = -‖p.omega F x‖ *
      (h*⟪p.outer F x,r⟫ - ⟪p.outer F x,p.k x y⟫) := by
  have ho : p.A x (y-x.val) = p.mid x y - p.k x y := by
    unfold mid k Chart.coord Chart.delta
    module
  rw [p.omega_deriv,ho,he,inner_sub_right,real_inner_smul_right]

end Frame

namespace Model.Defining
variable (H : s.Defining F) (p : Frame s)
  (he : ∀ x ∈ s.U, s.R x = F x / s.speed F x)
  (hz : z ∈ s.U) (hi : z ∉ interior s.U)
  {x : ℝ → s.U} {a : ℝ}
  (hx : Tendsto (fun h => (x h).val) (𝓝[>] 0) (𝓝 z))
  (ha : Tendsto (fun h => s.R (x h)/h) (𝓝[>] 0) (𝓝 a))
include H he hz hi hx ha

theorem inner_height (r : ℝ → E) (u : E) (hr : Tendsto r (𝓝[>] 0) (𝓝 u))
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), r h ∈ p.region (x h) h) :
    Tendsto (fun h => (s.R (x h)/h - ⟪p.outer F (x h),r h⟫ - p.height (x h) h (r h))/h)
      (𝓝[>] 0) (𝓝 (p.quadraticHeight F z a u)) := by
  let y := fun h => invFunOn (p.mid (x h)) s.U (h • r h)
  have hy : ∀ᶠ h in 𝓝[>] (0:ℝ), y h ∈ s.U ∧ p.mid (x h) (y h) = h • r h := by
    filter_upwards [hm] with h hmem
    exact ⟨invFunOn_mem hmem,invFunOn_eq hmem⟩
  obtain ⟨hy',hv⟩ := p.secant hx hr hy
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), id h ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun h h' => (show 0 < h from h').ne'
  have ht := Moving.second H.smooth hx hy' hh hv
  have hd := Moving.first ((H.speed_at hz).hasStrictFDerivAt_fderiv one_ne_zero) hx hy' hh hv
  have hn := (H.outer_cont p hz hi).tendsto.comp hx
  have hk := hn.inner (𝕜 := ℝ) (p.k_limit hx hy' hv)
  have hs := (H.speed_at hz).continuousAt.tendsto.comp hy'
  have hw := (((p.omega_cont H.smooth).tendsto _).comp hx).norm
  have hv' := hn.inner (𝕜 := ℝ) hr
  have hlim := (((ht.neg.sub (hw.mul hk)).add ((H.norm_gap p he hz hi hx ha).mul hv')).add
    (hd.mul (ha.sub hv'))).div hs (H.speed_pos hz).ne'
  simp only [zero_mul,add_zero,comp_apply,id_eq,real_inner_smul_right,smul_eq_mul,
    ← div_eq_inv_mul] at hlim
  apply hlim.congr'
  filter_upwards [hy,hh] with h ⟨hu,hv₁⟩ hh'
  rw [Pi.div_apply,p.height_eq _ hu hv₁]
  have hf (w : E) (hw : w ∈ s.U) : s.speed F w * s.R w = F w := by
    rw [he _ hw,mul_div_cancel₀ _ (H.speed_pos hw).ne']
  exact difference_identity hh' (H.speed_pos hu).ne' (hf _ (x h).property) (hf _ hu)
    (p.gradient_mid F _ _ _ hv₁)

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem residual_limit (hx' : ∀ᶠ h in 𝓝[>] (0:ℝ), (x h).val ∈ interior s.U) (ha' : 0 < a) :
    Tendsto (fun h => residual s.μ (p.chartP h) (x h)/h) (𝓝[>] 0)
      (𝓝 (Approach.variation s.m (p.outer F z) a (p.quadraticHeight F z a))) := by
  obtain ⟨K,hK,L,hL,hc⟩ := H.controlled p he hz hi hx hx'
  have hA : Approach (fun h => p.outer F (x h)) (fun h => p.region (x h) h)
      (fun h => p.height (x h) h) (fun h => s.R (x h)/h) K L (p.outer F z) a
      (p.quadraticHeight F z a) :=
    ⟨hK,hL,ha',ha,(H.outer_cont p hz hi).tendsto.comp hx,hc,
      hx'.mono fun h h' => p.exits (H.depth p he).zero _ h' h,
      H.inner_height p he hz hi hx ha⟩
  apply (hA.deficit_limit s.profile (.of_forall fun h => p.region_meas _ _)
    (.of_forall fun h => p.height_meas _ _)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [p.deficit_eq (x h) (show 0 < h from hh)]

end Model.Defining
end NonAffineSinkhorn
