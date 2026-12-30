module

public import Formalization.SinkhornBoundary.Geometry
public import Formalization.SinkhornBoundary.Hermite

/-! ## Mixed derivatives and exact cancellation of both marginals

The stream potential is a sum of separated products. Each factor only
needs one continuous derivative. Antisymmetrizing the block for `η*k, η`
with an odd primitive gives the additive average in the manuscript.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace SinkhornBoundary

structure Balanced (L : ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn B (seg L ×ˢ seg L)
  skew : ∀ z ∈ seg L ×ˢ seg L, B z.swap = -B z
  rows : ∀ x ∈ seg L, ∫ y, B (x,y) ∂dx L = 0

structure StreamFactor (L : ℝ) (f f' : ℝ → ℝ) : Prop where
  deriv : ∀ x ∈ seg L, HasDerivWithinAt f (f' x) (seg L) x
  cont : ContinuousOn f' (seg L)
  left : f 0 = 0
  right : f L = 0

structure StreamPrimitive (φ φ' φ'' : ℝ → ℝ) : Prop where
  first : ∀ r, HasDerivAt φ (φ' r) r
  second : ∀ r, HasDerivAt φ' (φ'' r) r
  cont : Continuous φ''

theorem hermite_primitive : StreamPrimitive ψ ψ₁ (fun r => H r * G r) :=
  ⟨ψ_deriv, ψ_deriv₂, by unfold H G; fun_prop⟩

def mixedBlock (h : ℝ) (f f' g g' φ φ' φ'' : ℝ → ℝ) (z : ℝ × ℝ) :=
  let r := (z.1-z.2)/h;
  -(f z.1*g z.2)*φ'' r + h*(f z.1*g' z.2 - f' z.1*g z.2)*φ' r +
    h^2*(f' z.1*g' z.2)*φ r

def stream (h : ℝ) (f f' g g' φ φ' φ'' : ℝ → ℝ) (z : ℝ × ℝ) :=
  (mixedBlock h f f' g g' φ φ' φ'' z - mixedBlock h f f' g g' φ φ' φ'' z.swap)/2

variable {L h : ℝ} {f f' g g' φ φ' φ'' : ℝ → ℝ} {B : ℝ × ℝ → ℝ}

theorem Balanced.cols (p : Balanced L B) (y : ℝ) (hy : y ∈ seg L) :
    ∫ x, B (x,y) ∂dx L = 0 := by
  have he : (∫ x, B (x,y) ∂dx L) = ∫ x, -B (y,x) ∂dx L :=
    setIntegral_congr_fun measurableSet_Icc (fun x hx => p.skew (y,x) ⟨hy,hx⟩)
  rw [he, integral_neg, p.rows _ hy, neg_zero]

namespace StreamFactor

variable (u : StreamFactor L f f') (v : StreamFactor L g g') (p : StreamPrimitive φ φ' φ'')

include u in
theorem continuous : ContinuousOn f (seg L) := fun x hx => (u.deriv x hx).continuousWithinAt

include u in
theorem mul {k k' : ℝ → ℝ} (hk : ∀ z ∈ seg L, HasDerivWithinAt k (k' z) (seg L) z)
    (hc : ContinuousOn k' (seg L)) :
    StreamFactor L (fun z => f z*k z) (fun z => f' z*k z + f z*k' z) := by
  have h : ContinuousOn k (seg L) := fun z hz => (hk z hz).continuousWithinAt
  exact ⟨fun z hz => (u.deriv z hz).mul (hk z hz), (u.cont.mul h).add (u.continuous.mul hc),
    by simp [u.left], by simp [u.right]⟩

include u v p

theorem block_cont (h : ℝ) :
    ContinuousOn (mixedBlock h f f' g g' φ φ' φ'') (seg L ×ˢ seg L) := by
  have h₁ : MapsTo Prod.fst (seg L ×ˢ seg L) (seg L) := fun _ hz => hz.1
  have h₂ : MapsTo Prod.snd (seg L ×ˢ seg L) (seg L) := fun _ hz => hz.2
  have hf := u.continuous.comp continuous_fst.continuousOn h₁
  have hf' := u.cont.comp continuous_fst.continuousOn h₁
  have hg := v.continuous.comp continuous_snd.continuousOn h₂
  have hg' := v.cont.comp continuous_snd.continuousOn h₂
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun r => (p.first r).continuousAt
  have hφ' : Continuous φ' := continuous_iff_continuousAt.mpr fun r => (p.second r).continuousAt
  have hr : Continuous (fun z : ℝ × ℝ => (z.1-z.2)/h) := by fun_prop
  exact (((hf.mul hg).neg.mul (p.cont.comp hr).continuousOn).add
    ((continuousOn_const.mul ((hf.mul hg').sub (hf'.mul hg))).mul (hφ'.comp hr).continuousOn)).add
    ((continuousOn_const.mul (hf'.mul hg')).mul (hφ.comp hr).continuousOn)

theorem block_row (hL : 0 < L) (hh : 0 < h) (x : ℝ) (hx : x ∈ seg L) :
    ∫ y, mixedBlock h f f' g g' φ φ' φ'' (x,y) ∂dx L = 0 := by
  let T := fun y => h^2*f' x*(g y*φ ((x-y)/h)) + h*f x*(g y*φ' ((x-y)/h))
  have hc : ContinuousOn (fun y => mixedBlock h f f' g g' φ φ' φ'' (x,y)) (seg L) :=
    (u.block_cont v p h).comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
      (fun _ hy => ⟨hx,hy⟩)
  have hd (y : ℝ) (hy : y ∈ seg L) :
      HasDerivWithinAt T (mixedBlock h f f' g g' φ φ' φ'' (x,y)) (seg L) y := by
    have hr := ((hasDerivAt_id' y).const_sub x).div_const h
    have h₁ := (p.first _).comp y hr
    have h₂ := (p.second _).comp y hr
    have hv := v.deriv y hy
    convert ((hv.mul h₁.hasDerivWithinAt).const_mul (h^2*f' x)).add
      ((hv.mul h₂.hasDerivWithinAt).const_mul (h*f x)) using 1
    · rfl
    · dsimp only [mixedBlock, Function.comp_apply]
      field_simp
      ring
  rw [dx, seg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    seg_ftc hc hd (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)]
  simp [T, v.left, v.right]

theorem block_col (hL : 0 < L) (hh : 0 < h) (y : ℝ) (hy : y ∈ seg L) :
    ∫ x, mixedBlock h f f' g g' φ φ' φ'' (x,y) ∂dx L = 0 := by
  let T := fun x => h^2*g' y*(f x*φ ((x-y)/h)) - h*g y*(f x*φ' ((x-y)/h))
  have hc : ContinuousOn (fun x => mixedBlock h f f' g g' φ φ' φ'' (x,y)) (seg L) :=
    (u.block_cont v p h).comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
      (fun _ hx => ⟨hx,hy⟩)
  have hd (x : ℝ) (hx : x ∈ seg L) :
      HasDerivWithinAt T (mixedBlock h f f' g g' φ φ' φ'' (x,y)) (seg L) x := by
    have hr := ((hasDerivAt_id' x).sub_const y).div_const h
    have h₁ := (p.first _).comp x hr
    have h₂ := (p.second _).comp x hr
    have hu := u.deriv x hx
    convert ((hu.mul h₁.hasDerivWithinAt).const_mul (h^2*g' y)).sub
      ((hu.mul h₂.hasDerivWithinAt).const_mul (h*g y)) using 1
    · rfl
    · dsimp only [mixedBlock, Function.comp_apply]
      field_simp
      ring
  rw [dx, seg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    seg_ftc hc hd (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)]
  simp [T, u.left, u.right]

theorem balanced (hL : 0 < L) (hh : 0 < h) : Balanced L (stream h f f' g g' φ φ' φ'') := by
  have hb := u.block_cont v p h
  have ht := hb.comp continuous_swap.continuousOn
    (show MapsTo Prod.swap (seg L ×ˢ seg L) (seg L ×ˢ seg L) from fun _ hz => ⟨hz.2,hz.1⟩)
  refine ⟨(hb.sub ht).div_const _, fun z _ => ?_, fun x hx => ?_⟩
  · simp only [stream, Prod.swap_swap]
    ring
  · have hi : Integrable (fun y => mixedBlock h f f' g g' φ φ' φ'' (x,y)) (dx L) :=
      (hb.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
        (fun _ hy => ⟨hx,hy⟩)).integrableOn_Icc
    have hj : Integrable (fun y => mixedBlock h f f' g g' φ φ' φ'' (y,x)) (dx L) :=
      (hb.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
        (fun _ hy => ⟨hy,hx⟩)).integrableOn_Icc
    simp only [stream, Prod.swap_prod_mk, integral_div, integral_sub hi hj,
      u.block_row v p hL hh x hx, u.block_col v p hL hh x hx, sub_self, zero_div]

end StreamFactor
end SinkhornBoundary
