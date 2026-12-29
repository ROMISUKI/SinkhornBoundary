module

public import Formalization.NonAffineSinkhorn.Pullback
public import Formalization.NonAffineSinkhorn.SharpGap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! The actual full squared distance, its value on the diagonal graph, and
the centred entropic estimate in common source coordinates. -/
@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace NonAffineSinkhorn

variable {X Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sqCost (p : X → E) (q : Y → E) (z : X × Y) := ‖p z.1 - q z.2‖^2
def bregman (p t : X → E) (φ : X → ℝ) (z : X × X) :=
  2 * (φ z.1 - φ z.2 - ⟪p z.1 - p z.2,t z.2⟫)
def symCost (p t : X → E) (z : X × X) :=
  ⟪p z.1 - p z.2,t z.1 - t z.2⟫
def leftPot (p : X → E) (φ : X → ℝ) (x : X) := ‖p x‖^2 - 2*φ x
def rightPot (p t : X → E) (φ : X → ℝ) (x : X) :=
  ‖t x‖^2 + 2*φ x - 2*⟪p x,t x⟫

theorem cost_split (p t : X → E) (φ : X → ℝ) (z : X × X) :
    sqCost p t z = leftPot p φ z.1 + rightPot p t φ z.2 + bregman p t φ z := by
  unfold sqCost leftPot rightPot bregman
  rw [norm_sub_sq_real, inner_sub_left]
  ring

theorem sym_split (p t : X → E) (φ : X → ℝ) (z : X × X) :
    bregman p t φ z + bregman p t φ z.swap = 2 * symCost p t z := by
  simp only [bregman, symCost, Prod.fst_swap, Prod.snd_swap, inner_sub_left, inner_sub_right]
  ring

theorem midpoint_chord (z t : E) :
    ⟪z,t⟫ = ‖(1/2 : ℝ) • (z + t)‖^2 - ‖(1/2 : ℝ) • (t-z)‖^2 := by
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_add_sq_real, norm_sub_sq_real, real_inner_comm z t]
  ring

def logSym (p t : X → E) (a : X → ℝ) (ε : ℝ) (z : X × X) :=
  a z.1 + a z.2 - symCost p t z / ε

def tilt (p t : X → E) (φ j : X → ℝ) (ε : ℝ) (z : X × X) :=
  (bregman p t φ z - symCost p t z)/ε - (j z.2 - j z.1)/4

theorem tilt_skew (p t : X → E) (φ j : X → ℝ) (ε : ℝ) (z : X × X) :
    tilt p t φ j ε z.swap = -tilt p t φ j ε z := by
  have h := sym_split p t φ z
  have he : symCost p t z.swap = symCost p t z := by
    simp only [symCost, Prod.fst_swap, Prod.snd_swap, inner_sub_left, inner_sub_right]
    ring
  unfold tilt
  rw [he, show bregman p t φ z.swap = 2 * symCost p t z - bregman p t φ z by linarith]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

def trialL (p : X → E) (φ j a : X → ℝ) (ε : ℝ) (x : X) :=
  leftPot p φ x / ε + a x - j x/4
def trialR (p t : X → E) (φ j a : X → ℝ) (ε : ℝ) (x : X) :=
  rightPot p t φ x / ε + a x + j x/4

theorem trial_split (p t : X → E) (φ j a : X → ℝ) (ε : ℝ) (z : X × X) :
    logTrial (sqCost p t) ε (trialL p φ j a ε) (trialR p t φ j a ε) z =
      logSym p t a ε z - tilt p t φ j ε z := by
  unfold logTrial trialL trialR logSym tilt
  rw [cost_split p t φ]
  ring

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

def sinkhorn (μ : Measure X) (ν : Measure Y) (p : X → E) (q : Y → E) (ε : ℝ) :=
  cost μ ν (sqCost p q) ε - cost μ μ (sqCost p p) ε / 2 - cost ν ν (sqCost q q) ε / 2

theorem diagonal_margins (μ : Measure X) :
    Margins μ μ (μ.map fun x => (x,x)) := by
  have h : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
  constructor
  · rw [Measure.map_map measurable_fst h]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd h]
    exact Measure.map_id

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [IsProbabilityMeasure μ] {p t : X → E} {φ j a : X → ℝ}

theorem transport_cert {c : X × X → ℝ} {l r : X → ℝ}
    (hc : Continuous c) (hl : Continuous l) (hr : Continuous r)
    (hbound : ∀ z : X × X, l z.1 + r z.2 ≤ c z)
    (heq : ∀ x, c (x,x) = l x + r x) :
    transport μ μ c = (∫ x, l x ∂μ) + ∫ x, r x ∂μ := by
  have hd : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
  have he : (∫ x, l x ∂μ) + ∫ x, r x ∂μ ∈ transportValues μ μ c := by
    have hm := diagonal_margins μ
    have hp := hm.prob
    refine ⟨_, hm, compact_int hc, ?_⟩
    rw [integral_map hd.aemeasurable hc.aestronglyMeasurable]
    simp_rw [heq, integral_add (compact_int hl) (compact_int hr)]
  have hb : (∫ x, l x ∂μ) + ∫ x, r x ∂μ ∈ lowerBounds (transportValues μ μ c) := by
    rintro _ ⟨ξ,hm,hi,rfl⟩
    have hp := hm.prob
    have i : Integrable (fun z : X × X => l z.1) ξ := compact_int (hl.comp continuous_fst)
    have j : Integrable (fun z : X × X => r z.2) ξ := compact_int (hr.comp continuous_snd)
    have h := integral_mono (i.add j) hi (fun z => hbound z)
    erw [integral_add i j, ← integral_map measurable_fst.aemeasurable hl.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hr.aestronglyMeasurable, hm.fst, hm.snd] at h
    exact h
  exact (csInf_le ⟨_,hb⟩ he).antisymm (le_csInf ⟨_,he⟩ hb)

theorem graph_optimal (hp : Continuous p) (ht : Continuous t) (hφ : Continuous φ)
    (hs : ∀ x y, φ y + ⟪p x - p y,t y⟫ ≤ φ x) :
    transport μ μ (sqCost p t) =
      (∫ x, leftPot p φ x ∂μ) + ∫ x, rightPot p t φ x ∂μ := by
  apply transport_cert (by unfold sqCost; fun_prop)
    (by unfold leftPot; fun_prop) (by unfold rightPot; fun_prop)
  · intro z
    rw [cost_split p t φ, le_add_iff_nonneg_right, bregman]
    linarith [hs z.1 z.2]
  · intro x
    rw [cost_split p t φ]
    simp [bregman]

/-- `a = log v - log ρ / 2 - d log(h √π) / 2`, `j = log det M` in the
application. The result holds for arbitrary continuous amplitudes and gauges. -/
theorem graph_dual (hp : Continuous p) (ht : Continuous t) (hφ : Continuous φ)
    (hs : ∀ x y, φ y + ⟪p x - p y,t y⟫ ≤ φ x)
    (ha : Continuous a) (hj : Continuous j) {ε : ℝ} (hε : 0 < ε) :
    dual μ μ (sqCost p t) ε (trialL p φ j a ε) (trialR p t φ j a ε) =
    transport μ μ (sqCost p t) + ε * (2 * (∫ x, a x ∂μ) + 1 -
      ∫ z, exp (logSym p t a ε z - tilt p t φ j ε z) ∂μ.prod μ) := by
  have l : Integrable (leftPot p φ) μ := compact_int (by unfold leftPot; fun_prop)
  have r : Integrable (rightPot p t φ) μ := compact_int (by unfold rightPot; fun_prop)
  have i := compact_int (μ := μ) ha
  have k := (compact_int (μ := μ) hj).div_const 4
  rw [dual, graph_optimal hp ht hφ hs]
  simp_rw [trial_split]
  unfold trialL trialR
  erw [integral_sub ((l.div_const ε).add i) k, integral_add ((r.div_const ε).add i) k,
    integral_add (l.div_const ε) i, integral_add (r.div_const ε) i, integral_div, integral_div,
    integral_div]
  field_simp
  ring

theorem graph_cost_bound [IsProbabilityMeasure ν] (T : X ≃ᵐ Y) (hT : μ.map T = ν)
    (q : Y → E) (he : q ∘ T = t) (hp : Continuous p) (ht : Continuous t)
    (hφ : Continuous φ) (hs : ∀ x y, φ y + ⟪p x - p y,t y⟫ ≤ φ x)
    (ha : Continuous a) (hj : Continuous j) {ε : ℝ} (hε : 0 < ε)
    {k : X → X → ℝ} (hk : Repair.Average μ k)
    {J : X × X → ℝ} (hJ : Continuous J) (hr : ∀ x, (∫ y, J (x,y) ∂μ) = 0)
    (hc : ∀ x, (∫ y, J (y,x) ∂μ) = 0)
    (hb : ∀ z, |variation μ k (fun z => exp (logSym p t a ε z)) J z| ≤ 1/2) :
    let P := fun z => exp (logSym p t a ε z)
    let V := tilt p t φ j ε
    let L := 2 * (∫ x, a x ∂μ) + 1 - ∫ z, exp (logSym p t a ε z - V z) ∂μ.prod μ
    let Δ := cost μ ν (sqCost p q) ε - transport μ ν (sqCost p q) - ε * L
    0 ≤ Δ ∧ Δ ≤ ε * ∫ z, P z * gapBound (variation μ k P J z) (V z) ∂μ.prod μ := by
  have ep : sqCost p q ∘ right X T = sqCost p t := by rw [← he]; rfl
  have eP : Continuous (fun z => exp (logSym p t a ε z)) := by
    unfold logSym symCost
    fun_prop
  have eS (x y : X) : exp (logSym p t a ε (x,y)) = exp (logSym p t a ε (y,x)) := by
    unfold logSym symCost
    simp only [inner_sub_right, inner_sub_left]
    congr 1
    ring
  have h := repaired_cost (V := tilt p t φ j ε) (c := sqCost p t)
    (u := trialL p φ j a ε) (v := trialR p t φ j a ε)
    hk eP (fun _ => exp_pos _) eS hJ hr hc hb
    (by unfold tilt bregman symCost; fun_prop) (by unfold sqCost; fun_prop) hε
    (by unfold trialL leftPot; fun_prop) (by unfold trialR rightPot; fun_prop)
    (by intro z; rw [trial_split, log_exp])
  rw [graph_dual hp ht hφ hs ha hj hε] at h
  dsimp only
  rw [cost_pullback T hT, transport_pullback μ T hT, ep, sub_sub]
  exact h

end NonAffineSinkhorn
