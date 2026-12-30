module

public import Formalization.NonAffineSinkhorn.WaveAsymptotics

/-! Exact leading and oscillatory amplitudes for the polynomial map on the ball.
The last theorem states the obstruction with the same little-oh convention as
`nonaffine_expansion`, for the original open-domain laws. -/
@[expose] public noncomputable section
open MeasureTheory Real Set Filter Function Metric Module SinkhornBoundary Asymptotics
open scoped Topology RealInnerProductSpace
namespace NonAffineSinkhorn.Radial
open Trace Cone Body.Gradient
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {x : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem unit_norm (hx : x ∈ frontier (interior (body E))) : ‖x‖ = 1 := by
  rw [body,interior_closedBall _ one_ne_zero,frontier_ball _ one_ne_zero] at hx
  exact mem_sphere_zero_iff_norm.mp hx

theorem unit_normal (hx : x ∈ frontier (interior (body E))) :
    outwardNormal (interior (body E)) x = x := by
  have hr := unit_norm E hx
  have hd : chartGradient (unitBody E).F x = (-2:ℝ) • x := by
    apply ext_inner_right ℝ
    intro w
    rw [chartGradient,InnerProductSpace.toDual_symm_apply]
    change fderiv ℝ (fun z : E => 1-‖z‖^2) x w = _
    rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).fderiv]
    simp [innerSL_apply_apply,inner_add_left,inner_neg_left,two_smul]
  have he := ((unitBody E).outward ((unitBody E).frontier_int ▸ hx)).normal_eq
  change outwardNormal (interior (unitBody E).U) x = x
  rw [he,chartNormal,hd,norm_smul,hr,Real.norm_eq_abs,smul_smul]
  norm_num

theorem unit_defect (hx : x ∈ frontier (interior (body E))) :
    normalDefect (fderiv ℝ T x) (outwardNormal (interior (body E)) x) = 1/9 := by
  have hr := unit_norm E hx
  have hi : x ∈ (unitBody E).U := ((unitBody E).frontier_int ▸ hx :
    x ∈ (unitBody E).U \ interior (unitBody E).U).1
  have he : (fderiv ℝ T x).inverse x = (4/9:ℝ) • x := by
    apply ((polynomial E).model.invertible hi).inverse_apply_eq.mpr
    change x = fderiv ℝ T x ((4/9:ℝ) • x)
    rw [map_smul,normal_stretch hr,smul_smul]
    norm_num
  have hs : √((4:ℝ)/9) = 2/3 := by
    rw [show (4:ℝ)/9 = (2/3)^2 by norm_num,sqrt_sq (by norm_num)]
  rw [normalDefect,normalScale,unit_normal E hx,he,norm_smul,Real.norm_eq_abs,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hr,one_pow,mul_one,mul_one,hs]
  norm_num

theorem ball_weight (u : Dir E) : areaWeight (unitBody E) u = 1 := by
  let X := unitBody E
  have hx : X.tip u ∈ frontier (interior (body E)) := X.frontier_int.symm ▸ X.tip_mem u
  have hn := unit_norm E hx
  have hr : radius X.identity.model X.o u = 1 := by
    change ‖(0:E) + radius X.identity.model X.o u • u.val‖ = 1 at hn
    rwa [zero_add,norm_smul,mem_sphere_zero_iff_norm.mp u.property,mul_one,
      Real.norm_eq_abs,abs_of_pos (radius_pos (s := X.identity.model) X.center u)] at hn
  rw [areaWeight_eq]
  change radius X.identity.model X.o u ^ finrank ℝ E /
    ⟪outwardNormal (interior (body E)) (X.tip u),X.tip u-0⟫ = _
  rw [hr,unit_normal E hx,sub_zero,real_inner_self_eq_norm_sq,hn,one_pow,one_pow,div_one]

variable [Nontrivial E]

theorem ball_area : (surfaceMeasure (interior (body E))).real univ = area E := by
  let X := unitBody E
  obtain ⟨_,w⟩ := X.tube
  have he := X.area_integral (fun _ => 1)
  rw [w.area_eq] at he
  change (surfaceMeasure (interior X.U)).real univ = area E
  simpa only [X,ball_weight E,one_mul,integral_const,smul_eq_mul,mul_one,
    Measure.toSphere_real_apply_univ,area] using he

theorem leading_value (a : Param) : openLead E a = -C * area E / (9 * Z E a) := by
  have he : (fun y => F E a y * normalDefect (fderiv ℝ T y)
      (outwardNormal (interior (body E)) y)) =ᵐ[surfaceMeasure (interior (body E))]
      fun _ => (1/Z E a) * (1/9) := by
    filter_upwards [surface_ae _] with y hy
    have hi : y ∈ body E := ((unitBody E).frontier_int ▸ hy :
      y ∈ (unitBody E).U \ interior (unitBody E).U).1
    rw [unit_defect E hy,show F E a y = raw a y/Z E a from f_eq E a ⟨y,hi⟩]
    simp [raw,depth_eq hi,unit_norm E hy,osc]
  rw [openLead,surfaceCoefficient,integral_congr_ae he,integral_const,ball_area,smul_eq_mul]
  ring

theorem leading_neg (a : Param) : openLead E a < 0 := by
  have hc : 0 < C := lt_trans (by positivity) strict_constants.1
  rw [leading_value]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (area_pos E))
    (mul_pos (by norm_num) (Z_pos E a))

omit [Nontrivial E] in
theorem amplitude_eq : amplitude E = 25 * area E * C₁ / (162 * Z E wave) := by
  have he : moment profile = C₁ := by simp [moment,C₁,logMoment,ν,ray]
  rw [amplitude,oscillation,he]
  ring

theorem wave_not_C1 : ¬ ContDiffOn ℝ 1 (F E wave) (closure (interior (body E))) := by
  intro hd
  obtain ⟨hu,hf,hg,_,_,⟨_,_,p⟩,ho,hp⟩ := wave_data E
  exact surface_remainder_fails E _ (second_order_limit hf hg hu hu p ho hp hd
    ⟨phi,fun _ _ => rfl,fun _ _ => smooth_phi.contDiffAt⟩)

theorem no_expansion (A B : ℝ) :
    ¬ (fun ε => openBias E wave ε - A * ε^(3/2:ℝ) - B * ε^2)
      =o[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  intro h
  have ht := h.tendsto_div_nhds_zero.add_const B
  rw [zero_add] at ht
  apply no_coefficient E A B
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [sub_div,mul_div_cancel_right₀ _ (pow_pos (show 0 < ε from hε) 2).ne',sub_add_cancel]
  rfl

/-- At every positive dimension the original class contains data with
a strictly negative leading coefficient and a bounded, nonconvergent
normalized second remainder. Even changing the leading term cannot help. -/
theorem lipschitz_obstruction :
    let U := interior (body E)
    let f := F E wave
    let g := G E wave
    let μ := SinkhornBoundary.law volume U f
    let η := SinkhornBoundary.law volume U g
    RegularBoundary U ∧ DomainDensity U f ∧ DomainDensity U g ∧
      (∃ K, LipschitzOnWith K f (closure U)) ∧ (∃ K, LipschitzOnWith K g (closure U)) ∧
      (∃ B, GradientMap U phi T (fderiv ℝ T) (3/8) (9/4) B) ∧
      ExtendsPotential U phi ∧ T '' U = U ∧ μ.map T = η ∧
      (¬ ∃ (D : E →L[ℝ] E) (b : E), ∀ x ∈ closure U, T x = D x + b) ∧
      surfaceCoefficient U f (fderiv ℝ T) < 0 ∧
      ((fun ε => euclideanBias ε μ η - surfaceCoefficient U f (fderiv ℝ T) * ε^(3/2:ℝ))
        =O[𝓝[>] (0:ℝ)] (fun ε => ε^2)) ∧
      ∀ A B : ℝ, ¬ (fun ε => euclideanBias ε μ η - A * ε^(3/2:ℝ) - B * ε^2)
        =o[𝓝[>] (0:ℝ)] (fun ε => ε^2) := by
  intro U f g μ η
  obtain ⟨hu,hf,hg,hl,hk,⟨_,b,p⟩,ho,hp⟩ := wave_data E
  have he : closure U = body E := (unitBody E).closure_int
  refine ⟨hu,hf,hg,hl,hk,⟨b,{p with lpos := by norm_num,ell := ?_}⟩,
    ⟨phi,fun _ _ => rfl,fun _ _ => smooth_phi.contDiffAt⟩,ho,hp,?_,leading_neg E wave,wave_bound E,
    no_expansion E⟩
  · intro y hy v
    rw [real_inner_comm]
    exact ⟨elliptic y v,upper (he ▸ hy) v⟩
  rw [he]
  exact nonaffine

end NonAffineSinkhorn.Radial
