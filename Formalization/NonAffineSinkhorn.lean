module

public import Formalization.NonAffineSinkhorn.Cancellation
public import Formalization.NonAffineSinkhorn.FiniteSums
public import Formalization.NonAffineSinkhorn.FixedRatio
public import Formalization.NonAffineSinkhorn.Reciprocity
public import Formalization.NonAffineSinkhorn.Sharpness
public import Formalization.NonAffineSinkhorn.Specializations

/-! The second coefficient of the Sinkhorn bias for smooth non-affine
gradient maps and the obstruction under Lipschitz density regularity.

* `NonAffineSinkhorn.nonaffine_expansion`: little-oh remainder on the open domains.
* `NonAffineSinkhorn.open_cost_eq_lintegral`: both infima with nonnegative integrals.
* `NonAffineSinkhorn.coefficient_integrable`: finiteness of the six integrals.
* `NonAffineSinkhorn.coefficient_reciprocity`: interchange of two admissible sources.
* `NonAffineSinkhorn.matched_limit`: purely interior formula if DT fixes the normals.
* `NonAffineSinkhorn.affine_formula`, `NonAffineSinkhorn.Interval.open_agreement`:
  consistency with the manuscript on the common hypotheses.
* `NonAffineSinkhorn.Radial.lipschitz_obstruction`, `NonAffineSinkhorn.Radial.wave_cluster`:
  a polynomial transport with a nondegenerate interval of second-order limits.
* `NonAffineSinkhorn.lipschitz_cluster_interval`, `NonAffineSinkhorn.lipschitz_singleton_iff`:
  the full cluster set and the existence of a constant second coefficient.
* `NonAffineSinkhorn.Recovery.laws_criterion`, `NonAffineSinkhorn.Grid.criterion`,
  `NonAffineSinkhorn.Grid.cauchy_iff`: tests using the two laws or finite cell sums.
* `NonAffineSinkhorn.Grid.cluster`, `NonAffineSinkhorn.Grid.modulated_expansion`:
  recovery of oscillating remainders under the original Lipschitz hypotheses.

See `NonAffineSinkhorn/Progress.md` for the precise scope and verification commands. -/
