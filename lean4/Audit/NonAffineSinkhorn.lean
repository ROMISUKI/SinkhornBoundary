import Formalization.NonAffineSinkhorn

open NonAffineSinkhorn

-- Ambient.lean
#check NonAffineSinkhorn.kl_embedding
#print axioms NonAffineSinkhorn.kl_embedding
#check NonAffineSinkhorn.map_margins
#print axioms NonAffineSinkhorn.map_margins
#check NonAffineSinkhorn.lift_margins
#print axioms NonAffineSinkhorn.lift_margins
#check NonAffineSinkhorn.transport_embed
#print axioms NonAffineSinkhorn.transport_embed
#check NonAffineSinkhorn.cost_embed
#print axioms NonAffineSinkhorn.cost_embed
#check NonAffineSinkhorn.sinkhorn_embed
#print axioms NonAffineSinkhorn.sinkhorn_embed
#check NonAffineSinkhorn.extend_density
#print axioms NonAffineSinkhorn.extend_density

-- AmbientIteration.lean
#check NonAffineSinkhorn.Iteration.alternate
#print axioms NonAffineSinkhorn.Iteration.alternate
#check NonAffineSinkhorn.Iteration.potential
#print axioms NonAffineSinkhorn.Iteration.potential
#check NonAffineSinkhorn.Iteration.value
#print axioms NonAffineSinkhorn.Iteration.value
#check NonAffineSinkhorn.Iteration.raw
#print axioms NonAffineSinkhorn.Iteration.raw
#check NonAffineSinkhorn.Iteration.pull
#print axioms NonAffineSinkhorn.Iteration.pull
#check NonAffineSinkhorn.Iteration.soft_map
#print axioms NonAffineSinkhorn.Iteration.soft_map
#check NonAffineSinkhorn.Iteration.potential_map
#print axioms NonAffineSinkhorn.Iteration.potential_map
#check NonAffineSinkhorn.Iteration.value_map
#print axioms NonAffineSinkhorn.Iteration.value_map
#check NonAffineSinkhorn.Iteration.value_error
#print axioms NonAffineSinkhorn.Iteration.value_error
#check NonAffineSinkhorn.rawBudget
#print axioms NonAffineSinkhorn.rawBudget
#check NonAffineSinkhorn.raw_error
#print axioms NonAffineSinkhorn.raw_error

-- Approximation.lean
#check NonAffineSinkhorn.Stream.wick_bound
#print axioms NonAffineSinkhorn.Stream.wick_bound
#check NonAffineSinkhorn.Frame.polynomial_bound
#print axioms NonAffineSinkhorn.Frame.polynomial_bound
#check NonAffineSinkhorn.Frame.approx
#print axioms NonAffineSinkhorn.Frame.approx
#check NonAffineSinkhorn.Frame.squareError
#print axioms NonAffineSinkhorn.Frame.squareError
#check NonAffineSinkhorn.Frame.approx_cont
#print axioms NonAffineSinkhorn.Frame.approx_cont
#check NonAffineSinkhorn.Frame.approx_limit
#print axioms NonAffineSinkhorn.Frame.approx_limit
#check NonAffineSinkhorn.Frame.error_dom
#print axioms NonAffineSinkhorn.Frame.error_dom
#check NonAffineSinkhorn.Frame.error_meas
#print axioms NonAffineSinkhorn.Frame.error_meas
#check NonAffineSinkhorn.Frame.error_eq
#print axioms NonAffineSinkhorn.Frame.error_eq
#check NonAffineSinkhorn.Frame.error_limit
#print axioms NonAffineSinkhorn.Frame.error_limit
#check NonAffineSinkhorn.Model.approximate_skew
#print axioms NonAffineSinkhorn.Model.approximate_skew

-- Area.lean
#check NonAffineSinkhorn.Body.tip_injective
#print axioms NonAffineSinkhorn.Body.tip_injective
#check NonAffineSinkhorn.Body.area_cont
#print axioms NonAffineSinkhorn.Body.area_cont
#check NonAffineSinkhorn.Body.distance_slope
#print axioms NonAffineSinkhorn.Body.distance_slope
#check NonAffineSinkhorn.Body.tent_ray
#print axioms NonAffineSinkhorn.Body.tent_ray
#check NonAffineSinkhorn.Body.tip_embedding
#print axioms NonAffineSinkhorn.Body.tip_embedding
#check NonAffineSinkhorn.Body.tube
#print axioms NonAffineSinkhorn.Body.tube
#check NonAffineSinkhorn.Body.area_test
#print axioms NonAffineSinkhorn.Body.area_test
#check NonAffineSinkhorn.Body.area_measure
#print axioms NonAffineSinkhorn.Body.area_measure
#check NonAffineSinkhorn.Body.area_integral
#print axioms NonAffineSinkhorn.Body.area_integral
#check NonAffineSinkhorn.Body.Gradient.leading_area
#print axioms NonAffineSinkhorn.Body.Gradient.leading_area

-- Atoms.lean
#check NonAffineSinkhorn.Stream.rescaled_limit
#print axioms NonAffineSinkhorn.Stream.rescaled_limit
#check NonAffineSinkhorn.Stream.cutoff_of_smooth
#print axioms NonAffineSinkhorn.Stream.cutoff_of_smooth
#check NonAffineSinkhorn.Stream.ball_cutoff
#print axioms NonAffineSinkhorn.Stream.ball_cutoff
#check NonAffineSinkhorn.Stream.atom
#print axioms NonAffineSinkhorn.Stream.atom
#check NonAffineSinkhorn.Stream.atom_cont
#print axioms NonAffineSinkhorn.Stream.atom_cont
#check NonAffineSinkhorn.Stream.atom_margins
#print axioms NonAffineSinkhorn.Stream.atom_margins

-- Average.lean
#check NonAffineSinkhorn.Repair.tent
#print axioms NonAffineSinkhorn.Repair.tent
#check NonAffineSinkhorn.Repair.total
#print axioms NonAffineSinkhorn.Repair.total
#check NonAffineSinkhorn.Repair.localAvg
#print axioms NonAffineSinkhorn.Repair.localAvg
#check NonAffineSinkhorn.Repair.tent_cont
#print axioms NonAffineSinkhorn.Repair.tent_cont
#check NonAffineSinkhorn.Repair.total_cont
#print axioms NonAffineSinkhorn.Repair.total_cont
#check NonAffineSinkhorn.Repair.total_lower
#print axioms NonAffineSinkhorn.Repair.total_lower
#check NonAffineSinkhorn.Repair.local_zero
#print axioms NonAffineSinkhorn.Repair.local_zero
#check NonAffineSinkhorn.Repair.local_average
#print axioms NonAffineSinkhorn.Repair.local_average
#check NonAffineSinkhorn.Repair.local_mix_bound
#print axioms NonAffineSinkhorn.Repair.local_mix_bound
#check NonAffineSinkhorn.Repair.local_mix_zero
#print axioms NonAffineSinkhorn.Repair.local_mix_zero
#check NonAffineSinkhorn.Repair.local_control
#print axioms NonAffineSinkhorn.Repair.local_control

-- BalanceGap.lean
#check NonAffineSinkhorn.Iteration.gap_le
#print axioms NonAffineSinkhorn.Iteration.gap_le
#check NonAffineSinkhorn.Iteration.adjusted
#print axioms NonAffineSinkhorn.Iteration.adjusted
#check NonAffineSinkhorn.Iteration.err
#print axioms NonAffineSinkhorn.Iteration.err
#check NonAffineSinkhorn.Iteration.scaled
#print axioms NonAffineSinkhorn.Iteration.scaled
#check NonAffineSinkhorn.Iteration.err_cont
#print axioms NonAffineSinkhorn.Iteration.err_cont
#check NonAffineSinkhorn.Iteration.balance
#print axioms NonAffineSinkhorn.Iteration.balance
#check NonAffineSinkhorn.Iteration.Box.cost_eq
#print axioms NonAffineSinkhorn.Iteration.Box.cost_eq
#check NonAffineSinkhorn.Iteration.Box.lower_score
#print axioms NonAffineSinkhorn.Iteration.Box.lower_score
#check NonAffineSinkhorn.Iteration.Box.opposite
#print axioms NonAffineSinkhorn.Iteration.Box.opposite
#check NonAffineSinkhorn.Iteration.Box.opposite_cont
#print axioms NonAffineSinkhorn.Iteration.Box.opposite_cont
#check NonAffineSinkhorn.Iteration.Box.err_bound
#print axioms NonAffineSinkhorn.Iteration.Box.err_bound
#check NonAffineSinkhorn.Iteration.Box.upper_score
#print axioms NonAffineSinkhorn.Iteration.Box.upper_score

-- BallComparison.lean
#check NonAffineSinkhorn.Radial.scaled_integral
#print axioms NonAffineSinkhorn.Radial.scaled_integral
#check NonAffineSinkhorn.Radial.scaled_target
#print axioms NonAffineSinkhorn.Radial.scaled_target
#check NonAffineSinkhorn.Radial.scaled_cross
#print axioms NonAffineSinkhorn.Radial.scaled_cross
#check NonAffineSinkhorn.Radial.scaled_source
#print axioms NonAffineSinkhorn.Radial.scaled_source
#check NonAffineSinkhorn.Radial.scaled_dest
#print axioms NonAffineSinkhorn.Radial.scaled_dest
#check NonAffineSinkhorn.Radial.nuisance
#print axioms NonAffineSinkhorn.Radial.nuisance
#check NonAffineSinkhorn.Radial.layer_formula
#print axioms NonAffineSinkhorn.Radial.layer_formula
#check NonAffineSinkhorn.Radial.nuisance_limit
#print axioms NonAffineSinkhorn.Radial.nuisance_limit
#check NonAffineSinkhorn.Radial.contrast
#print axioms NonAffineSinkhorn.Radial.contrast
#check NonAffineSinkhorn.Radial.fixedPart
#print axioms NonAffineSinkhorn.Radial.fixedPart
#check NonAffineSinkhorn.Radial.contrast_limit
#print axioms NonAffineSinkhorn.Radial.contrast_limit

-- BallDepth.lean
#check NonAffineSinkhorn.Radial.speed_gap
#print axioms NonAffineSinkhorn.Radial.speed_gap
#check NonAffineSinkhorn.Radial.normal_frame
#print axioms NonAffineSinkhorn.Radial.normal_frame
#check NonAffineSinkhorn.Radial.cross_depth
#print axioms NonAffineSinkhorn.Radial.cross_depth
#check NonAffineSinkhorn.Radial.target_depth
#print axioms NonAffineSinkhorn.Radial.target_depth

-- BallLayer.lean
#check NonAffineSinkhorn.Trace.radial
#print axioms NonAffineSinkhorn.Trace.radial
#check NonAffineSinkhorn.Trace.perturb
#print axioms NonAffineSinkhorn.Trace.perturb
#check NonAffineSinkhorn.Trace.shell
#print axioms NonAffineSinkhorn.Trace.shell
#check NonAffineSinkhorn.Trace.shell_zero
#print axioms NonAffineSinkhorn.Trace.shell_zero
#check NonAffineSinkhorn.Trace.shell_measurable
#print axioms NonAffineSinkhorn.Trace.shell_measurable
#check NonAffineSinkhorn.Trace.radial_bound
#print axioms NonAffineSinkhorn.Trace.radial_bound
#check NonAffineSinkhorn.Trace.shell_bound
#print axioms NonAffineSinkhorn.Trace.shell_bound
#check NonAffineSinkhorn.Trace.shell_slope
#print axioms NonAffineSinkhorn.Trace.shell_slope
#check NonAffineSinkhorn.Trace.shell_limit
#print axioms NonAffineSinkhorn.Trace.shell_limit
#check NonAffineSinkhorn.Trace.area
#print axioms NonAffineSinkhorn.Trace.area
#check NonAffineSinkhorn.Trace.area_pos
#print axioms NonAffineSinkhorn.Trace.area_pos
#check NonAffineSinkhorn.Trace.ball_depth
#print axioms NonAffineSinkhorn.Trace.ball_depth
#check NonAffineSinkhorn.Trace.ballLog
#print axioms NonAffineSinkhorn.Trace.ballLog
#check NonAffineSinkhorn.Trace.ballLog_eq
#print axioms NonAffineSinkhorn.Trace.ballLog_eq
#check NonAffineSinkhorn.Trace.ballSecond
#print axioms NonAffineSinkhorn.Trace.ballSecond
#check NonAffineSinkhorn.Trace.ballDifference
#print axioms NonAffineSinkhorn.Trace.ballDifference
#check NonAffineSinkhorn.Trace.ball_limit
#print axioms NonAffineSinkhorn.Trace.ball_limit
#check NonAffineSinkhorn.Trace.ball_no_limit
#print axioms NonAffineSinkhorn.Trace.ball_no_limit

-- BallLog.lean
#check NonAffineSinkhorn.Radial.log_lip
#print axioms NonAffineSinkhorn.Radial.log_lip
#check NonAffineSinkhorn.Radial.log_shift
#print axioms NonAffineSinkhorn.Radial.log_shift
#check NonAffineSinkhorn.Radial.ideal
#print axioms NonAffineSinkhorn.Radial.ideal
#check NonAffineSinkhorn.Radial.actual
#print axioms NonAffineSinkhorn.Radial.actual
#check NonAffineSinkhorn.Radial.shift
#print axioms NonAffineSinkhorn.Radial.shift
#check NonAffineSinkhorn.Radial.ideal_cont
#print axioms NonAffineSinkhorn.Radial.ideal_cont
#check NonAffineSinkhorn.Radial.actual_cont
#print axioms NonAffineSinkhorn.Radial.actual_cont
#check NonAffineSinkhorn.Radial.depth_difference
#print axioms NonAffineSinkhorn.Radial.depth_difference
#check NonAffineSinkhorn.Radial.shift_decay
#print axioms NonAffineSinkhorn.Radial.shift_decay
#check NonAffineSinkhorn.Radial.shape
#print axioms NonAffineSinkhorn.Radial.shape
#check NonAffineSinkhorn.Radial.avg_ideal
#print axioms NonAffineSinkhorn.Radial.avg_ideal
#check NonAffineSinkhorn.Radial.avg_actual
#print axioms NonAffineSinkhorn.Radial.avg_actual
#check NonAffineSinkhorn.Radial.shift_limit
#print axioms NonAffineSinkhorn.Radial.shift_limit

-- BallModels.lean
#check NonAffineSinkhorn.Radial.vol
#print axioms NonAffineSinkhorn.Radial.vol
#check NonAffineSinkhorn.Radial.vol_pos
#print axioms NonAffineSinkhorn.Radial.vol_pos
#check NonAffineSinkhorn.Radial.smooth_det
#print axioms NonAffineSinkhorn.Radial.smooth_det
#check NonAffineSinkhorn.Radial.smooth_vol
#print axioms NonAffineSinkhorn.Radial.smooth_vol
#check NonAffineSinkhorn.Radial.lip_of_smooth
#print axioms NonAffineSinkhorn.Radial.lip_of_smooth
#check NonAffineSinkhorn.Radial.lip_product
#print axioms NonAffineSinkhorn.Radial.lip_product
#check NonAffineSinkhorn.Radial.root_pos
#print axioms NonAffineSinkhorn.Radial.root_pos
#check NonAffineSinkhorn.Radial.qX
#print axioms NonAffineSinkhorn.Radial.qX
#check NonAffineSinkhorn.Radial.qY
#print axioms NonAffineSinkhorn.Radial.qY
#check NonAffineSinkhorn.Radial.qX_reg
#print axioms NonAffineSinkhorn.Radial.qX_reg
#check NonAffineSinkhorn.Radial.qY_reg
#print axioms NonAffineSinkhorn.Radial.qY_reg
#check NonAffineSinkhorn.Radial.cross
#print axioms NonAffineSinkhorn.Radial.cross
#check NonAffineSinkhorn.Radial.target
#print axioms NonAffineSinkhorn.Radial.target
#check NonAffineSinkhorn.Radial.crossFrame
#print axioms NonAffineSinkhorn.Radial.crossFrame
#check NonAffineSinkhorn.Radial.targetFrame
#print axioms NonAffineSinkhorn.Radial.targetFrame
#check NonAffineSinkhorn.Radial.cross_density
#print axioms NonAffineSinkhorn.Radial.cross_density
#check NonAffineSinkhorn.Radial.target_density
#print axioms NonAffineSinkhorn.Radial.target_density
#check NonAffineSinkhorn.Radial.cross_measure
#print axioms NonAffineSinkhorn.Radial.cross_measure
#check NonAffineSinkhorn.Radial.pushforward
#print axioms NonAffineSinkhorn.Radial.pushforward
#check NonAffineSinkhorn.Radial.cross_prob
#print axioms NonAffineSinkhorn.Radial.cross_prob
#check NonAffineSinkhorn.Radial.target_prob
#print axioms NonAffineSinkhorn.Radial.target_prob

-- BoundaryJet.lean
#check NonAffineSinkhorn.difference_identity
#print axioms NonAffineSinkhorn.difference_identity
#check NonAffineSinkhorn.Frame.quadraticHeight
#print axioms NonAffineSinkhorn.Frame.quadraticHeight
#check NonAffineSinkhorn.Frame.gradient_mid
#print axioms NonAffineSinkhorn.Frame.gradient_mid
#check NonAffineSinkhorn.Model.Defining.inner_height
#print axioms NonAffineSinkhorn.Model.Defining.inner_height
#check NonAffineSinkhorn.Model.Defining.residual_limit
#print axioms NonAffineSinkhorn.Model.Defining.residual_limit

-- Bulk.lean
#check NonAffineSinkhorn.Frame.chartP
#print axioms NonAffineSinkhorn.Frame.chartP
#check NonAffineSinkhorn.Frame.chartP_cont
#print axioms NonAffineSinkhorn.Frame.chartP_cont
#check NonAffineSinkhorn.Frame.chart_sub
#print axioms NonAffineSinkhorn.Frame.chart_sub
#check NonAffineSinkhorn.Frame.boundary
#print axioms NonAffineSinkhorn.Frame.boundary
#check NonAffineSinkhorn.Frame.layer
#print axioms NonAffineSinkhorn.Frame.layer
#check NonAffineSinkhorn.Frame.bulk
#print axioms NonAffineSinkhorn.Frame.bulk
#check NonAffineSinkhorn.Frame.image_row
#print axioms NonAffineSinkhorn.Frame.image_row
#check NonAffineSinkhorn.Frame.defect_eq
#print axioms NonAffineSinkhorn.Frame.defect_eq
#check NonAffineSinkhorn.Frame.defect_limit
#print axioms NonAffineSinkhorn.Frame.defect_limit
#check NonAffineSinkhorn.Frame.bulk_limit
#print axioms NonAffineSinkhorn.Frame.bulk_limit

-- Cancellation.lean
#check NonAffineSinkhorn.Body.Gradient.self_log_zero
#print axioms NonAffineSinkhorn.Body.Gradient.self_log_zero
#check NonAffineSinkhorn.Body.Gradient.matched_mean
#print axioms NonAffineSinkhorn.Body.Gradient.matched_mean
#check NonAffineSinkhorn.Body.Gradient.matched_wall
#print axioms NonAffineSinkhorn.Body.Gradient.matched_wall
#check NonAffineSinkhorn.Body.Gradient.matched_surface
#print axioms NonAffineSinkhorn.Body.Gradient.matched_surface
#check NonAffineSinkhorn.Body.self_wall
#print axioms NonAffineSinkhorn.Body.self_wall
#check NonAffineSinkhorn.interiorCoefficient
#print axioms NonAffineSinkhorn.interiorCoefficient
#check NonAffineSinkhorn.boundary_cancellation
#print axioms NonAffineSinkhorn.boundary_cancellation
#check NonAffineSinkhorn.second_eq_interior
#print axioms NonAffineSinkhorn.second_eq_interior
#check NonAffineSinkhorn.matched_limit
#print axioms NonAffineSinkhorn.matched_limit

-- Centered.lean
#check NonAffineSinkhorn.ent
#print axioms NonAffineSinkhorn.ent
#check NonAffineSinkhorn.ent_weighted
#print axioms NonAffineSinkhorn.ent_weighted
#check NonAffineSinkhorn.centered
#print axioms NonAffineSinkhorn.centered
#check NonAffineSinkhorn.amplitude
#print axioms NonAffineSinkhorn.amplitude
#check NonAffineSinkhorn.massDefect
#print axioms NonAffineSinkhorn.massDefect
#check NonAffineSinkhorn.gradEnergy
#print axioms NonAffineSinkhorn.gradEnergy
#check NonAffineSinkhorn.quadraticValue
#print axioms NonAffineSinkhorn.quadraticValue
#check NonAffineSinkhorn.expError
#print axioms NonAffineSinkhorn.expError
#check NonAffineSinkhorn.self_transport
#print axioms NonAffineSinkhorn.self_transport
#check NonAffineSinkhorn.centered_subtraction
#print axioms NonAffineSinkhorn.centered_subtraction
#check NonAffineSinkhorn.amplitude_ent
#print axioms NonAffineSinkhorn.amplitude_ent
#check NonAffineSinkhorn.symmetric_mass
#print axioms NonAffineSinkhorn.symmetric_mass
#check NonAffineSinkhorn.tilt_mass
#print axioms NonAffineSinkhorn.tilt_mass
#check NonAffineSinkhorn.mismatch
#print axioms NonAffineSinkhorn.mismatch
#check NonAffineSinkhorn.errorBudget
#print axioms NonAffineSinkhorn.errorBudget
#check NonAffineSinkhorn.domination
#print axioms NonAffineSinkhorn.domination
#check NonAffineSinkhorn.variation_small
#print axioms NonAffineSinkhorn.variation_small
#check NonAffineSinkhorn.gap_budget
#print axioms NonAffineSinkhorn.gap_budget
#check NonAffineSinkhorn.trialP
#print axioms NonAffineSinkhorn.trialP
#check NonAffineSinkhorn.centered_bound
#print axioms NonAffineSinkhorn.centered_bound

-- Chart.lean
#check NonAffineSinkhorn.Chart.coord
#print axioms NonAffineSinkhorn.Chart.coord
#check NonAffineSinkhorn.Chart.delta
#print axioms NonAffineSinkhorn.Chart.delta
#check NonAffineSinkhorn.Chart.slope
#print axioms NonAffineSinkhorn.Chart.slope
#check NonAffineSinkhorn.Chart.relative
#print axioms NonAffineSinkhorn.Chart.relative
#check NonAffineSinkhorn.Chart.correction
#print axioms NonAffineSinkhorn.Chart.correction
#check NonAffineSinkhorn.Chart.chord_identity
#print axioms NonAffineSinkhorn.Chart.chord_identity
#check NonAffineSinkhorn.Chart.coord_gap
#print axioms NonAffineSinkhorn.Chart.coord_gap
#check NonAffineSinkhorn.Chart.injective
#print axioms NonAffineSinkhorn.Chart.injective
#check NonAffineSinkhorn.Chart.coord_derivative
#print axioms NonAffineSinkhorn.Chart.coord_derivative
#check NonAffineSinkhorn.Chart.slope_nondegenerate
#print axioms NonAffineSinkhorn.Chart.slope_nondegenerate
#check NonAffineSinkhorn.Chart.det_factor
#print axioms NonAffineSinkhorn.Chart.det_factor
#check NonAffineSinkhorn.Chart.slope_factor
#print axioms NonAffineSinkhorn.Chart.slope_factor
#check NonAffineSinkhorn.Chart.correction_formula
#print axioms NonAffineSinkhorn.Chart.correction_formula
#check NonAffineSinkhorn.Chart.chart_area
#print axioms NonAffineSinkhorn.Chart.chart_area

-- Chord.lean
#check NonAffineSinkhorn.Chord.chain_quotient
#print axioms NonAffineSinkhorn.Chord.chain_quotient
#check NonAffineSinkhorn.Chord.log_det
#print axioms NonAffineSinkhorn.Chord.log_det
#check NonAffineSinkhorn.Chord.trapezoid
#print axioms NonAffineSinkhorn.Chord.trapezoid
#check NonAffineSinkhorn.Chord.second_chord
#print axioms NonAffineSinkhorn.Chord.second_chord
#check NonAffineSinkhorn.Chord.even_product
#print axioms NonAffineSinkhorn.Chord.even_product
#check NonAffineSinkhorn.Chord.midpoint_limit
#print axioms NonAffineSinkhorn.Chord.midpoint_limit
#check NonAffineSinkhorn.Chord.ray_deriv
#print axioms NonAffineSinkhorn.Chord.ray_deriv
#check NonAffineSinkhorn.Chord.skew_limit
#print axioms NonAffineSinkhorn.Chord.skew_limit
#check NonAffineSinkhorn.Chord.tilt_limit
#print axioms NonAffineSinkhorn.Chord.tilt_limit

-- Closed.lean
#check NonAffineSinkhorn.Body.Gradient.crossWall
#print axioms NonAffineSinkhorn.Body.Gradient.crossWall
#check NonAffineSinkhorn.Body.Gradient.targetWall
#print axioms NonAffineSinkhorn.Body.Gradient.targetWall
#check NonAffineSinkhorn.Body.Gradient.interiorTerm
#print axioms NonAffineSinkhorn.Body.Gradient.interiorTerm
#check NonAffineSinkhorn.Body.Gradient.radialTerm
#print axioms NonAffineSinkhorn.Body.Gradient.radialTerm
#check NonAffineSinkhorn.Body.Gradient.cross_evaluation
#print axioms NonAffineSinkhorn.Body.Gradient.cross_evaluation
#check NonAffineSinkhorn.Body.Gradient.radial_eq
#print axioms NonAffineSinkhorn.Body.Gradient.radial_eq
#check NonAffineSinkhorn.Body.Gradient.targetTerm
#print axioms NonAffineSinkhorn.Body.Gradient.targetTerm
#check NonAffineSinkhorn.Body.Gradient.closedCoefficient
#print axioms NonAffineSinkhorn.Body.Gradient.closedCoefficient
#check NonAffineSinkhorn.Body.Gradient.target_evaluation
#print axioms NonAffineSinkhorn.Body.Gradient.target_evaluation
#check NonAffineSinkhorn.Body.Gradient.target_eq
#print axioms NonAffineSinkhorn.Body.Gradient.target_eq
#check NonAffineSinkhorn.Body.Gradient.closed_eq
#print axioms NonAffineSinkhorn.Body.Gradient.closed_eq
#check NonAffineSinkhorn.Body.Gradient.closed_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.closed_expansion

-- Cluster.lean
#check NonAffineSinkhorn.surfaceRatio
#print axioms NonAffineSinkhorn.surfaceRatio
#check NonAffineSinkhorn.surfaceRatio_continuousOn
#print axioms NonAffineSinkhorn.surfaceRatio_continuousOn
#check NonAffineSinkhorn.surfaceRatio_bounded
#print axioms NonAffineSinkhorn.surfaceRatio_bounded
#check NonAffineSinkhorn.lipschitz_cluster
#print axioms NonAffineSinkhorn.lipschitz_cluster
#check NonAffineSinkhorn.lipschitz_cluster_interval
#print axioms NonAffineSinkhorn.lipschitz_cluster_interval
#check NonAffineSinkhorn.lipschitz_cluster_with_lead
#print axioms NonAffineSinkhorn.lipschitz_cluster_with_lead
#check NonAffineSinkhorn.lipschitz_expansion_iff
#print axioms NonAffineSinkhorn.lipschitz_expansion_iff
#check NonAffineSinkhorn.lipschitz_singleton_iff
#print axioms NonAffineSinkhorn.lipschitz_singleton_iff

-- ClusterCost.lean
#check NonAffineSinkhorn.euclideanCost_le_scale
#print axioms NonAffineSinkhorn.euclideanCost_le_scale
#check NonAffineSinkhorn.euclideanCost_continuousOn
#print axioms NonAffineSinkhorn.euclideanCost_continuousOn
#check NonAffineSinkhorn.open_cost_continuousOn
#print axioms NonAffineSinkhorn.open_cost_continuousOn
#check NonAffineSinkhorn.open_bias_continuousOn
#print axioms NonAffineSinkhorn.open_bias_continuousOn

-- ClusterInterval.lean
#check NonAffineSinkhorn.right_cluster_iff
#print axioms NonAffineSinkhorn.right_cluster_iff
#check NonAffineSinkhorn.leading_of_second_limit
#print axioms NonAffineSinkhorn.leading_of_second_limit
#check NonAffineSinkhorn.second_remainder_iff
#print axioms NonAffineSinkhorn.second_remainder_iff

-- Coefficient.lean
#check NonAffineSinkhorn.Model.firstCoeff
#print axioms NonAffineSinkhorn.Model.firstCoeff
#check NonAffineSinkhorn.Frame.surfaceCoeff
#print axioms NonAffineSinkhorn.Frame.surfaceCoeff
#check NonAffineSinkhorn.Frame.secondCoeff
#print axioms NonAffineSinkhorn.Frame.secondCoeff
#check NonAffineSinkhorn.Model.Defining.layer_limit
#print axioms NonAffineSinkhorn.Model.Defining.layer_limit
#check NonAffineSinkhorn.Model.Defining.expansion_at_depth
#print axioms NonAffineSinkhorn.Model.Defining.expansion_at_depth
#check NonAffineSinkhorn.Model.Defining.expansion
#print axioms NonAffineSinkhorn.Model.Defining.expansion

-- Comparable.lean
#check NonAffineSinkhorn.Recovery.shift
#print axioms NonAffineSinkhorn.Recovery.shift
#check NonAffineSinkhorn.Recovery.shift_ge
#print axioms NonAffineSinkhorn.Recovery.shift_ge
#check NonAffineSinkhorn.Recovery.shift_tendsto
#print axioms NonAffineSinkhorn.Recovery.shift_tendsto
#check NonAffineSinkhorn.Recovery.shift_sample
#print axioms NonAffineSinkhorn.Recovery.shift_sample
#check NonAffineSinkhorn.Recovery.sample_rounds
#print axioms NonAffineSinkhorn.Recovery.sample_rounds
#check NonAffineSinkhorn.Recovery.comparable_rounds
#print axioms NonAffineSinkhorn.Recovery.comparable_rounds
#check NonAffineSinkhorn.Recovery.comparable
#print axioms NonAffineSinkhorn.Recovery.comparable
#check NonAffineSinkhorn.Recovery.difference
#print axioms NonAffineSinkhorn.Recovery.difference
#check NonAffineSinkhorn.Recovery.comparable_eq
#print axioms NonAffineSinkhorn.Recovery.comparable_eq
#check NonAffineSinkhorn.Recovery.difference_iff
#print axioms NonAffineSinkhorn.Recovery.difference_iff
#check NonAffineSinkhorn.Recovery.comparable_iff
#print axioms NonAffineSinkhorn.Recovery.comparable_iff

-- Compatibility.lean
#check NonAffineSinkhorn.epsilon_unique
#print axioms NonAffineSinkhorn.epsilon_unique
#check NonAffineSinkhorn.Interval.agrees
#print axioms NonAffineSinkhorn.Interval.agrees
#check NonAffineSinkhorn.Interval.two_terms
#print axioms NonAffineSinkhorn.Interval.two_terms
#check NonAffineSinkhorn.Interval.agreement
#print axioms NonAffineSinkhorn.Interval.agreement

-- Concentration.lean
#check NonAffineSinkhorn.Body.tip
#print axioms NonAffineSinkhorn.Body.tip
#check NonAffineSinkhorn.Body.rayPoint
#print axioms NonAffineSinkhorn.Body.rayPoint
#check NonAffineSinkhorn.Body.inward
#print axioms NonAffineSinkhorn.Body.inward
#check NonAffineSinkhorn.Body.levelRate
#print axioms NonAffineSinkhorn.Body.levelRate
#check NonAffineSinkhorn.Body.boundary_reg
#print axioms NonAffineSinkhorn.Body.boundary_reg
#check NonAffineSinkhorn.Body.tip_mem
#print axioms NonAffineSinkhorn.Body.tip_mem
#check NonAffineSinkhorn.Body.level_pos
#print axioms NonAffineSinkhorn.Body.level_pos
#check NonAffineSinkhorn.Body.level_lower
#print axioms NonAffineSinkhorn.Body.level_lower
#check NonAffineSinkhorn.Body.level_slope
#print axioms NonAffineSinkhorn.Body.level_slope
#check NonAffineSinkhorn.Body.distance_lower
#print axioms NonAffineSinkhorn.Body.distance_lower
#check NonAffineSinkhorn.Body.thin_limit
#print axioms NonAffineSinkhorn.Body.thin_limit

-- ConeLayer.lean
#check NonAffineSinkhorn.Cone.lead
#print axioms NonAffineSinkhorn.Cone.lead
#check NonAffineSinkhorn.Cone.leading
#print axioms NonAffineSinkhorn.Cone.leading
#check NonAffineSinkhorn.Cone.correction
#print axioms NonAffineSinkhorn.Cone.correction
#check NonAffineSinkhorn.Cone.poly_exp_int
#print axioms NonAffineSinkhorn.Cone.poly_exp_int
#check NonAffineSinkhorn.Cone.lead_int
#print axioms NonAffineSinkhorn.Cone.lead_int
#check NonAffineSinkhorn.Cone.density
#print axioms NonAffineSinkhorn.Cone.density
#check NonAffineSinkhorn.Cone.density_integral
#print axioms NonAffineSinkhorn.Cone.density_integral
#check NonAffineSinkhorn.Cone.density_cont
#print axioms NonAffineSinkhorn.Cone.density_cont
#check NonAffineSinkhorn.Cone.error_eq
#print axioms NonAffineSinkhorn.Cone.error_eq
#check NonAffineSinkhorn.Model.Defining.error_limit
#print axioms NonAffineSinkhorn.Model.Defining.error_limit

-- Connection.lean
#check NonAffineSinkhorn.Slice.trace_split
#print axioms NonAffineSinkhorn.Slice.trace_split
#check NonAffineSinkhorn.metric_trace
#print axioms NonAffineSinkhorn.metric_trace
#check NonAffineSinkhorn.Body.Gradient.inverse_right
#print axioms NonAffineSinkhorn.Body.Gradient.inverse_right
#check NonAffineSinkhorn.Body.Gradient.logdet_at
#print axioms NonAffineSinkhorn.Body.Gradient.logdet_at
#check NonAffineSinkhorn.Body.Gradient.jacobi_trace
#print axioms NonAffineSinkhorn.Body.Gradient.jacobi_trace
#check NonAffineSinkhorn.Body.Gradient.connection
#print axioms NonAffineSinkhorn.Body.Gradient.connection
#check NonAffineSinkhorn.Body.Gradient.connection_trace
#print axioms NonAffineSinkhorn.Body.Gradient.connection_trace
#check NonAffineSinkhorn.Body.Gradient.hess_comm
#print axioms NonAffineSinkhorn.Body.Gradient.hess_comm
#check NonAffineSinkhorn.Body.Gradient.cubic_sym
#print axioms NonAffineSinkhorn.Body.Gradient.cubic_sym

-- Conormal.lean
#check NonAffineSinkhorn.Frame.omega
#print axioms NonAffineSinkhorn.Frame.omega
#check NonAffineSinkhorn.Frame.outer
#print axioms NonAffineSinkhorn.Frame.outer
#check NonAffineSinkhorn.Frame.omega_cont
#print axioms NonAffineSinkhorn.Frame.omega_cont
#check NonAffineSinkhorn.Frame.omega_deriv
#print axioms NonAffineSinkhorn.Frame.omega_deriv
#check NonAffineSinkhorn.Frame.omega_sq
#print axioms NonAffineSinkhorn.Frame.omega_sq
#check NonAffineSinkhorn.Model.Defining.speed_at
#print axioms NonAffineSinkhorn.Model.Defining.speed_at
#check NonAffineSinkhorn.Model.Defining.omega_on
#print axioms NonAffineSinkhorn.Model.Defining.omega_on
#check NonAffineSinkhorn.Model.Defining.outer_cont
#print axioms NonAffineSinkhorn.Model.Defining.outer_cont
#check NonAffineSinkhorn.Model.Defining.outer_plane
#print axioms NonAffineSinkhorn.Model.Defining.outer_plane
#check NonAffineSinkhorn.Model.Defining.norm_gap
#print axioms NonAffineSinkhorn.Model.Defining.norm_gap
#check NonAffineSinkhorn.Model.Defining.controlled
#print axioms NonAffineSinkhorn.Model.Defining.controlled

-- Contraction.lean
#check NonAffineSinkhorn.Cubes.normSq
#print axioms NonAffineSinkhorn.Cubes.normSq
#check NonAffineSinkhorn.Cubes.traceNormSq
#print axioms NonAffineSinkhorn.Cubes.traceNormSq
#check NonAffineSinkhorn.Cubes.swap_sum
#print axioms NonAffineSinkhorn.Cubes.swap_sum
#check NonAffineSinkhorn.Cubes.contract
#print axioms NonAffineSinkhorn.Cubes.contract
#check NonAffineSinkhorn.Cubes.norm_eq
#print axioms NonAffineSinkhorn.Cubes.norm_eq
#check NonAffineSinkhorn.Cubes.trace_eq
#print axioms NonAffineSinkhorn.Cubes.trace_eq
#check NonAffineSinkhorn.Cubes.evenPart
#print axioms NonAffineSinkhorn.Cubes.evenPart
#check NonAffineSinkhorn.Cubes.oddPart
#print axioms NonAffineSinkhorn.Cubes.oddPart
#check NonAffineSinkhorn.Cubes.odd_integral
#print axioms NonAffineSinkhorn.Cubes.odd_integral
#check NonAffineSinkhorn.Cubes.even_integral
#print axioms NonAffineSinkhorn.Cubes.even_integral

-- Counterexample.lean
#check NonAffineSinkhorn.Radial.upper
#print axioms NonAffineSinkhorn.Radial.upper
#check NonAffineSinkhorn.Radial.normal_stretch
#print axioms NonAffineSinkhorn.Radial.normal_stretch
#check NonAffineSinkhorn.Radial.regular_ball
#print axioms NonAffineSinkhorn.Radial.regular_ball
#check NonAffineSinkhorn.Radial.F
#print axioms NonAffineSinkhorn.Radial.F
#check NonAffineSinkhorn.Radial.G
#print axioms NonAffineSinkhorn.Radial.G
#check NonAffineSinkhorn.Radial.law
#print axioms NonAffineSinkhorn.Radial.law
#check NonAffineSinkhorn.Radial.density_regular
#print axioms NonAffineSinkhorn.Radial.density_regular
#check NonAffineSinkhorn.Radial.laws
#print axioms NonAffineSinkhorn.Radial.laws
#check NonAffineSinkhorn.Radial.ambient_push
#print axioms NonAffineSinkhorn.Radial.ambient_push
#check NonAffineSinkhorn.Radial.ambient_bias
#print axioms NonAffineSinkhorn.Radial.ambient_bias
#check NonAffineSinkhorn.Radial.counterexample
#print axioms NonAffineSinkhorn.Radial.counterexample

-- Cubes.lean
#check NonAffineSinkhorn.Cubes.Tri
#print axioms NonAffineSinkhorn.Cubes.Tri
#check NonAffineSinkhorn.Cubes.Idx
#print axioms NonAffineSinkhorn.Cubes.Idx
#check NonAffineSinkhorn.Cubes.direction
#print axioms NonAffineSinkhorn.Cubes.direction
#check NonAffineSinkhorn.Cubes.signs
#print axioms NonAffineSinkhorn.Cubes.signs
#check NonAffineSinkhorn.Cubes.seven
#print axioms NonAffineSinkhorn.Cubes.seven
#check NonAffineSinkhorn.Cubes.diag
#print axioms NonAffineSinkhorn.Cubes.diag
#check NonAffineSinkhorn.Cubes.symmetric
#print axioms NonAffineSinkhorn.Cubes.symmetric
#check NonAffineSinkhorn.Cubes.polar
#print axioms NonAffineSinkhorn.Cubes.polar
#check NonAffineSinkhorn.Cubes.dirs
#print axioms NonAffineSinkhorn.Cubes.dirs
#check NonAffineSinkhorn.Cubes.weights
#print axioms NonAffineSinkhorn.Cubes.weights
#check NonAffineSinkhorn.Cubes.diagonal
#print axioms NonAffineSinkhorn.Cubes.diagonal
#check NonAffineSinkhorn.Cubes.op
#print axioms NonAffineSinkhorn.Cubes.op
#check NonAffineSinkhorn.Cubes.op_eval
#print axioms NonAffineSinkhorn.Cubes.op_eval
#check NonAffineSinkhorn.Cubes.expansion
#print axioms NonAffineSinkhorn.Cubes.expansion
#check NonAffineSinkhorn.Cubes.op_trace
#print axioms NonAffineSinkhorn.Cubes.op_trace
#check NonAffineSinkhorn.Cubes.op_square
#print axioms NonAffineSinkhorn.Cubes.op_square
#check NonAffineSinkhorn.Cubes.projected
#print axioms NonAffineSinkhorn.Cubes.projected
#check NonAffineSinkhorn.Cubes.pure
#print axioms NonAffineSinkhorn.Cubes.pure

-- Curvature.lean
#check NonAffineSinkhorn.Curvature.bend
#print axioms NonAffineSinkhorn.Curvature.bend
#check NonAffineSinkhorn.Curvature.mean
#print axioms NonAffineSinkhorn.Curvature.mean
#check NonAffineSinkhorn.Curvature.bend_cont
#print axioms NonAffineSinkhorn.Curvature.bend_cont
#check NonAffineSinkhorn.Curvature.bend_bound
#print axioms NonAffineSinkhorn.Curvature.bend_bound
#check NonAffineSinkhorn.Curvature.bend_integral
#print axioms NonAffineSinkhorn.Curvature.bend_integral
#check NonAffineSinkhorn.Curvature.A
#print axioms NonAffineSinkhorn.Curvature.A
#check NonAffineSinkhorn.Curvature.density
#print axioms NonAffineSinkhorn.Curvature.density
#check NonAffineSinkhorn.Curvature.slope
#print axioms NonAffineSinkhorn.Curvature.slope
#check NonAffineSinkhorn.Curvature.density_deriv
#print axioms NonAffineSinkhorn.Curvature.density_deriv
#check NonAffineSinkhorn.Curvature.slope_dom
#print axioms NonAffineSinkhorn.Curvature.slope_dom
#check NonAffineSinkhorn.Curvature.slope_majorant
#print axioms NonAffineSinkhorn.Curvature.slope_majorant
#check NonAffineSinkhorn.Curvature.defect
#print axioms NonAffineSinkhorn.Curvature.defect
#check NonAffineSinkhorn.Curvature.graph_derivative
#print axioms NonAffineSinkhorn.Curvature.graph_derivative

-- Deep.lean
#check NonAffineSinkhorn.Local.profile_quad
#print axioms NonAffineSinkhorn.Local.profile_quad
#check NonAffineSinkhorn.Local.flat_deep
#print axioms NonAffineSinkhorn.Local.flat_deep

-- Defining.lean
#check NonAffineSinkhorn.Model.Defining
#print axioms NonAffineSinkhorn.Model.Defining
#check NonAffineSinkhorn.Model.speedSq
#print axioms NonAffineSinkhorn.Model.speedSq
#check NonAffineSinkhorn.Model.speed
#print axioms NonAffineSinkhorn.Model.speed
#check NonAffineSinkhorn.Model.invertible
#print axioms NonAffineSinkhorn.Model.invertible
#check NonAffineSinkhorn.Model.speed_sq_smooth
#print axioms NonAffineSinkhorn.Model.speed_sq_smooth
#check NonAffineSinkhorn.Frame.covector_apply
#print axioms NonAffineSinkhorn.Frame.covector_apply
#check NonAffineSinkhorn.Frame.speed_sq_eq
#print axioms NonAffineSinkhorn.Frame.speed_sq_eq
#check NonAffineSinkhorn.Model.Defining.speed_pos
#print axioms NonAffineSinkhorn.Model.Defining.speed_pos
#check NonAffineSinkhorn.Model.Defining.speed_smooth
#print axioms NonAffineSinkhorn.Model.Defining.speed_smooth
#check NonAffineSinkhorn.Model.Defining.speed_min
#print axioms NonAffineSinkhorn.Model.Defining.speed_min
#check NonAffineSinkhorn.Model.Defining.depth_exists
#print axioms NonAffineSinkhorn.Model.Defining.depth_exists
#check NonAffineSinkhorn.Model.Defining.taylor
#print axioms NonAffineSinkhorn.Model.Defining.taylor
#check NonAffineSinkhorn.Model.Defining.normal
#print axioms NonAffineSinkhorn.Model.Defining.normal

-- Dirichlet.lean
#check NonAffineSinkhorn.Local.wgt
#print axioms NonAffineSinkhorn.Local.wgt
#check NonAffineSinkhorn.Local.gradKernel
#print axioms NonAffineSinkhorn.Local.gradKernel
#check NonAffineSinkhorn.Local.gradLimit
#print axioms NonAffineSinkhorn.Local.gradLimit
#check NonAffineSinkhorn.Local.sym_limit
#print axioms NonAffineSinkhorn.Local.sym_limit
#check NonAffineSinkhorn.Local.grad_limit
#print axioms NonAffineSinkhorn.Local.grad_limit
#check NonAffineSinkhorn.Local.grad_bound
#print axioms NonAffineSinkhorn.Local.grad_bound
#check NonAffineSinkhorn.Local.grad_pair_limit
#print axioms NonAffineSinkhorn.Local.grad_pair_limit
#check NonAffineSinkhorn.Local.jac
#print axioms NonAffineSinkhorn.Local.jac
#check NonAffineSinkhorn.Local.jac_pos
#print axioms NonAffineSinkhorn.Local.jac_pos
#check NonAffineSinkhorn.Local.gaussian_change
#print axioms NonAffineSinkhorn.Local.gaussian_change
#check NonAffineSinkhorn.Local.covector
#print axioms NonAffineSinkhorn.Local.covector
#check NonAffineSinkhorn.Local.grad_integral
#print axioms NonAffineSinkhorn.Local.grad_integral
#check NonAffineSinkhorn.Local.dirichlet_limit
#print axioms NonAffineSinkhorn.Local.dirichlet_limit

-- Divergence.lean
#check NonAffineSinkhorn.Radial.bias
#print axioms NonAffineSinkhorn.Radial.bias
#check NonAffineSinkhorn.Radial.self_g
#print axioms NonAffineSinkhorn.Radial.self_g
#check NonAffineSinkhorn.Radial.bias_eq
#print axioms NonAffineSinkhorn.Radial.bias_eq
#check NonAffineSinkhorn.Radial.layers
#print axioms NonAffineSinkhorn.Radial.layers
#check NonAffineSinkhorn.Radial.bulk
#print axioms NonAffineSinkhorn.Radial.bulk
#check NonAffineSinkhorn.Radial.bias_limit
#print axioms NonAffineSinkhorn.Radial.bias_limit
#check NonAffineSinkhorn.Radial.crossErr
#print axioms NonAffineSinkhorn.Radial.crossErr
#check NonAffineSinkhorn.Radial.targetErr
#print axioms NonAffineSinkhorn.Radial.targetErr
#check NonAffineSinkhorn.Radial.frame_fields
#print axioms NonAffineSinkhorn.Radial.frame_fields
#check NonAffineSinkhorn.Radial.cross_fields
#print axioms NonAffineSinkhorn.Radial.cross_fields
#check NonAffineSinkhorn.Radial.cross_same
#print axioms NonAffineSinkhorn.Radial.cross_same
#check NonAffineSinkhorn.Radial.target_same
#print axioms NonAffineSinkhorn.Radial.target_same
#check NonAffineSinkhorn.Radial.crossErr_cont
#print axioms NonAffineSinkhorn.Radial.crossErr_cont
#check NonAffineSinkhorn.Radial.cross_compare
#print axioms NonAffineSinkhorn.Radial.cross_compare
#check NonAffineSinkhorn.Radial.target_compare
#print axioms NonAffineSinkhorn.Radial.target_compare

-- DomainCenter.lean
#check NonAffineSinkhorn.Body.centered_domain
#print axioms NonAffineSinkhorn.Body.centered_domain
#check NonAffineSinkhorn.Body.source_entropy
#print axioms NonAffineSinkhorn.Body.source_entropy
#check NonAffineSinkhorn.Body.self_value
#print axioms NonAffineSinkhorn.Body.self_value
#check NonAffineSinkhorn.Body.Gradient.target_entropy
#print axioms NonAffineSinkhorn.Body.Gradient.target_entropy
#check NonAffineSinkhorn.Body.Gradient.image_value
#print axioms NonAffineSinkhorn.Body.Gradient.image_value
#check NonAffineSinkhorn.Body.Gradient.cross_value
#print axioms NonAffineSinkhorn.Body.Gradient.cross_value

-- DomainExpansion.lean
#check NonAffineSinkhorn.Body.self_first
#print axioms NonAffineSinkhorn.Body.self_first
#check NonAffineSinkhorn.Body.self_expansion
#print axioms NonAffineSinkhorn.Body.self_expansion
#check NonAffineSinkhorn.Body.Gradient.metricPerimeter
#print axioms NonAffineSinkhorn.Body.Gradient.metricPerimeter
#check NonAffineSinkhorn.Body.Gradient.cross_first
#print axioms NonAffineSinkhorn.Body.Gradient.cross_first
#check NonAffineSinkhorn.Body.Gradient.cross_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.cross_expansion
#check NonAffineSinkhorn.Body.Gradient.image_first
#print axioms NonAffineSinkhorn.Body.Gradient.image_first
#check NonAffineSinkhorn.Body.Gradient.target_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.target_expansion

-- DomainLaw.lean
#check NonAffineSinkhorn.bias_eq_euclidean
#print axioms NonAffineSinkhorn.bias_eq_euclidean
#check NonAffineSinkhorn.open_law
#print axioms NonAffineSinkhorn.open_law
#check NonAffineSinkhorn.domain_of_closed
#print axioms NonAffineSinkhorn.domain_of_closed
#check NonAffineSinkhorn.Body.law_eq
#print axioms NonAffineSinkhorn.Body.law_eq
#check NonAffineSinkhorn.Body.domain_density
#print axioms NonAffineSinkhorn.Body.domain_density
#check NonAffineSinkhorn.Body.closure_int
#print axioms NonAffineSinkhorn.Body.closure_int
#check NonAffineSinkhorn.Body.Gradient.gradient_map
#print axioms NonAffineSinkhorn.Body.Gradient.gradient_map

-- Elliptic.lean
#check NonAffineSinkhorn.Chord.strong_scalar
#print axioms NonAffineSinkhorn.Chord.strong_scalar
#check NonAffineSinkhorn.Chord.cubic_scalar
#print axioms NonAffineSinkhorn.Chord.cubic_scalar
#check NonAffineSinkhorn.Chord.path
#print axioms NonAffineSinkhorn.Chord.path
#check NonAffineSinkhorn.Chord.path_mem
#print axioms NonAffineSinkhorn.Chord.path_mem
#check NonAffineSinkhorn.Chord.chord_deriv
#print axioms NonAffineSinkhorn.Chord.chord_deriv
#check NonAffineSinkhorn.Chord.bregman_lower
#print axioms NonAffineSinkhorn.Chord.bregman_lower
#check NonAffineSinkhorn.Chord.sym_lower
#print axioms NonAffineSinkhorn.Chord.sym_lower
#check NonAffineSinkhorn.Chord.skew_bound
#print axioms NonAffineSinkhorn.Chord.skew_bound

-- Energy.lean
#check NonAffineSinkhorn.Model.momentFn
#print axioms NonAffineSinkhorn.Model.momentFn
#check NonAffineSinkhorn.Model.moment
#print axioms NonAffineSinkhorn.Model.moment
#check NonAffineSinkhorn.Model.limitMoment
#print axioms NonAffineSinkhorn.Model.limitMoment
#check NonAffineSinkhorn.Model.moment_cont
#print axioms NonAffineSinkhorn.Model.moment_cont
#check NonAffineSinkhorn.Model.moment_eq
#print axioms NonAffineSinkhorn.Model.moment_eq
#check NonAffineSinkhorn.Model.moment_limit
#print axioms NonAffineSinkhorn.Model.moment_limit
#check NonAffineSinkhorn.Model.mass_limit
#print axioms NonAffineSinkhorn.Model.mass_limit
#check NonAffineSinkhorn.Model.tilt_limit
#print axioms NonAffineSinkhorn.Model.tilt_limit
#check NonAffineSinkhorn.Model.exp_error_eq
#print axioms NonAffineSinkhorn.Model.exp_error_eq
#check NonAffineSinkhorn.Model.exp_error_limit
#print axioms NonAffineSinkhorn.Model.exp_error_limit
#check NonAffineSinkhorn.Model.grad_eq
#print axioms NonAffineSinkhorn.Model.grad_eq
#check NonAffineSinkhorn.Model.grad_limit
#print axioms NonAffineSinkhorn.Model.grad_limit
#check NonAffineSinkhorn.Model.projected_second
#print axioms NonAffineSinkhorn.Model.projected_second

-- Entropy.lean
#check NonAffineSinkhorn.Margins
#print axioms NonAffineSinkhorn.Margins
#check NonAffineSinkhorn.Margins.prob
#print axioms NonAffineSinkhorn.Margins.prob
#check NonAffineSinkhorn.FinitePlan
#print axioms NonAffineSinkhorn.FinitePlan
#check NonAffineSinkhorn.objective
#print axioms NonAffineSinkhorn.objective
#check NonAffineSinkhorn.values
#print axioms NonAffineSinkhorn.values
#check NonAffineSinkhorn.cost
#print axioms NonAffineSinkhorn.cost
#check NonAffineSinkhorn.logTrial
#print axioms NonAffineSinkhorn.logTrial
#check NonAffineSinkhorn.dual
#print axioms NonAffineSinkhorn.dual
#check NonAffineSinkhorn.gap
#print axioms NonAffineSinkhorn.gap
#check NonAffineSinkhorn.gap_eq
#print axioms NonAffineSinkhorn.gap_eq
#check NonAffineSinkhorn.gap_nonneg
#print axioms NonAffineSinkhorn.gap_nonneg
#check NonAffineSinkhorn.product_plan
#print axioms NonAffineSinkhorn.product_plan
#check NonAffineSinkhorn.values_nonempty
#print axioms NonAffineSinkhorn.values_nonempty
#check NonAffineSinkhorn.FinitePlan.trial_integral
#print axioms NonAffineSinkhorn.FinitePlan.trial_integral
#check NonAffineSinkhorn.dual_gap
#print axioms NonAffineSinkhorn.dual_gap
#check NonAffineSinkhorn.dual_lower
#print axioms NonAffineSinkhorn.dual_lower
#check NonAffineSinkhorn.dual_le_cost
#print axioms NonAffineSinkhorn.dual_le_cost
#check NonAffineSinkhorn.cost_sandwich
#print axioms NonAffineSinkhorn.cost_sandwich

-- Estimate.lean
#check NonAffineSinkhorn.Model.value
#print axioms NonAffineSinkhorn.Model.value
#check NonAffineSinkhorn.Model.quad
#print axioms NonAffineSinkhorn.Model.quad
#check NonAffineSinkhorn.Model.value_bound
#print axioms NonAffineSinkhorn.Model.value_bound
#check NonAffineSinkhorn.Frame.remainder
#print axioms NonAffineSinkhorn.Frame.remainder
#check NonAffineSinkhorn.Frame.remainder_limit
#print axioms NonAffineSinkhorn.Frame.remainder_limit
#check NonAffineSinkhorn.Frame.cost_estimate
#print axioms NonAffineSinkhorn.Frame.cost_estimate

-- Even.lean
#check NonAffineSinkhorn.Frame.ray
#print axioms NonAffineSinkhorn.Frame.ray
#check NonAffineSinkhorn.Frame.coeff
#print axioms NonAffineSinkhorn.Frame.coeff
#check NonAffineSinkhorn.Frame.evenSlope
#print axioms NonAffineSinkhorn.Frame.evenSlope
#check NonAffineSinkhorn.Frame.evenKernel
#print axioms NonAffineSinkhorn.Frame.evenKernel
#check NonAffineSinkhorn.Frame.evenLimit
#print axioms NonAffineSinkhorn.Frame.evenLimit
#check NonAffineSinkhorn.Frame.ray_smooth
#print axioms NonAffineSinkhorn.Frame.ray_smooth
#check NonAffineSinkhorn.Frame.ray_eq
#print axioms NonAffineSinkhorn.Frame.ray_eq
#check NonAffineSinkhorn.Frame.delta_small
#print axioms NonAffineSinkhorn.Frame.delta_small
#check NonAffineSinkhorn.Frame.matrix_slope
#print axioms NonAffineSinkhorn.Frame.matrix_slope
#check NonAffineSinkhorn.Frame.slope_limit
#print axioms NonAffineSinkhorn.Frame.slope_limit
#check NonAffineSinkhorn.Frame.scalar_bound
#print axioms NonAffineSinkhorn.Frame.scalar_bound
#check NonAffineSinkhorn.Frame.slope_bound
#print axioms NonAffineSinkhorn.Frame.slope_bound
#check NonAffineSinkhorn.Frame.kernel_limit
#print axioms NonAffineSinkhorn.Frame.kernel_limit
#check NonAffineSinkhorn.Frame.even_integral
#print axioms NonAffineSinkhorn.Frame.even_integral

-- Exit.lean
#check NonAffineSinkhorn.Slice.exit_segment
#print axioms NonAffineSinkhorn.Slice.exit_segment
#check NonAffineSinkhorn.Slice.control_of_exit
#print axioms NonAffineSinkhorn.Slice.control_of_exit
#check NonAffineSinkhorn.Frame.mid
#print axioms NonAffineSinkhorn.Frame.mid
#check NonAffineSinkhorn.Frame.region
#print axioms NonAffineSinkhorn.Frame.region
#check NonAffineSinkhorn.Frame.height
#print axioms NonAffineSinkhorn.Frame.height
#check NonAffineSinkhorn.Frame.mid_smooth
#print axioms NonAffineSinkhorn.Frame.mid_smooth
#check NonAffineSinkhorn.Frame.mid_interior
#print axioms NonAffineSinkhorn.Frame.mid_interior
#check NonAffineSinkhorn.Frame.height_eq
#print axioms NonAffineSinkhorn.Frame.height_eq
#check NonAffineSinkhorn.Frame.exits
#print axioms NonAffineSinkhorn.Frame.exits

-- Expansion.lean
#check NonAffineSinkhorn.ExtendsPotential
#print axioms NonAffineSinkhorn.ExtendsPotential
#check NonAffineSinkhorn.prob_law
#print axioms NonAffineSinkhorn.prob_law
#check NonAffineSinkhorn.source_expansion
#print axioms NonAffineSinkhorn.source_expansion
#check NonAffineSinkhorn.domain_limits
#print axioms NonAffineSinkhorn.domain_limits
#check NonAffineSinkhorn.second_order_limit
#print axioms NonAffineSinkhorn.second_order_limit
#check NonAffineSinkhorn.nonaffine_expansion
#print axioms NonAffineSinkhorn.nonaffine_expansion

-- Extended.lean
#check NonAffineSinkhorn.Carried
#print axioms NonAffineSinkhorn.Carried
#check NonAffineSinkhorn.carried_cost
#print axioms NonAffineSinkhorn.carried_cost
#check NonAffineSinkhorn.all_cost
#print axioms NonAffineSinkhorn.all_cost
#check NonAffineSinkhorn.all_transport
#print axioms NonAffineSinkhorn.all_transport
#check NonAffineSinkhorn.extendedBias
#print axioms NonAffineSinkhorn.extendedBias
#check NonAffineSinkhorn.extended_eq
#print axioms NonAffineSinkhorn.extended_eq
#check NonAffineSinkhorn.Body.carried
#print axioms NonAffineSinkhorn.Body.carried
#check NonAffineSinkhorn.Body.Gradient.image_carried
#print axioms NonAffineSinkhorn.Body.Gradient.image_carried
#check NonAffineSinkhorn.Body.Gradient.extended_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.extended_expansion

-- Extension.lean
#check NonAffineSinkhorn.extend_potential
#print axioms NonAffineSinkhorn.extend_potential
#check NonAffineSinkhorn.extend_depth
#print axioms NonAffineSinkhorn.extend_depth
#check NonAffineSinkhorn.lift_gradient
#print axioms NonAffineSinkhorn.lift_gradient
#check NonAffineSinkhorn.lift_body
#print axioms NonAffineSinkhorn.lift_body
#check NonAffineSinkhorn.Body.Gradient.inverse_on
#print axioms NonAffineSinkhorn.Body.Gradient.inverse_on
#check NonAffineSinkhorn.Body.Gradient.target_differentiable
#print axioms NonAffineSinkhorn.Body.Gradient.target_differentiable

-- FiniteSums.lean
#check NonAffineSinkhorn.Grid.Admissible
#print axioms NonAffineSinkhorn.Grid.Admissible
#check NonAffineSinkhorn.Grid.sums
#print axioms NonAffineSinkhorn.Grid.sums
#check NonAffineSinkhorn.Grid.admissible_exists
#print axioms NonAffineSinkhorn.Grid.admissible_exists
#check NonAffineSinkhorn.Grid.error
#print axioms NonAffineSinkhorn.Grid.error
#check NonAffineSinkhorn.Grid.accurate
#print axioms NonAffineSinkhorn.Grid.accurate
#check NonAffineSinkhorn.Grid.geometric_limit
#print axioms NonAffineSinkhorn.Grid.geometric_limit
#check NonAffineSinkhorn.Grid.modulated_expansion
#print axioms NonAffineSinkhorn.Grid.modulated_expansion
#check NonAffineSinkhorn.Grid.cluster
#print axioms NonAffineSinkhorn.Grid.cluster
#check NonAffineSinkhorn.Grid.criterion
#print axioms NonAffineSinkhorn.Grid.criterion
#check NonAffineSinkhorn.Grid.cauchy_iff
#print axioms NonAffineSinkhorn.Grid.cauchy_iff
#check NonAffineSinkhorn.Radial.wave_finite_sums
#print axioms NonAffineSinkhorn.Radial.wave_finite_sums

-- FixedRatio.lean
#check NonAffineSinkhorn.doubling_iff
#print axioms NonAffineSinkhorn.doubling_iff
#check NonAffineSinkhorn.fixedRatio
#print axioms NonAffineSinkhorn.fixedRatio
#check NonAffineSinkhorn.fixed_ratio_eq
#print axioms NonAffineSinkhorn.fixed_ratio_eq
#check NonAffineSinkhorn.fixed_ratio_criterion
#print axioms NonAffineSinkhorn.fixed_ratio_criterion

-- Flux.lean
#check NonAffineSinkhorn.Stream.scalar_flux
#print axioms NonAffineSinkhorn.Stream.scalar_flux
#check NonAffineSinkhorn.Flow
#print axioms NonAffineSinkhorn.Flow
#check NonAffineSinkhorn.Flow.sum
#print axioms NonAffineSinkhorn.Flow.sum
#check NonAffineSinkhorn.Flow.single
#print axioms NonAffineSinkhorn.Flow.single
#check NonAffineSinkhorn.Flow.atom
#print axioms NonAffineSinkhorn.Flow.atom

-- Formula.lean
#check NonAffineSinkhorn.Hessian.logDet
#print axioms NonAffineSinkhorn.Hessian.logDet
#check NonAffineSinkhorn.Hessian.logVol
#print axioms NonAffineSinkhorn.Hessian.logVol
#check NonAffineSinkhorn.Hessian.relative
#print axioms NonAffineSinkhorn.Hessian.relative
#check NonAffineSinkhorn.Hessian.dual
#print axioms NonAffineSinkhorn.Hessian.dual
#check NonAffineSinkhorn.Hessian.cubic
#print axioms NonAffineSinkhorn.Hessian.cubic
#check NonAffineSinkhorn.Hessian.cubicNormSq
#print axioms NonAffineSinkhorn.Hessian.cubicNormSq
#check NonAffineSinkhorn.Hessian.bulk
#print axioms NonAffineSinkhorn.Hessian.bulk
#check NonAffineSinkhorn.Hessian.normal
#print axioms NonAffineSinkhorn.Hessian.normal
#check NonAffineSinkhorn.Hessian.mean
#print axioms NonAffineSinkhorn.Hessian.mean
#check NonAffineSinkhorn.Hessian.wall
#print axioms NonAffineSinkhorn.Hessian.wall
#check NonAffineSinkhorn.Hessian.relative_eq_div
#print axioms NonAffineSinkhorn.Hessian.relative_eq_div
#check NonAffineSinkhorn.Hessian.normal_at
#print axioms NonAffineSinkhorn.Hessian.normal_at
#check NonAffineSinkhorn.Hessian.cross
#print axioms NonAffineSinkhorn.Hessian.cross
#check NonAffineSinkhorn.secondCoefficient
#print axioms NonAffineSinkhorn.secondCoefficient
#check NonAffineSinkhorn.Body.Gradient.open_bulk
#print axioms NonAffineSinkhorn.Body.Gradient.open_bulk
#check NonAffineSinkhorn.Body.Gradient.normal_near
#print axioms NonAffineSinkhorn.Body.Gradient.normal_near
#check NonAffineSinkhorn.Body.Gradient.open_wall
#print axioms NonAffineSinkhorn.Body.Gradient.open_wall
#check NonAffineSinkhorn.Body.Gradient.open_cross
#print axioms NonAffineSinkhorn.Body.Gradient.open_cross
#check NonAffineSinkhorn.Body.Gradient.open_leading
#print axioms NonAffineSinkhorn.Body.Gradient.open_leading

-- Frame.lean
#check NonAffineSinkhorn.Chart.entries
#print axioms NonAffineSinkhorn.Chart.entries
#check NonAffineSinkhorn.Chart.det_smooth
#print axioms NonAffineSinkhorn.Chart.det_smooth
#check NonAffineSinkhorn.Chart.halfMap
#print axioms NonAffineSinkhorn.Chart.halfMap
#check NonAffineSinkhorn.Chart.half_error
#print axioms NonAffineSinkhorn.Chart.half_error
#check NonAffineSinkhorn.Chart.det_estimate
#print axioms NonAffineSinkhorn.Chart.det_estimate
#check NonAffineSinkhorn.Chart.second_bound
#print axioms NonAffineSinkhorn.Chart.second_bound
#check NonAffineSinkhorn.Frame
#print axioms NonAffineSinkhorn.Frame
#check NonAffineSinkhorn.Frame.N
#print axioms NonAffineSinkhorn.Frame.N
#check NonAffineSinkhorn.Frame.L
#print axioms NonAffineSinkhorn.Frame.L
#check NonAffineSinkhorn.Frame.J
#print axioms NonAffineSinkhorn.Frame.J
#check NonAffineSinkhorn.Frame.k
#print axioms NonAffineSinkhorn.Frame.k
#check NonAffineSinkhorn.Frame.metric
#print axioms NonAffineSinkhorn.Frame.metric
#check NonAffineSinkhorn.Frame.cN
#print axioms NonAffineSinkhorn.Frame.cN
#check NonAffineSinkhorn.Frame.cL
#print axioms NonAffineSinkhorn.Frame.cL
#check NonAffineSinkhorn.Frame.cJ
#print axioms NonAffineSinkhorn.Frame.cJ
#check NonAffineSinkhorn.Frame.ck
#print axioms NonAffineSinkhorn.Frame.ck
#check NonAffineSinkhorn.Frame.diag
#print axioms NonAffineSinkhorn.Frame.diag
#check NonAffineSinkhorn.Frame.volume_rel
#print axioms NonAffineSinkhorn.Frame.volume_rel
#check NonAffineSinkhorn.Frame.jacobian
#print axioms NonAffineSinkhorn.Frame.jacobian
#check NonAffineSinkhorn.Frame.volume_mid
#print axioms NonAffineSinkhorn.Frame.volume_mid
#check NonAffineSinkhorn.Frame.J_diag
#print axioms NonAffineSinkhorn.Frame.J_diag
#check NonAffineSinkhorn.Frame.delta_bound
#print axioms NonAffineSinkhorn.Frame.delta_bound
#check NonAffineSinkhorn.Frame.L_bound
#print axioms NonAffineSinkhorn.Frame.L_bound
#check NonAffineSinkhorn.Frame.J_bound
#print axioms NonAffineSinkhorn.Frame.J_bound

-- Frozen.lean
#check NonAffineSinkhorn.Model.radius
#print axioms NonAffineSinkhorn.Model.radius
#check NonAffineSinkhorn.Model.radius_pos
#print axioms NonAffineSinkhorn.Model.radius_pos
#check NonAffineSinkhorn.Model.radius_limit
#print axioms NonAffineSinkhorn.Model.radius_limit
#check NonAffineSinkhorn.Model.slack
#print axioms NonAffineSinkhorn.Model.slack
#check NonAffineSinkhorn.Model.near_chord
#print axioms NonAffineSinkhorn.Model.near_chord
#check NonAffineSinkhorn.Frame.form
#print axioms NonAffineSinkhorn.Frame.form
#check NonAffineSinkhorn.Frame.form_eq
#print axioms NonAffineSinkhorn.Frame.form_eq
#check NonAffineSinkhorn.Frame.form_symm
#print axioms NonAffineSinkhorn.Frame.form_symm
#check NonAffineSinkhorn.Frame.form_gap
#print axioms NonAffineSinkhorn.Frame.form_gap
#check NonAffineSinkhorn.Frame.quadratic_gap
#print axioms NonAffineSinkhorn.Frame.quadratic_gap
#check NonAffineSinkhorn.Frame.coefficient
#print axioms NonAffineSinkhorn.Frame.coefficient
#check NonAffineSinkhorn.Frame.polynomial
#print axioms NonAffineSinkhorn.Frame.polynomial
#check NonAffineSinkhorn.Frame.frozen
#print axioms NonAffineSinkhorn.Frame.frozen
#check NonAffineSinkhorn.Frame.coefficient_cont
#print axioms NonAffineSinkhorn.Frame.coefficient_cont
#check NonAffineSinkhorn.Frame.frozen_cont
#print axioms NonAffineSinkhorn.Frame.frozen_cont
#check NonAffineSinkhorn.Frame.frozen_zero
#print axioms NonAffineSinkhorn.Frame.frozen_zero
#check NonAffineSinkhorn.Frame.local_flow
#print axioms NonAffineSinkhorn.Frame.local_flow
#check NonAffineSinkhorn.Frame.mesh_flow
#print axioms NonAffineSinkhorn.Frame.mesh_flow

-- FullContraction.lean
#check NonAffineSinkhorn.Body.Gradient.raise_index
#print axioms NonAffineSinkhorn.Body.Gradient.raise_index
#check NonAffineSinkhorn.Body.Gradient.cubic
#print axioms NonAffineSinkhorn.Body.Gradient.cubic
#check NonAffineSinkhorn.Body.Gradient.normCubic
#print axioms NonAffineSinkhorn.Body.Gradient.normCubic
#check NonAffineSinkhorn.Body.Gradient.contract_cubic
#print axioms NonAffineSinkhorn.Body.Gradient.contract_cubic
#check NonAffineSinkhorn.Body.Gradient.hessianBulk
#print axioms NonAffineSinkhorn.Body.Gradient.hessianBulk
#check NonAffineSinkhorn.Body.Gradient.bulk_contraction
#print axioms NonAffineSinkhorn.Body.Gradient.bulk_contraction

-- Gaussian.lean
#check NonAffineSinkhorn.Gaussian.mon
#print axioms NonAffineSinkhorn.Gaussian.mon
#check NonAffineSinkhorn.Gaussian.norm_power_bound
#print axioms NonAffineSinkhorn.Gaussian.norm_power_bound
#check NonAffineSinkhorn.Gaussian.mon_deriv
#print axioms NonAffineSinkhorn.Gaussian.mon_deriv
#check NonAffineSinkhorn.Gaussian.moment
#print axioms NonAffineSinkhorn.Gaussian.moment
#check NonAffineSinkhorn.Gaussian.mass
#print axioms NonAffineSinkhorn.Gaussian.mass
#check NonAffineSinkhorn.Gaussian.gauss_int
#print axioms NonAffineSinkhorn.Gaussian.gauss_int
#check NonAffineSinkhorn.Gaussian.mon_int
#print axioms NonAffineSinkhorn.Gaussian.mon_int
#check NonAffineSinkhorn.Gaussian.recurrence
#print axioms NonAffineSinkhorn.Gaussian.recurrence
#check NonAffineSinkhorn.Gaussian.swap
#print axioms NonAffineSinkhorn.Gaussian.swap
#check NonAffineSinkhorn.Gaussian.m00
#print axioms NonAffineSinkhorn.Gaussian.m00
#check NonAffineSinkhorn.Gaussian.m11
#print axioms NonAffineSinkhorn.Gaussian.m11
#check NonAffineSinkhorn.Gaussian.m20
#print axioms NonAffineSinkhorn.Gaussian.m20
#check NonAffineSinkhorn.Gaussian.m22
#print axioms NonAffineSinkhorn.Gaussian.m22
#check NonAffineSinkhorn.Gaussian.m31
#print axioms NonAffineSinkhorn.Gaussian.m31
#check NonAffineSinkhorn.Gaussian.m13
#print axioms NonAffineSinkhorn.Gaussian.m13
#check NonAffineSinkhorn.Gaussian.m33
#print axioms NonAffineSinkhorn.Gaussian.m33

-- General.lean
#check NonAffineSinkhorn.Body.Gradient.imageDensity
#print axioms NonAffineSinkhorn.Body.Gradient.imageDensity
#check NonAffineSinkhorn.Body.Gradient.image_law
#print axioms NonAffineSinkhorn.Body.Gradient.image_law
#check NonAffineSinkhorn.Body.Gradient.target_embedding
#print axioms NonAffineSinkhorn.Body.Gradient.target_embedding
#check NonAffineSinkhorn.Body.Gradient.target_push
#print axioms NonAffineSinkhorn.Body.Gradient.target_push
#check NonAffineSinkhorn.Body.Gradient.layer_integral
#print axioms NonAffineSinkhorn.Body.Gradient.layer_integral
#check NonAffineSinkhorn.Body.Gradient.biasImage
#print axioms NonAffineSinkhorn.Body.Gradient.biasImage
#check NonAffineSinkhorn.Body.Gradient.biasImage_sq
#print axioms NonAffineSinkhorn.Body.Gradient.biasImage_sq
#check NonAffineSinkhorn.Body.Gradient.secondY
#print axioms NonAffineSinkhorn.Body.Gradient.secondY
#check NonAffineSinkhorn.Body.Gradient.leadingBias
#print axioms NonAffineSinkhorn.Body.Gradient.leadingBias
#check NonAffineSinkhorn.Body.Gradient.secondBias
#print axioms NonAffineSinkhorn.Body.Gradient.secondBias
#check NonAffineSinkhorn.Body.Gradient.image_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.image_expansion
#check NonAffineSinkhorn.Body.Gradient.general_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.general_expansion
#check NonAffineSinkhorn.Body.Gradient.convex_agreement
#print axioms NonAffineSinkhorn.Body.Gradient.convex_agreement

-- Geometric.lean
#check NonAffineSinkhorn.euclideanWall
#print axioms NonAffineSinkhorn.euclideanWall
#check NonAffineSinkhorn.euclideanBulk
#print axioms NonAffineSinkhorn.euclideanBulk
#check NonAffineSinkhorn.euclideanTerm
#print axioms NonAffineSinkhorn.euclideanTerm
#check NonAffineSinkhorn.perimeter
#print axioms NonAffineSinkhorn.perimeter
#check NonAffineSinkhorn.Body.Gradient.map_closure
#print axioms NonAffineSinkhorn.Body.Gradient.map_closure
#check NonAffineSinkhorn.Body.Gradient.target_mass
#print axioms NonAffineSinkhorn.Body.Gradient.target_mass
#check NonAffineSinkhorn.Body.Gradient.target_relative
#print axioms NonAffineSinkhorn.Body.Gradient.target_relative
#check NonAffineSinkhorn.Body.Gradient.target_derivative
#print axioms NonAffineSinkhorn.Body.Gradient.target_derivative
#check NonAffineSinkhorn.Body.Gradient.target_energy
#print axioms NonAffineSinkhorn.Body.Gradient.target_energy
#check NonAffineSinkhorn.Body.Gradient.target_fisher
#print axioms NonAffineSinkhorn.Body.Gradient.target_fisher
#check NonAffineSinkhorn.Body.Gradient.target_wall
#print axioms NonAffineSinkhorn.Body.Gradient.target_wall
#check NonAffineSinkhorn.Body.Gradient.target_term
#print axioms NonAffineSinkhorn.Body.Gradient.target_term
#check NonAffineSinkhorn.Body.identity_term
#print axioms NonAffineSinkhorn.Body.identity_term
#check NonAffineSinkhorn.Body.Gradient.geometric_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.geometric_expansion

-- Grid.lean
#check NonAffineSinkhorn.Grid.potential_error
#print axioms NonAffineSinkhorn.Grid.potential_error
#check NonAffineSinkhorn.Grid.value_error
#print axioms NonAffineSinkhorn.Grid.value_error
#check NonAffineSinkhorn.Grid.raw_error
#print axioms NonAffineSinkhorn.Grid.raw_error

-- GridPartition.lean
#check NonAffineSinkhorn.Grid.radius
#print axioms NonAffineSinkhorn.Grid.radius
#check NonAffineSinkhorn.Grid.radius_pos
#print axioms NonAffineSinkhorn.Grid.radius_pos
#check NonAffineSinkhorn.Grid.budget
#print axioms NonAffineSinkhorn.Grid.budget
#check NonAffineSinkhorn.Grid.squared_error
#print axioms NonAffineSinkhorn.Grid.squared_error
#check NonAffineSinkhorn.Grid.Valid
#print axioms NonAffineSinkhorn.Grid.Valid
#check NonAffineSinkhorn.Grid.select_centres
#print axioms NonAffineSinkhorn.Grid.select_centres
#check NonAffineSinkhorn.Grid.exists_of_compact
#print axioms NonAffineSinkhorn.Grid.exists_of_compact
#check NonAffineSinkhorn.Grid.exists
#print axioms NonAffineSinkhorn.Grid.exists

-- GridStep.lean
#check NonAffineSinkhorn.Grid.log_integral_le
#print axioms NonAffineSinkhorn.Grid.log_integral_le
#check NonAffineSinkhorn.Grid.log_integral_error
#print axioms NonAffineSinkhorn.Grid.log_integral_error
#check NonAffineSinkhorn.Grid.integrable_on_support
#print axioms NonAffineSinkhorn.Grid.integrable_on_support
#check NonAffineSinkhorn.Grid.weighted_error
#print axioms NonAffineSinkhorn.Grid.weighted_error
#check NonAffineSinkhorn.Grid.soft_error
#print axioms NonAffineSinkhorn.Grid.soft_error

-- GridSum.lean
#check NonAffineSinkhorn.Grid.weighted
#print axioms NonAffineSinkhorn.Grid.weighted
#check NonAffineSinkhorn.Grid.integrable_comp
#print axioms NonAffineSinkhorn.Grid.integrable_comp
#check NonAffineSinkhorn.Grid.weighted_eq_integral
#print axioms NonAffineSinkhorn.Grid.weighted_eq_integral
#check NonAffineSinkhorn.Grid.soft
#print axioms NonAffineSinkhorn.Grid.soft
#check NonAffineSinkhorn.Grid.alternate
#print axioms NonAffineSinkhorn.Grid.alternate
#check NonAffineSinkhorn.Grid.potential
#print axioms NonAffineSinkhorn.Grid.potential
#check NonAffineSinkhorn.Grid.value
#print axioms NonAffineSinkhorn.Grid.value
#check NonAffineSinkhorn.Grid.raw
#print axioms NonAffineSinkhorn.Grid.raw

-- Height.lean
#check NonAffineSinkhorn.Frame.Depth
#print axioms NonAffineSinkhorn.Frame.Depth
#check NonAffineSinkhorn.Frame.mid_lower
#print axioms NonAffineSinkhorn.Frame.mid_lower
#check NonAffineSinkhorn.Frame.mid_error
#print axioms NonAffineSinkhorn.Frame.mid_error
#check NonAffineSinkhorn.Frame.control_at
#print axioms NonAffineSinkhorn.Frame.control_at
#check NonAffineSinkhorn.Frame.controls
#print axioms NonAffineSinkhorn.Frame.controls
#check NonAffineSinkhorn.Frame.region_meas
#print axioms NonAffineSinkhorn.Frame.region_meas
#check NonAffineSinkhorn.Frame.height_meas
#print axioms NonAffineSinkhorn.Frame.height_meas
#check NonAffineSinkhorn.Frame.deficit_eq
#print axioms NonAffineSinkhorn.Frame.deficit_eq
#check NonAffineSinkhorn.Frame.chart_decay
#print axioms NonAffineSinkhorn.Frame.chart_decay
#check NonAffineSinkhorn.Frame.value_interior
#print axioms NonAffineSinkhorn.Frame.value_interior

-- ImageControl.lean
#check NonAffineSinkhorn.Body.Gradient.chart
#print axioms NonAffineSinkhorn.Body.Gradient.chart
#check NonAffineSinkhorn.Body.Gradient.region
#print axioms NonAffineSinkhorn.Body.Gradient.region
#check NonAffineSinkhorn.Body.Gradient.height
#print axioms NonAffineSinkhorn.Body.Gradient.height
#check NonAffineSinkhorn.Body.Gradient.remT
#print axioms NonAffineSinkhorn.Body.Gradient.remT
#check NonAffineSinkhorn.Body.Gradient.remT_bound
#print axioms NonAffineSinkhorn.Body.Gradient.remT_bound
#check NonAffineSinkhorn.Body.Gradient.chart_inj
#print axioms NonAffineSinkhorn.Body.Gradient.chart_inj
#check NonAffineSinkhorn.Body.Gradient.chart_cont
#print axioms NonAffineSinkhorn.Body.Gradient.chart_cont
#check NonAffineSinkhorn.Body.Gradient.chart_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.chart_deriv
#check NonAffineSinkhorn.Body.Gradient.chart_interior
#print axioms NonAffineSinkhorn.Body.Gradient.chart_interior
#check NonAffineSinkhorn.Body.Gradient.hi_eq
#print axioms NonAffineSinkhorn.Body.Gradient.hi_eq
#check NonAffineSinkhorn.Body.Gradient.exits
#print axioms NonAffineSinkhorn.Body.Gradient.exits
#check NonAffineSinkhorn.Body.Gradient.inv_chart_cont
#print axioms NonAffineSinkhorn.Body.Gradient.inv_chart_cont
#check NonAffineSinkhorn.Body.Gradient.region_meas
#print axioms NonAffineSinkhorn.Body.Gradient.region_meas
#check NonAffineSinkhorn.Body.Gradient.height_meas
#print axioms NonAffineSinkhorn.Body.Gradient.height_meas
#check NonAffineSinkhorn.Body.Gradient.speed_sq
#print axioms NonAffineSinkhorn.Body.Gradient.speed_sq
#check NonAffineSinkhorn.Body.Gradient.speed_depth
#print axioms NonAffineSinkhorn.Body.Gradient.speed_depth
#check NonAffineSinkhorn.Body.Gradient.plane
#print axioms NonAffineSinkhorn.Body.Gradient.plane
#check NonAffineSinkhorn.Body.Gradient.chart_plane
#print axioms NonAffineSinkhorn.Body.Gradient.chart_plane
#check NonAffineSinkhorn.Body.Gradient.controlled
#print axioms NonAffineSinkhorn.Body.Gradient.controlled

-- ImageCost.lean
#check NonAffineSinkhorn.Body.Gradient.φY
#print axioms NonAffineSinkhorn.Body.Gradient.φY
#check NonAffineSinkhorn.Body.Gradient.self_bregman
#print axioms NonAffineSinkhorn.Body.Gradient.self_bregman
#check NonAffineSinkhorn.Body.Gradient.self_support
#print axioms NonAffineSinkhorn.Body.Gradient.self_support
#check NonAffineSinkhorn.Body.Gradient.tilt_zero
#print axioms NonAffineSinkhorn.Body.Gradient.tilt_zero
#check NonAffineSinkhorn.Body.Gradient.valueY
#print axioms NonAffineSinkhorn.Body.Gradient.valueY
#check NonAffineSinkhorn.Body.Gradient.layerY
#print axioms NonAffineSinkhorn.Body.Gradient.layerY
#check NonAffineSinkhorn.Body.Gradient.residual_integral
#print axioms NonAffineSinkhorn.Body.Gradient.residual_integral
#check NonAffineSinkhorn.Body.Gradient.layerY_row
#print axioms NonAffineSinkhorn.Body.Gradient.layerY_row
#check NonAffineSinkhorn.Body.Gradient.valueY_bound
#print axioms NonAffineSinkhorn.Body.Gradient.valueY_bound
#check NonAffineSinkhorn.Body.Gradient.trial_mass
#print axioms NonAffineSinkhorn.Body.Gradient.trial_mass
#check NonAffineSinkhorn.Body.Gradient.valueY_interior
#print axioms NonAffineSinkhorn.Body.Gradient.valueY_interior

-- ImageDepth.lean
#check NonAffineSinkhorn.Body.Gradient.inv
#print axioms NonAffineSinkhorn.Body.Gradient.inv
#check NonAffineSinkhorn.Body.Gradient.normalVector
#print axioms NonAffineSinkhorn.Body.Gradient.normalVector
#check NonAffineSinkhorn.Body.Gradient.speed
#print axioms NonAffineSinkhorn.Body.Gradient.speed
#check NonAffineSinkhorn.Body.Gradient.depth
#print axioms NonAffineSinkhorn.Body.Gradient.depth
#check NonAffineSinkhorn.Body.Gradient.jacobian
#print axioms NonAffineSinkhorn.Body.Gradient.jacobian
#check NonAffineSinkhorn.Body.Gradient.Q
#print axioms NonAffineSinkhorn.Body.Gradient.Q
#check NonAffineSinkhorn.Body.Gradient.inv_eq
#print axioms NonAffineSinkhorn.Body.Gradient.inv_eq
#check NonAffineSinkhorn.Body.Gradient.inv_at
#print axioms NonAffineSinkhorn.Body.Gradient.inv_at
#check NonAffineSinkhorn.Body.Gradient.vector_pair
#print axioms NonAffineSinkhorn.Body.Gradient.vector_pair
#check NonAffineSinkhorn.Body.Gradient.vector_ne
#print axioms NonAffineSinkhorn.Body.Gradient.vector_ne
#check NonAffineSinkhorn.Body.Gradient.vector_at
#print axioms NonAffineSinkhorn.Body.Gradient.vector_at
#check NonAffineSinkhorn.Body.Gradient.speed_pos
#print axioms NonAffineSinkhorn.Body.Gradient.speed_pos
#check NonAffineSinkhorn.Body.Gradient.speed_at
#print axioms NonAffineSinkhorn.Body.Gradient.speed_at
#check NonAffineSinkhorn.Body.Gradient.speed_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.speed_smooth
#check NonAffineSinkhorn.Body.Gradient.speed_eq
#print axioms NonAffineSinkhorn.Body.Gradient.speed_eq
#check NonAffineSinkhorn.Body.Gradient.depth_eq
#print axioms NonAffineSinkhorn.Body.Gradient.depth_eq
#check NonAffineSinkhorn.Body.Gradient.depth_zero
#print axioms NonAffineSinkhorn.Body.Gradient.depth_zero
#check NonAffineSinkhorn.Body.Gradient.depth_pos
#print axioms NonAffineSinkhorn.Body.Gradient.depth_pos
#check NonAffineSinkhorn.Body.Gradient.depth_nonneg
#print axioms NonAffineSinkhorn.Body.Gradient.depth_nonneg
#check NonAffineSinkhorn.Body.Gradient.depth_cont
#print axioms NonAffineSinkhorn.Body.Gradient.depth_cont
#check NonAffineSinkhorn.Body.Gradient.depth_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.depth_smooth
#check NonAffineSinkhorn.Body.Gradient.jac_pos
#print axioms NonAffineSinkhorn.Body.Gradient.jac_pos
#check NonAffineSinkhorn.Body.Gradient.Q_pos
#print axioms NonAffineSinkhorn.Body.Gradient.Q_pos
#check NonAffineSinkhorn.Body.Gradient.rawQ_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.rawQ_smooth
#check NonAffineSinkhorn.Body.Gradient.Q_cont
#print axioms NonAffineSinkhorn.Body.Gradient.Q_cont
#check NonAffineSinkhorn.Body.Gradient.Q_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.Q_smooth
#check NonAffineSinkhorn.Body.Gradient.Q_sq
#print axioms NonAffineSinkhorn.Body.Gradient.Q_sq
#check NonAffineSinkhorn.Body.Gradient.lower_dist
#print axioms NonAffineSinkhorn.Body.Gradient.lower_dist
#check NonAffineSinkhorn.Body.Gradient.direction
#print axioms NonAffineSinkhorn.Body.Gradient.direction
#check NonAffineSinkhorn.Body.Gradient.direction_unit
#print axioms NonAffineSinkhorn.Body.Gradient.direction_unit
#check NonAffineSinkhorn.Body.Gradient.direction_pair
#print axioms NonAffineSinkhorn.Body.Gradient.direction_pair
#check NonAffineSinkhorn.Body.Gradient.direction_at
#print axioms NonAffineSinkhorn.Body.Gradient.direction_at

-- ImageJet.lean
#check NonAffineSinkhorn.Body.Gradient.secant
#print axioms NonAffineSinkhorn.Body.Gradient.secant
#check NonAffineSinkhorn.Body.Gradient.norm_gap
#print axioms NonAffineSinkhorn.Body.Gradient.norm_gap
#check NonAffineSinkhorn.Body.Gradient.heightPoly
#print axioms NonAffineSinkhorn.Body.Gradient.heightPoly
#check NonAffineSinkhorn.Body.Gradient.inner_height
#print axioms NonAffineSinkhorn.Body.Gradient.inner_height
#check NonAffineSinkhorn.Body.Gradient.deficit_limit
#print axioms NonAffineSinkhorn.Body.Gradient.deficit_limit

-- ImageLayer.lean
#check NonAffineSinkhorn.Body.Gradient.leadY
#print axioms NonAffineSinkhorn.Body.Gradient.leadY
#check NonAffineSinkhorn.Body.Gradient.leadingY
#print axioms NonAffineSinkhorn.Body.Gradient.leadingY
#check NonAffineSinkhorn.Body.Gradient.leadY_int
#print axioms NonAffineSinkhorn.Body.Gradient.leadY_int
#check NonAffineSinkhorn.Body.Gradient.firstY
#print axioms NonAffineSinkhorn.Body.Gradient.firstY
#check NonAffineSinkhorn.Body.Gradient.correctionY
#print axioms NonAffineSinkhorn.Body.Gradient.correctionY
#check NonAffineSinkhorn.Body.Gradient.boundaryY
#print axioms NonAffineSinkhorn.Body.Gradient.boundaryY
#check NonAffineSinkhorn.Body.Gradient.project
#print axioms NonAffineSinkhorn.Body.Gradient.project
#check NonAffineSinkhorn.Body.Gradient.layerDensity
#print axioms NonAffineSinkhorn.Body.Gradient.layerDensity
#check NonAffineSinkhorn.Body.Gradient.layer_error_eq
#print axioms NonAffineSinkhorn.Body.Gradient.layer_error_eq
#check NonAffineSinkhorn.Body.Gradient.layer_error_limit
#print axioms NonAffineSinkhorn.Body.Gradient.layer_error_limit
#check NonAffineSinkhorn.Body.Gradient.layer_dom
#print axioms NonAffineSinkhorn.Body.Gradient.layer_dom
#check NonAffineSinkhorn.Body.Gradient.image_layer_limit
#print axioms NonAffineSinkhorn.Body.Gradient.image_layer_limit

-- ImageMoments.lean
#check NonAffineSinkhorn.Body.Gradient.wgtY
#print axioms NonAffineSinkhorn.Body.Gradient.wgtY
#check NonAffineSinkhorn.Body.Gradient.kernel
#print axioms NonAffineSinkhorn.Body.Gradient.kernel
#check NonAffineSinkhorn.Body.Gradient.localLimit
#print axioms NonAffineSinkhorn.Body.Gradient.localLimit
#check NonAffineSinkhorn.Body.Gradient.dQ
#print axioms NonAffineSinkhorn.Body.Gradient.dQ
#check NonAffineSinkhorn.Body.Gradient.jac_cont
#print axioms NonAffineSinkhorn.Body.Gradient.jac_cont
#check NonAffineSinkhorn.Body.Gradient.wgt_cont
#print axioms NonAffineSinkhorn.Body.Gradient.wgt_cont
#check NonAffineSinkhorn.Body.Gradient.kernel_cont
#print axioms NonAffineSinkhorn.Body.Gradient.kernel_cont
#check NonAffineSinkhorn.Body.Gradient.kernel_limit
#print axioms NonAffineSinkhorn.Body.Gradient.kernel_limit
#check NonAffineSinkhorn.Body.Gradient.envelope
#print axioms NonAffineSinkhorn.Body.Gradient.envelope
#check NonAffineSinkhorn.Body.Gradient.odd_zero
#print axioms NonAffineSinkhorn.Body.Gradient.odd_zero
#check NonAffineSinkhorn.Body.Gradient.even_integral
#print axioms NonAffineSinkhorn.Body.Gradient.even_integral
#check NonAffineSinkhorn.Body.Gradient.bulkY
#print axioms NonAffineSinkhorn.Body.Gradient.bulkY
#check NonAffineSinkhorn.Body.Gradient.pair_limitY
#print axioms NonAffineSinkhorn.Body.Gradient.pair_limitY

-- ImageRays.lean
#check NonAffineSinkhorn.Body.Gradient.ratio
#print axioms NonAffineSinkhorn.Body.Gradient.ratio
#check NonAffineSinkhorn.Body.Gradient.edgePt
#print axioms NonAffineSinkhorn.Body.Gradient.edgePt
#check NonAffineSinkhorn.Body.Gradient.rayPt
#print axioms NonAffineSinkhorn.Body.Gradient.rayPt
#check NonAffineSinkhorn.Body.Gradient.rateY
#print axioms NonAffineSinkhorn.Body.Gradient.rateY
#check NonAffineSinkhorn.Body.Gradient.accelY
#print axioms NonAffineSinkhorn.Body.Gradient.accelY
#check NonAffineSinkhorn.Body.Gradient.edge_memY
#print axioms NonAffineSinkhorn.Body.Gradient.edge_memY
#check NonAffineSinkhorn.Body.Gradient.ratio_pos
#print axioms NonAffineSinkhorn.Body.Gradient.ratio_pos
#check NonAffineSinkhorn.Body.Gradient.ratio_at
#print axioms NonAffineSinkhorn.Body.Gradient.ratio_at
#check NonAffineSinkhorn.Body.Gradient.ratio_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.ratio_smooth
#check NonAffineSinkhorn.Body.Gradient.rateY_pos
#print axioms NonAffineSinkhorn.Body.Gradient.rateY_pos
#check NonAffineSinkhorn.Body.Gradient.rateY_cont
#print axioms NonAffineSinkhorn.Body.Gradient.rateY_cont
#check NonAffineSinkhorn.Body.Gradient.convert_depth
#print axioms NonAffineSinkhorn.Body.Gradient.convert_depth
#check NonAffineSinkhorn.Body.Gradient.normalized_def
#print axioms NonAffineSinkhorn.Body.Gradient.normalized_def
#check NonAffineSinkhorn.Body.Gradient.lowerY
#print axioms NonAffineSinkhorn.Body.Gradient.lowerY
#check NonAffineSinkhorn.Body.Gradient.errorY
#print axioms NonAffineSinkhorn.Body.Gradient.errorY
#check NonAffineSinkhorn.Body.Gradient.ray_tendsto
#print axioms NonAffineSinkhorn.Body.Gradient.ray_tendsto
#check NonAffineSinkhorn.Body.Gradient.scaleY
#print axioms NonAffineSinkhorn.Body.Gradient.scaleY
#check NonAffineSinkhorn.Body.Gradient.slopeY
#print axioms NonAffineSinkhorn.Body.Gradient.slopeY

-- ImageRow.lean
#check NonAffineSinkhorn.Body.Gradient.prob_pair
#print axioms NonAffineSinkhorn.Body.Gradient.prob_pair
#check NonAffineSinkhorn.Body.Gradient.grad_eq
#print axioms NonAffineSinkhorn.Body.Gradient.grad_eq
#check NonAffineSinkhorn.Body.Gradient.grad_limit
#print axioms NonAffineSinkhorn.Body.Gradient.grad_limit
#check NonAffineSinkhorn.Body.Gradient.rowDiff
#print axioms NonAffineSinkhorn.Body.Gradient.rowDiff
#check NonAffineSinkhorn.Body.Gradient.rowDiff_eq
#print axioms NonAffineSinkhorn.Body.Gradient.rowDiff_eq
#check NonAffineSinkhorn.Body.Gradient.rowDiff_bound
#print axioms NonAffineSinkhorn.Body.Gradient.rowDiff_bound
#check NonAffineSinkhorn.Body.Gradient.rowDiff_limit
#print axioms NonAffineSinkhorn.Body.Gradient.rowDiff_limit
#check NonAffineSinkhorn.Body.Gradient.flat_interior
#print axioms NonAffineSinkhorn.Body.Gradient.flat_interior
#check NonAffineSinkhorn.Body.Gradient.row_ae
#print axioms NonAffineSinkhorn.Body.Gradient.row_ae
#check NonAffineSinkhorn.Body.Gradient.uniform_row
#print axioms NonAffineSinkhorn.Body.Gradient.uniform_row
#check NonAffineSinkhorn.Body.Gradient.row_energy
#print axioms NonAffineSinkhorn.Body.Gradient.row_energy

-- ImageTrial.lean
#check NonAffineSinkhorn.Body.Gradient.target
#print axioms NonAffineSinkhorn.Body.Gradient.target
#check NonAffineSinkhorn.Body.Gradient.weightY
#print axioms NonAffineSinkhorn.Body.Gradient.weightY
#check NonAffineSinkhorn.Body.Gradient.gY
#print axioms NonAffineSinkhorn.Body.Gradient.gY
#check NonAffineSinkhorn.Body.Gradient.profileY
#print axioms NonAffineSinkhorn.Body.Gradient.profileY
#check NonAffineSinkhorn.Body.Gradient.trialY
#print axioms NonAffineSinkhorn.Body.Gradient.trialY
#check NonAffineSinkhorn.Body.Gradient.flatY
#print axioms NonAffineSinkhorn.Body.Gradient.flatY
#check NonAffineSinkhorn.Body.Gradient.target_cont
#print axioms NonAffineSinkhorn.Body.Gradient.target_cont
#check NonAffineSinkhorn.Body.Gradient.weight_cont
#print axioms NonAffineSinkhorn.Body.Gradient.weight_cont
#check NonAffineSinkhorn.Body.Gradient.log_gY
#print axioms NonAffineSinkhorn.Body.Gradient.log_gY
#check NonAffineSinkhorn.Body.Gradient.profile_cont
#print axioms NonAffineSinkhorn.Body.Gradient.profile_cont
#check NonAffineSinkhorn.Body.Gradient.profile_pos
#print axioms NonAffineSinkhorn.Body.Gradient.profile_pos
#check NonAffineSinkhorn.Body.Gradient.trial_cont
#print axioms NonAffineSinkhorn.Body.Gradient.trial_cont
#check NonAffineSinkhorn.Body.Gradient.flat_cont
#print axioms NonAffineSinkhorn.Body.Gradient.flat_cont
#check NonAffineSinkhorn.Body.Gradient.trial_pos
#print axioms NonAffineSinkhorn.Body.Gradient.trial_pos
#check NonAffineSinkhorn.Body.Gradient.trial_eq
#print axioms NonAffineSinkhorn.Body.Gradient.trial_eq
#check NonAffineSinkhorn.Body.Gradient.densityY
#print axioms NonAffineSinkhorn.Body.Gradient.densityY
#check NonAffineSinkhorn.Body.Gradient.nearY
#print axioms NonAffineSinkhorn.Body.Gradient.nearY
#check NonAffineSinkhorn.Body.Gradient.prob_int
#print axioms NonAffineSinkhorn.Body.Gradient.prob_int
#check NonAffineSinkhorn.Body.Gradient.flat_row
#print axioms NonAffineSinkhorn.Body.Gradient.flat_row
#check NonAffineSinkhorn.Body.Gradient.flat_deficit
#print axioms NonAffineSinkhorn.Body.Gradient.flat_deficit
#check NonAffineSinkhorn.Body.Gradient.averagesY
#print axioms NonAffineSinkhorn.Body.Gradient.averagesY
#check NonAffineSinkhorn.Body.Gradient.flat_decay
#print axioms NonAffineSinkhorn.Body.Gradient.flat_decay

-- Infimum.lean
#check NonAffineSinkhorn.Frame.infimum_estimate
#print axioms NonAffineSinkhorn.Frame.infimum_estimate
#check NonAffineSinkhorn.Frame.infimum_limit
#print axioms NonAffineSinkhorn.Frame.infimum_limit

-- Integrability.lean
#check NonAffineSinkhorn.Body.Gradient.inv_continuous
#print axioms NonAffineSinkhorn.Body.Gradient.inv_continuous
#check NonAffineSinkhorn.Body.Gradient.logSlope_cont
#print axioms NonAffineSinkhorn.Body.Gradient.logSlope_cont
#check NonAffineSinkhorn.Body.Gradient.dual_cont
#print axioms NonAffineSinkhorn.Body.Gradient.dual_cont
#check NonAffineSinkhorn.Body.Gradient.push_of_eq
#print axioms NonAffineSinkhorn.Body.Gradient.push_of_eq
#check NonAffineSinkhorn.Body.Gradient.target_derivative_cont
#print axioms NonAffineSinkhorn.Body.Gradient.target_derivative_cont
#check NonAffineSinkhorn.Body.Gradient.bulk_integrable
#print axioms NonAffineSinkhorn.Body.Gradient.bulk_integrable
#check NonAffineSinkhorn.Body.Gradient.wall_integrable
#print axioms NonAffineSinkhorn.Body.Gradient.wall_integrable
#check NonAffineSinkhorn.SelfIntegrable
#print axioms NonAffineSinkhorn.SelfIntegrable
#check NonAffineSinkhorn.self_integrable
#print axioms NonAffineSinkhorn.self_integrable
#check NonAffineSinkhorn.coefficient_integrable
#print axioms NonAffineSinkhorn.coefficient_integrable

-- Interior.lean
#check NonAffineSinkhorn.Model.diff_j
#print axioms NonAffineSinkhorn.Model.diff_j
#check NonAffineSinkhorn.Frame.symmetric
#print axioms NonAffineSinkhorn.Frame.symmetric
#check NonAffineSinkhorn.Frame.continuous_action
#print axioms NonAffineSinkhorn.Frame.continuous_action
#check NonAffineSinkhorn.Frame.cube
#print axioms NonAffineSinkhorn.Frame.cube
#check NonAffineSinkhorn.Frame.tr
#print axioms NonAffineSinkhorn.Frame.tr
#check NonAffineSinkhorn.Frame.fisher
#print axioms NonAffineSinkhorn.Frame.fisher
#check NonAffineSinkhorn.Frame.integrand
#print axioms NonAffineSinkhorn.Frame.integrand
#check NonAffineSinkhorn.Frame.cube_cont
#print axioms NonAffineSinkhorn.Frame.cube_cont
#check NonAffineSinkhorn.Frame.tr_cont
#print axioms NonAffineSinkhorn.Frame.tr_cont
#check NonAffineSinkhorn.Frame.fisher_eq
#print axioms NonAffineSinkhorn.Frame.fisher_eq
#check NonAffineSinkhorn.Frame.projected_W
#print axioms NonAffineSinkhorn.Frame.projected_W
#check NonAffineSinkhorn.Frame.even_eq
#print axioms NonAffineSinkhorn.Frame.even_eq
#check NonAffineSinkhorn.Frame.odd_eq
#print axioms NonAffineSinkhorn.Frame.odd_eq
#check NonAffineSinkhorn.Frame.grad_int
#print axioms NonAffineSinkhorn.Frame.grad_int
#check NonAffineSinkhorn.Frame.bulk_eq
#print axioms NonAffineSinkhorn.Frame.bulk_eq
#check NonAffineSinkhorn.Frame.interior_limit
#print axioms NonAffineSinkhorn.Frame.interior_limit

-- Intrinsic.lean
#check NonAffineSinkhorn.Body.Gradient.cross_area_ratio
#print axioms NonAffineSinkhorn.Body.Gradient.cross_area_ratio
#check NonAffineSinkhorn.Body.Gradient.image_area_ratio
#print axioms NonAffineSinkhorn.Body.Gradient.image_area_ratio
#check NonAffineSinkhorn.Body.Gradient.hessianTerm
#print axioms NonAffineSinkhorn.Body.Gradient.hessianTerm
#check NonAffineSinkhorn.Body.Gradient.imageTerm
#print axioms NonAffineSinkhorn.Body.Gradient.imageTerm
#check NonAffineSinkhorn.Body.Gradient.coefficient
#print axioms NonAffineSinkhorn.Body.Gradient.coefficient
#check NonAffineSinkhorn.Body.Gradient.hessian_eq
#print axioms NonAffineSinkhorn.Body.Gradient.hessian_eq
#check NonAffineSinkhorn.Body.Gradient.image_eq
#print axioms NonAffineSinkhorn.Body.Gradient.image_eq
#check NonAffineSinkhorn.Body.Gradient.intrinsic_eq
#print axioms NonAffineSinkhorn.Body.Gradient.intrinsic_eq
#check NonAffineSinkhorn.Body.Gradient.intrinsic_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.intrinsic_expansion
#check NonAffineSinkhorn.Body.Gradient.domain_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.domain_expansion
#check NonAffineSinkhorn.Body.Gradient.convex_terms
#print axioms NonAffineSinkhorn.Body.Gradient.convex_terms
#check NonAffineSinkhorn.Interval.intrinsic_agreement
#print axioms NonAffineSinkhorn.Interval.intrinsic_agreement

-- InvariantWall.lean
#check NonAffineSinkhorn.Body.relativeDensity
#print axioms NonAffineSinkhorn.Body.relativeDensity
#check NonAffineSinkhorn.Body.relative_smooth
#print axioms NonAffineSinkhorn.Body.relative_smooth
#check NonAffineSinkhorn.Body.relative_deriv
#print axioms NonAffineSinkhorn.Body.relative_deriv
#check NonAffineSinkhorn.Body.DepthData.boundaryDensity
#print axioms NonAffineSinkhorn.Body.DepthData.boundaryDensity
#check NonAffineSinkhorn.Body.DepthData.areaRatio
#print axioms NonAffineSinkhorn.Body.DepthData.areaRatio
#check NonAffineSinkhorn.Body.DepthData.density_cont
#print axioms NonAffineSinkhorn.Body.DepthData.density_cont
#check NonAffineSinkhorn.Body.DepthData.area_continuous
#print axioms NonAffineSinkhorn.Body.DepthData.area_continuous
#check NonAffineSinkhorn.Body.DepthData.density_calc
#print axioms NonAffineSinkhorn.Body.DepthData.density_calc
#check NonAffineSinkhorn.Body.DepthData.residual
#print axioms NonAffineSinkhorn.Body.DepthData.residual
#check NonAffineSinkhorn.Body.DepthData.wall_point
#print axioms NonAffineSinkhorn.Body.DepthData.wall_point
#check NonAffineSinkhorn.Body.DepthData.boundary
#print axioms NonAffineSinkhorn.Body.DepthData.boundary
#check NonAffineSinkhorn.Body.DepthData.boundary_integral
#print axioms NonAffineSinkhorn.Body.DepthData.boundary_integral

-- Iterate.lean
#check NonAffineSinkhorn.Iteration.rev
#print axioms NonAffineSinkhorn.Iteration.rev
#check NonAffineSinkhorn.Iteration.rev_rev
#print axioms NonAffineSinkhorn.Iteration.rev_rev
#check NonAffineSinkhorn.Iteration.soft
#print axioms NonAffineSinkhorn.Iteration.soft
#check NonAffineSinkhorn.Iteration.turn
#print axioms NonAffineSinkhorn.Iteration.turn
#check NonAffineSinkhorn.Iteration.pass
#print axioms NonAffineSinkhorn.Iteration.pass
#check NonAffineSinkhorn.Iteration.score
#print axioms NonAffineSinkhorn.Iteration.score
#check NonAffineSinkhorn.Iteration.estimate
#print axioms NonAffineSinkhorn.Iteration.estimate
#check NonAffineSinkhorn.Iteration.kernel
#print axioms NonAffineSinkhorn.Iteration.kernel
#check NonAffineSinkhorn.Iteration.column
#print axioms NonAffineSinkhorn.Iteration.column
#check NonAffineSinkhorn.Iteration.defect
#print axioms NonAffineSinkhorn.Iteration.defect
#check NonAffineSinkhorn.Iteration.spread
#print axioms NonAffineSinkhorn.Iteration.spread
#check NonAffineSinkhorn.Iteration.Box
#print axioms NonAffineSinkhorn.Iteration.Box
#check NonAffineSinkhorn.Iteration.Box.flip
#print axioms NonAffineSinkhorn.Iteration.Box.flip
#check NonAffineSinkhorn.Iteration.Box.positive
#print axioms NonAffineSinkhorn.Iteration.Box.positive
#check NonAffineSinkhorn.Iteration.Box.smooth_step
#print axioms NonAffineSinkhorn.Iteration.Box.smooth_step
#check NonAffineSinkhorn.Iteration.Box.oscillation
#print axioms NonAffineSinkhorn.Iteration.Box.oscillation
#check NonAffineSinkhorn.Iteration.Box.turn_cont
#print axioms NonAffineSinkhorn.Iteration.Box.turn_cont
#check NonAffineSinkhorn.Iteration.Box.pass_valid
#print axioms NonAffineSinkhorn.Iteration.Box.pass_valid
#check NonAffineSinkhorn.Iteration.Box.kernel_cont
#print axioms NonAffineSinkhorn.Iteration.Box.kernel_cont
#check NonAffineSinkhorn.Iteration.Box.column_cont
#print axioms NonAffineSinkhorn.Iteration.Box.column_cont
#check NonAffineSinkhorn.Iteration.Box.row_one
#print axioms NonAffineSinkhorn.Iteration.Box.row_one
#check NonAffineSinkhorn.Iteration.Box.column_eq
#print axioms NonAffineSinkhorn.Iteration.Box.column_eq
#check NonAffineSinkhorn.Iteration.Box.total
#print axioms NonAffineSinkhorn.Iteration.Box.total
#check NonAffineSinkhorn.Iteration.Box.column_one
#print axioms NonAffineSinkhorn.Iteration.Box.column_one
#check NonAffineSinkhorn.Iteration.Box.kernel_bounds
#print axioms NonAffineSinkhorn.Iteration.Box.kernel_bounds

-- Jacobian.lean
#check NonAffineSinkhorn.Jacobian.prod_difference
#print axioms NonAffineSinkhorn.Jacobian.prod_difference
#check NonAffineSinkhorn.Jacobian.Mat
#print axioms NonAffineSinkhorn.Jacobian.Mat
#check NonAffineSinkhorn.Jacobian.determinant_linear_part
#print axioms NonAffineSinkhorn.Jacobian.determinant_linear_part
#check NonAffineSinkhorn.Jacobian.entry_limit
#print axioms NonAffineSinkhorn.Jacobian.entry_limit
#check NonAffineSinkhorn.Jacobian.det_difference
#print axioms NonAffineSinkhorn.Jacobian.det_difference
#check NonAffineSinkhorn.Jacobian.mid
#print axioms NonAffineSinkhorn.Jacobian.mid
#check NonAffineSinkhorn.Jacobian.ratio
#print axioms NonAffineSinkhorn.Jacobian.ratio
#check NonAffineSinkhorn.Jacobian.mid_square
#print axioms NonAffineSinkhorn.Jacobian.mid_square
#check NonAffineSinkhorn.Jacobian.det_limit
#print axioms NonAffineSinkhorn.Jacobian.det_limit
#check NonAffineSinkhorn.Jacobian.ratio_limit
#print axioms NonAffineSinkhorn.Jacobian.ratio_limit

-- JacobiLaw.lean
#check NonAffineSinkhorn.Body.Gradient.maps
#print axioms NonAffineSinkhorn.Body.Gradient.maps
#check NonAffineSinkhorn.Body.Gradient.label
#print axioms NonAffineSinkhorn.Body.Gradient.label
#check NonAffineSinkhorn.Body.Gradient.label_val
#print axioms NonAffineSinkhorn.Body.Gradient.label_val
#check NonAffineSinkhorn.Body.Gradient.label_push
#print axioms NonAffineSinkhorn.Body.Gradient.label_push
#check NonAffineSinkhorn.Body.Gradient.jacobi
#print axioms NonAffineSinkhorn.Body.Gradient.jacobi

-- KernelCriterion.lean
#check NonAffineSinkhorn.kernelBias
#print axioms NonAffineSinkhorn.kernelBias
#check NonAffineSinkhorn.kernelRatio
#print axioms NonAffineSinkhorn.kernelRatio
#check NonAffineSinkhorn.budget
#print axioms NonAffineSinkhorn.budget
#check NonAffineSinkhorn.self_error
#print axioms NonAffineSinkhorn.self_error
#check NonAffineSinkhorn.cross_error
#print axioms NonAffineSinkhorn.cross_error
#check NonAffineSinkhorn.kernel_error
#print axioms NonAffineSinkhorn.kernel_error
#check NonAffineSinkhorn.kernel_ratio_bound
#print axioms NonAffineSinkhorn.kernel_ratio_bound
#check NonAffineSinkhorn.kernel_ratio_error
#print axioms NonAffineSinkhorn.kernel_ratio_error
#check NonAffineSinkhorn.kernel_limit_iff
#print axioms NonAffineSinkhorn.kernel_limit_iff
#check NonAffineSinkhorn.kernel_criterion
#print axioms NonAffineSinkhorn.kernel_criterion
#check NonAffineSinkhorn.smooth_kernel_limit
#print axioms NonAffineSinkhorn.smooth_kernel_limit

-- LayerBound.lean
#check NonAffineSinkhorn.exp_decrease
#print axioms NonAffineSinkhorn.exp_decrease
#check NonAffineSinkhorn.abs_triple
#print axioms NonAffineSinkhorn.abs_triple
#check NonAffineSinkhorn.doubled
#print axioms NonAffineSinkhorn.doubled
#check NonAffineSinkhorn.Model.Defining.error_dom
#print axioms NonAffineSinkhorn.Model.Defining.error_dom

-- LevelDivergence.lean
#check NonAffineSinkhorn.trOp
#print axioms NonAffineSinkhorn.trOp
#check NonAffineSinkhorn.tr_smul
#print axioms NonAffineSinkhorn.tr_smul
#check NonAffineSinkhorn.tr_identity
#print axioms NonAffineSinkhorn.tr_identity
#check NonAffineSinkhorn.Body.unique_on
#print axioms NonAffineSinkhorn.Body.unique_on
#check NonAffineSinkhorn.Body.divOn
#print axioms NonAffineSinkhorn.Body.divOn
#check NonAffineSinkhorn.Body.div_cont
#print axioms NonAffineSinkhorn.Body.div_cont
#check NonAffineSinkhorn.Body.div_smul
#print axioms NonAffineSinkhorn.Body.div_smul
#check NonAffineSinkhorn.Body.div_sub
#print axioms NonAffineSinkhorn.Body.div_sub
#check NonAffineSinkhorn.Body.compact_div
#print axioms NonAffineSinkhorn.Body.compact_div
#check NonAffineSinkhorn.Body.sliced_div
#print axioms NonAffineSinkhorn.Body.sliced_div
#check NonAffineSinkhorn.Body.level_divergence
#print axioms NonAffineSinkhorn.Body.level_divergence

-- LevelField.lean
#check NonAffineSinkhorn.Body.DepthData
#print axioms NonAffineSinkhorn.Body.DepthData
#check NonAffineSinkhorn.Body.rate_smooth
#print axioms NonAffineSinkhorn.Body.rate_smooth
#check NonAffineSinkhorn.Body.rate_diff
#print axioms NonAffineSinkhorn.Body.rate_diff
#check NonAffineSinkhorn.Body.regulator
#print axioms NonAffineSinkhorn.Body.regulator
#check NonAffineSinkhorn.Body.reg_smooth
#print axioms NonAffineSinkhorn.Body.reg_smooth
#check NonAffineSinkhorn.Body.reg_value
#print axioms NonAffineSinkhorn.Body.reg_value
#check NonAffineSinkhorn.Body.reg_diff
#print axioms NonAffineSinkhorn.Body.reg_diff
#check NonAffineSinkhorn.Body.DepthData.lift
#print axioms NonAffineSinkhorn.Body.DepthData.lift
#check NonAffineSinkhorn.Body.DepthData.cut
#print axioms NonAffineSinkhorn.Body.DepthData.cut
#check NonAffineSinkhorn.Body.DepthData.changeField
#print axioms NonAffineSinkhorn.Body.DepthData.changeField
#check NonAffineSinkhorn.Body.DepthData.tangentField
#print axioms NonAffineSinkhorn.Body.DepthData.tangentField
#check NonAffineSinkhorn.Body.DepthData.lift_at
#print axioms NonAffineSinkhorn.Body.DepthData.lift_at
#check NonAffineSinkhorn.Body.DepthData.cut_at
#print axioms NonAffineSinkhorn.Body.DepthData.cut_at
#check NonAffineSinkhorn.Body.DepthData.change_at
#print axioms NonAffineSinkhorn.Body.DepthData.change_at
#check NonAffineSinkhorn.Body.DepthData.tangent_smooth
#print axioms NonAffineSinkhorn.Body.DepthData.tangent_smooth
#check NonAffineSinkhorn.Body.DepthData.tangent
#print axioms NonAffineSinkhorn.Body.DepthData.tangent
#check NonAffineSinkhorn.Body.DepthData.lift_value
#print axioms NonAffineSinkhorn.Body.DepthData.lift_value
#check NonAffineSinkhorn.Body.DepthData.cut_value
#print axioms NonAffineSinkhorn.Body.DepthData.cut_value
#check NonAffineSinkhorn.Body.DepthData.cut_diff
#print axioms NonAffineSinkhorn.Body.DepthData.cut_diff
#check NonAffineSinkhorn.Body.DepthData.lift_diff
#print axioms NonAffineSinkhorn.Body.DepthData.lift_diff
#check NonAffineSinkhorn.Body.DepthData.change_div
#print axioms NonAffineSinkhorn.Body.DepthData.change_div
#check NonAffineSinkhorn.Body.DepthData.rateAt
#print axioms NonAffineSinkhorn.Body.DepthData.rateAt
#check NonAffineSinkhorn.Body.DepthData.accelAt
#print axioms NonAffineSinkhorn.Body.DepthData.accelAt
#check NonAffineSinkhorn.Body.DepthData.jacAt
#print axioms NonAffineSinkhorn.Body.DepthData.jacAt
#check NonAffineSinkhorn.Body.DepthData.volume_jet
#print axioms NonAffineSinkhorn.Body.DepthData.volume_jet

-- LinearCase.lean
#check NonAffineSinkhorn.Body.linear_lower
#print axioms NonAffineSinkhorn.Body.linear_lower
#check NonAffineSinkhorn.Body.linearGradient
#print axioms NonAffineSinkhorn.Body.linearGradient
#check NonAffineSinkhorn.Body.affineP
#print axioms NonAffineSinkhorn.Body.affineP
#check NonAffineSinkhorn.Body.affineB
#print axioms NonAffineSinkhorn.Body.affineB
#check NonAffineSinkhorn.Body.affine_self_expansion
#print axioms NonAffineSinkhorn.Body.affine_self_expansion
#check NonAffineSinkhorn.Body.Gradient.affine_push_eq
#print axioms NonAffineSinkhorn.Body.Gradient.affine_push_eq
#check NonAffineSinkhorn.Body.Gradient.affine_cross_agreement
#print axioms NonAffineSinkhorn.Body.Gradient.affine_cross_agreement
#check NonAffineSinkhorn.Body.Gradient.affine_agreement
#print axioms NonAffineSinkhorn.Body.Gradient.affine_agreement

-- Localization.lean
#check NonAffineSinkhorn.Local.move
#print axioms NonAffineSinkhorn.Local.move
#check NonAffineSinkhorn.Local.scaled_integral
#print axioms NonAffineSinkhorn.Local.scaled_integral
#check NonAffineSinkhorn.Local.row_limit
#print axioms NonAffineSinkhorn.Local.row_limit
#check NonAffineSinkhorn.Local.row_bound
#print axioms NonAffineSinkhorn.Local.row_bound
#check NonAffineSinkhorn.Local.pair_limit
#print axioms NonAffineSinkhorn.Local.pair_limit
#check NonAffineSinkhorn.Local.profile_limit
#print axioms NonAffineSinkhorn.Local.profile_limit
#check NonAffineSinkhorn.Local.interior_ae
#print axioms NonAffineSinkhorn.Local.interior_ae
#check NonAffineSinkhorn.Local.poly_two
#print axioms NonAffineSinkhorn.Local.poly_two

-- LogLayer.lean
#check NonAffineSinkhorn.Trace.zeroth
#print axioms NonAffineSinkhorn.Trace.zeroth
#check NonAffineSinkhorn.Trace.normalLog
#print axioms NonAffineSinkhorn.Trace.normalLog
#check NonAffineSinkhorn.Trace.quotient
#print axioms NonAffineSinkhorn.Trace.quotient
#check NonAffineSinkhorn.Trace.normal_scale
#print axioms NonAffineSinkhorn.Trace.normal_scale
#check NonAffineSinkhorn.Trace.quotient_limit
#print axioms NonAffineSinkhorn.Trace.quotient_limit
#check NonAffineSinkhorn.Trace.smooth_quotient
#print axioms NonAffineSinkhorn.Trace.smooth_quotient

-- MatchedNormals.lean
#check NonAffineSinkhorn.Body.Gradient.Matched
#print axioms NonAffineSinkhorn.Body.Gradient.Matched
#check NonAffineSinkhorn.Body.Gradient.self_vector
#print axioms NonAffineSinkhorn.Body.Gradient.self_vector
#check NonAffineSinkhorn.Body.Gradient.matched_data
#print axioms NonAffineSinkhorn.Body.Gradient.matched_data
#check NonAffineSinkhorn.Body.Gradient.matched_normals
#print axioms NonAffineSinkhorn.Body.Gradient.matched_normals
#check NonAffineSinkhorn.Body.Gradient.secondField
#print axioms NonAffineSinkhorn.Body.Gradient.secondField
#check NonAffineSinkhorn.Body.Gradient.delta
#print axioms NonAffineSinkhorn.Body.Gradient.delta
#check NonAffineSinkhorn.Body.Gradient.field_square
#print axioms NonAffineSinkhorn.Body.Gradient.field_square
#check NonAffineSinkhorn.Body.Gradient.speed_square
#print axioms NonAffineSinkhorn.Body.Gradient.speed_square
#check NonAffineSinkhorn.Body.Gradient.delta_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.delta_deriv
#check NonAffineSinkhorn.Body.Gradient.matched_speed_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.matched_speed_deriv
#check NonAffineSinkhorn.Body.Gradient.matched_field_trace
#print axioms NonAffineSinkhorn.Body.Gradient.matched_field_trace
#check NonAffineSinkhorn.Body.Gradient.matched_divergence
#print axioms NonAffineSinkhorn.Body.Gradient.matched_divergence

-- Mesh.lean
#check NonAffineSinkhorn.Mesh
#print axioms NonAffineSinkhorn.Mesh
#check NonAffineSinkhorn.Mesh.choose_weight
#print axioms NonAffineSinkhorn.Mesh.choose_weight
#check NonAffineSinkhorn.Mesh.exists_of_compact
#print axioms NonAffineSinkhorn.Mesh.exists_of_compact
#check NonAffineSinkhorn.Mesh.cutoff
#print axioms NonAffineSinkhorn.Mesh.cutoff
#check NonAffineSinkhorn.Mesh.near
#print axioms NonAffineSinkhorn.Mesh.near
#check NonAffineSinkhorn.Mesh.avg
#print axioms NonAffineSinkhorn.Mesh.avg
#check NonAffineSinkhorn.Mesh.avg_bound
#print axioms NonAffineSinkhorn.Mesh.avg_bound
#check NonAffineSinkhorn.Mesh.avg_limit
#print axioms NonAffineSinkhorn.Mesh.avg_limit

-- MetricBulk.lean
#check NonAffineSinkhorn.Body.Gradient.volume_image
#print axioms NonAffineSinkhorn.Body.Gradient.volume_image
#check NonAffineSinkhorn.Body.Gradient.volume_cross
#print axioms NonAffineSinkhorn.Body.Gradient.volume_cross
#check NonAffineSinkhorn.Body.Gradient.relative_cross
#print axioms NonAffineSinkhorn.Body.Gradient.relative_cross
#check NonAffineSinkhorn.Body.Gradient.relative_image
#print axioms NonAffineSinkhorn.Body.Gradient.relative_image
#check NonAffineSinkhorn.Body.Gradient.dualSq
#print axioms NonAffineSinkhorn.Body.Gradient.dualSq
#check NonAffineSinkhorn.Body.Gradient.logSlope
#print axioms NonAffineSinkhorn.Body.Gradient.logSlope
#check NonAffineSinkhorn.Body.Gradient.dual_vector
#print axioms NonAffineSinkhorn.Body.Gradient.dual_vector
#check NonAffineSinkhorn.Body.Gradient.dual_sq
#print axioms NonAffineSinkhorn.Body.Gradient.dual_sq
#check NonAffineSinkhorn.Body.Gradient.parseval
#print axioms NonAffineSinkhorn.Body.Gradient.parseval
#check NonAffineSinkhorn.Body.Gradient.logSlope_at
#print axioms NonAffineSinkhorn.Body.Gradient.logSlope_at
#check NonAffineSinkhorn.Body.Gradient.trace_sq
#print axioms NonAffineSinkhorn.Body.Gradient.trace_sq
#check NonAffineSinkhorn.Body.Gradient.cubicSq
#print axioms NonAffineSinkhorn.Body.Gradient.cubicSq
#check NonAffineSinkhorn.Body.Gradient.cubic_sq
#print axioms NonAffineSinkhorn.Body.Gradient.cubic_sq
#check NonAffineSinkhorn.Body.Gradient.image_fisher
#print axioms NonAffineSinkhorn.Body.Gradient.image_fisher
#check NonAffineSinkhorn.Body.Gradient.crossBulk
#print axioms NonAffineSinkhorn.Body.Gradient.crossBulk
#check NonAffineSinkhorn.Body.Gradient.imageBulk
#print axioms NonAffineSinkhorn.Body.Gradient.imageBulk
#check NonAffineSinkhorn.Body.Gradient.cross_bulk
#print axioms NonAffineSinkhorn.Body.Gradient.cross_bulk
#check NonAffineSinkhorn.Body.Gradient.image_bulk
#print axioms NonAffineSinkhorn.Body.Gradient.image_bulk

-- Mismatch.lean
#check NonAffineSinkhorn.Model.dq
#print axioms NonAffineSinkhorn.Model.dq
#check NonAffineSinkhorn.Model.pref
#print axioms NonAffineSinkhorn.Model.pref
#check NonAffineSinkhorn.Model.base
#print axioms NonAffineSinkhorn.Model.base
#check NonAffineSinkhorn.Model.flat
#print axioms NonAffineSinkhorn.Model.flat
#check NonAffineSinkhorn.Model.dq_pos
#print axioms NonAffineSinkhorn.Model.dq_pos
#check NonAffineSinkhorn.Model.cdq
#print axioms NonAffineSinkhorn.Model.cdq
#check NonAffineSinkhorn.Model.dq_bounds
#print axioms NonAffineSinkhorn.Model.dq_bounds
#check NonAffineSinkhorn.Model.pref_bounds
#print axioms NonAffineSinkhorn.Model.pref_bounds
#check NonAffineSinkhorn.Model.base_eq
#print axioms NonAffineSinkhorn.Model.base_eq
#check NonAffineSinkhorn.Model.base_cont
#print axioms NonAffineSinkhorn.Model.base_cont
#check NonAffineSinkhorn.Model.base_limit
#print axioms NonAffineSinkhorn.Model.base_limit
#check NonAffineSinkhorn.Model.flat_pos
#print axioms NonAffineSinkhorn.Model.flat_pos
#check NonAffineSinkhorn.Model.correction
#print axioms NonAffineSinkhorn.Model.correction
#check NonAffineSinkhorn.Model.errKernel
#print axioms NonAffineSinkhorn.Model.errKernel
#check NonAffineSinkhorn.Model.errLimit
#print axioms NonAffineSinkhorn.Model.errLimit
#check NonAffineSinkhorn.Flow.relative
#print axioms NonAffineSinkhorn.Flow.relative
#check NonAffineSinkhorn.Flow.correction_cont
#print axioms NonAffineSinkhorn.Flow.correction_cont
#check NonAffineSinkhorn.Flow.correction_margins
#print axioms NonAffineSinkhorn.Flow.correction_margins
#check NonAffineSinkhorn.Flow.correction_bound
#print axioms NonAffineSinkhorn.Flow.correction_bound
#check NonAffineSinkhorn.Flow.err_limit
#print axioms NonAffineSinkhorn.Flow.err_limit
#check NonAffineSinkhorn.Flow.err_pair
#print axioms NonAffineSinkhorn.Flow.err_pair
#check NonAffineSinkhorn.Flow.mismatch_eq
#print axioms NonAffineSinkhorn.Flow.mismatch_eq
#check NonAffineSinkhorn.Flow.mismatch_limit
#print axioms NonAffineSinkhorn.Flow.mismatch_limit

-- Model.lean
#check NonAffineSinkhorn.Model
#print axioms NonAffineSinkhorn.Model
#check NonAffineSinkhorn.Model.f
#print axioms NonAffineSinkhorn.Model.f
#check NonAffineSinkhorn.Model.g
#print axioms NonAffineSinkhorn.Model.g
#check NonAffineSinkhorn.Model.w
#print axioms NonAffineSinkhorn.Model.w
#check NonAffineSinkhorn.Model.v
#print axioms NonAffineSinkhorn.Model.v
#check NonAffineSinkhorn.Model.scale
#print axioms NonAffineSinkhorn.Model.scale
#check NonAffineSinkhorn.Model.P
#print axioms NonAffineSinkhorn.Model.P
#check NonAffineSinkhorn.Model.V
#print axioms NonAffineSinkhorn.Model.V
#check NonAffineSinkhorn.Model.scale_pos
#print axioms NonAffineSinkhorn.Model.scale_pos
#check NonAffineSinkhorn.Model.scale_log
#print axioms NonAffineSinkhorn.Model.scale_log
#check NonAffineSinkhorn.Model.cf
#print axioms NonAffineSinkhorn.Model.cf
#check NonAffineSinkhorn.Model.cg
#print axioms NonAffineSinkhorn.Model.cg
#check NonAffineSinkhorn.Model.cw
#print axioms NonAffineSinkhorn.Model.cw
#check NonAffineSinkhorn.Model.cv
#print axioms NonAffineSinkhorn.Model.cv
#check NonAffineSinkhorn.Model.fp
#print axioms NonAffineSinkhorn.Model.fp
#check NonAffineSinkhorn.Model.gp
#print axioms NonAffineSinkhorn.Model.gp
#check NonAffineSinkhorn.Model.wp
#print axioms NonAffineSinkhorn.Model.wp
#check NonAffineSinkhorn.Model.vp
#print axioms NonAffineSinkhorn.Model.vp
#check NonAffineSinkhorn.Model.pp
#print axioms NonAffineSinkhorn.Model.pp
#check NonAffineSinkhorn.Model.amp
#print axioms NonAffineSinkhorn.Model.amp
#check NonAffineSinkhorn.Model.P_eq
#print axioms NonAffineSinkhorn.Model.P_eq
#check NonAffineSinkhorn.Model.cp
#print axioms NonAffineSinkhorn.Model.cp
#check NonAffineSinkhorn.Model.cV
#print axioms NonAffineSinkhorn.Model.cV
#check NonAffineSinkhorn.Model.lower
#print axioms NonAffineSinkhorn.Model.lower
#check NonAffineSinkhorn.Model.supporting
#print axioms NonAffineSinkhorn.Model.supporting
#check NonAffineSinkhorn.Model.near
#print axioms NonAffineSinkhorn.Model.near
#check NonAffineSinkhorn.Model.μ
#print axioms NonAffineSinkhorn.Model.μ
#check NonAffineSinkhorn.Model.pair_integral
#print axioms NonAffineSinkhorn.Model.pair_integral
#check NonAffineSinkhorn.Model.averages
#print axioms NonAffineSinkhorn.Model.averages

-- Moving.lean
#check NonAffineSinkhorn.Moving.scale_bound
#print axioms NonAffineSinkhorn.Moving.scale_bound
#check NonAffineSinkhorn.Moving.first
#print axioms NonAffineSinkhorn.Moving.first
#check NonAffineSinkhorn.Moving.Hess
#print axioms NonAffineSinkhorn.Moving.Hess
#check NonAffineSinkhorn.Moving.quadratic
#print axioms NonAffineSinkhorn.Moving.quadratic
#check NonAffineSinkhorn.Moving.second
#print axioms NonAffineSinkhorn.Moving.second

-- NormalFactor.lean
#check NonAffineSinkhorn.Body.frontier_int
#print axioms NonAffineSinkhorn.Body.frontier_int
#check NonAffineSinkhorn.Body.gaugeAt
#print axioms NonAffineSinkhorn.Body.gaugeAt
#check NonAffineSinkhorn.Body.gauge_at
#print axioms NonAffineSinkhorn.Body.gauge_at
#check NonAffineSinkhorn.Body.gauge_inside
#print axioms NonAffineSinkhorn.Body.gauge_inside
#check NonAffineSinkhorn.Body.edge_onto
#print axioms NonAffineSinkhorn.Body.edge_onto
#check NonAffineSinkhorn.Body.sign_near
#print axioms NonAffineSinkhorn.Body.sign_near
#check NonAffineSinkhorn.Body.outward
#print axioms NonAffineSinkhorn.Body.outward
#check NonAffineSinkhorn.Body.self_speed
#print axioms NonAffineSinkhorn.Body.self_speed
#check NonAffineSinkhorn.Body.Gradient.positive_map
#print axioms NonAffineSinkhorn.Body.Gradient.positive_map
#check NonAffineSinkhorn.Body.Gradient.normal_image
#print axioms NonAffineSinkhorn.Body.Gradient.normal_image
#check NonAffineSinkhorn.Body.Gradient.normal_speeds
#print axioms NonAffineSinkhorn.Body.Gradient.normal_speeds

-- Normalize.lean
#check NonAffineSinkhorn.quotient_remainder
#print axioms NonAffineSinkhorn.quotient_remainder
#check NonAffineSinkhorn.Model.Defining.depth_lip
#print axioms NonAffineSinkhorn.Model.Defining.depth_lip
#check NonAffineSinkhorn.Model.Defining.plane_bound
#print axioms NonAffineSinkhorn.Model.Defining.plane_bound
#check NonAffineSinkhorn.Model.Defining.depth
#print axioms NonAffineSinkhorn.Model.Defining.depth
#check NonAffineSinkhorn.Model.Defining.normalized
#print axioms NonAffineSinkhorn.Model.Defining.normalized
#check NonAffineSinkhorn.Model.Defining.normalized_eq
#print axioms NonAffineSinkhorn.Model.Defining.normalized_eq
#check NonAffineSinkhorn.Model.Defining.normalized_depth
#print axioms NonAffineSinkhorn.Model.Defining.normalized_depth
#check NonAffineSinkhorn.Model.Defining.normalized_limit
#print axioms NonAffineSinkhorn.Model.Defining.normalized_limit

-- NormalTrace.lean
#check NonAffineSinkhorn.Body.DepthData.normal
#print axioms NonAffineSinkhorn.Body.DepthData.normal
#check NonAffineSinkhorn.Body.DepthData.mean
#print axioms NonAffineSinkhorn.Body.DepthData.mean
#check NonAffineSinkhorn.Body.DepthData.normal_at
#print axioms NonAffineSinkhorn.Body.DepthData.normal_at
#check NonAffineSinkhorn.Body.DepthData.field_normal
#print axioms NonAffineSinkhorn.Body.DepthData.field_normal
#check NonAffineSinkhorn.Body.DepthData.div_normal
#print axioms NonAffineSinkhorn.Body.DepthData.div_normal
#check NonAffineSinkhorn.Body.DepthData.normal_div_density
#print axioms NonAffineSinkhorn.Body.DepthData.normal_div_density
#check NonAffineSinkhorn.Body.Gradient.logVolume
#print axioms NonAffineSinkhorn.Body.Gradient.logVolume
#check NonAffineSinkhorn.Body.Gradient.logVolume_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.logVolume_smooth
#check NonAffineSinkhorn.Body.Gradient.logVolume_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.logVolume_deriv
#check NonAffineSinkhorn.Body.Gradient.crossData
#print axioms NonAffineSinkhorn.Body.Gradient.crossData
#check NonAffineSinkhorn.Body.Gradient.imageData
#print axioms NonAffineSinkhorn.Body.Gradient.imageData
#check NonAffineSinkhorn.Body.Gradient.covariant
#print axioms NonAffineSinkhorn.Body.Gradient.covariant
#check NonAffineSinkhorn.Body.Gradient.covariant_trace
#print axioms NonAffineSinkhorn.Body.Gradient.covariant_trace
#check NonAffineSinkhorn.Body.Gradient.trace_shape
#print axioms NonAffineSinkhorn.Body.Gradient.trace_shape
#check NonAffineSinkhorn.Body.Gradient.cross_normal
#print axioms NonAffineSinkhorn.Body.Gradient.cross_normal
#check NonAffineSinkhorn.Body.Gradient.cross_covariant
#print axioms NonAffineSinkhorn.Body.Gradient.cross_covariant
#check NonAffineSinkhorn.Body.Gradient.cross_trace
#print axioms NonAffineSinkhorn.Body.Gradient.cross_trace
#check NonAffineSinkhorn.Body.Gradient.image_field_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.image_field_deriv
#check NonAffineSinkhorn.Body.Gradient.image_normal
#print axioms NonAffineSinkhorn.Body.Gradient.image_normal
#check NonAffineSinkhorn.Body.Gradient.image_covariant
#print axioms NonAffineSinkhorn.Body.Gradient.image_covariant
#check NonAffineSinkhorn.Body.Gradient.image_trace
#print axioms NonAffineSinkhorn.Body.Gradient.image_trace

-- Obstruction.lean
#check NonAffineSinkhorn.Radial.oscillation
#print axioms NonAffineSinkhorn.Radial.oscillation
#check NonAffineSinkhorn.Radial.oscillation_pos
#print axioms NonAffineSinkhorn.Radial.oscillation_pos
#check NonAffineSinkhorn.Radial.contrast_phase
#print axioms NonAffineSinkhorn.Radial.contrast_phase
#check NonAffineSinkhorn.Radial.contrast_no_limit
#print axioms NonAffineSinkhorn.Radial.contrast_no_limit
#check NonAffineSinkhorn.Radial.contrast_no_leading
#print axioms NonAffineSinkhorn.Radial.contrast_no_leading
#check NonAffineSinkhorn.Radial.second
#print axioms NonAffineSinkhorn.Radial.second
#check NonAffineSinkhorn.Radial.second_sq
#print axioms NonAffineSinkhorn.Radial.second_sq
#check NonAffineSinkhorn.Radial.incompatible
#print axioms NonAffineSinkhorn.Radial.incompatible
#check NonAffineSinkhorn.Radial.no_universal_second
#print axioms NonAffineSinkhorn.Radial.no_universal_second

-- PhaseDrift.lean
#check NonAffineSinkhorn.Trace.slow_phase
#print axioms NonAffineSinkhorn.Trace.slow_phase
#check NonAffineSinkhorn.Trace.phase_shell
#print axioms NonAffineSinkhorn.Trace.phase_shell
#check NonAffineSinkhorn.Radial.along_phase
#print axioms NonAffineSinkhorn.Radial.along_phase
#check NonAffineSinkhorn.Radial.contrast_drift
#print axioms NonAffineSinkhorn.Radial.contrast_drift

-- Plans.lean
#check NonAffineSinkhorn.weighted
#print axioms NonAffineSinkhorn.weighted
#check NonAffineSinkhorn.weighted_integral
#print axioms NonAffineSinkhorn.weighted_integral
#check NonAffineSinkhorn.weighted_rn
#print axioms NonAffineSinkhorn.weighted_rn
#check NonAffineSinkhorn.weighted_margins
#print axioms NonAffineSinkhorn.weighted_margins
#check NonAffineSinkhorn.weighted_one
#print axioms NonAffineSinkhorn.weighted_one
#check NonAffineSinkhorn.Bistochastic
#print axioms NonAffineSinkhorn.Bistochastic
#check NonAffineSinkhorn.Bistochastic.margins
#print axioms NonAffineSinkhorn.Bistochastic.margins
#check NonAffineSinkhorn.Bistochastic.plan
#print axioms NonAffineSinkhorn.Bistochastic.plan
#check NonAffineSinkhorn.Bistochastic.sandwich
#print axioms NonAffineSinkhorn.Bistochastic.sandwich

-- Polar.lean
#check NonAffineSinkhorn.Cone.Dir
#print axioms NonAffineSinkhorn.Cone.Dir
#check NonAffineSinkhorn.Cone.polar
#print axioms NonAffineSinkhorn.Cone.polar
#check NonAffineSinkhorn.Cone.shifted
#print axioms NonAffineSinkhorn.Cone.shifted
#check NonAffineSinkhorn.Cone.radius
#print axioms NonAffineSinkhorn.Cone.radius
#check NonAffineSinkhorn.Cone.edge
#print axioms NonAffineSinkhorn.Cone.edge
#check NonAffineSinkhorn.Cone.line
#print axioms NonAffineSinkhorn.Cone.line
#check NonAffineSinkhorn.Cone.shifted_nhds
#print axioms NonAffineSinkhorn.Cone.shifted_nhds
#check NonAffineSinkhorn.Cone.gauge_pos_dir
#print axioms NonAffineSinkhorn.Cone.gauge_pos_dir
#check NonAffineSinkhorn.Cone.radius_pos
#print axioms NonAffineSinkhorn.Cone.radius_pos
#check NonAffineSinkhorn.Cone.radius_cont
#print axioms NonAffineSinkhorn.Cone.radius_cont
#check NonAffineSinkhorn.Cone.edge_cont
#print axioms NonAffineSinkhorn.Cone.edge_cont
#check NonAffineSinkhorn.Cone.edge_mem
#print axioms NonAffineSinkhorn.Cone.edge_mem
#check NonAffineSinkhorn.Cone.line_in
#print axioms NonAffineSinkhorn.Cone.line_in
#check NonAffineSinkhorn.Cone.radial_iff
#print axioms NonAffineSinkhorn.Cone.radial_iff
#check NonAffineSinkhorn.Cone.radial_integral
#print axioms NonAffineSinkhorn.Cone.radial_integral
#check NonAffineSinkhorn.Cone.integrate
#print axioms NonAffineSinkhorn.Cone.integrate

-- PolynomialMap.lean
#check NonAffineSinkhorn.Radial.factor
#print axioms NonAffineSinkhorn.Radial.factor
#check NonAffineSinkhorn.Radial.T
#print axioms NonAffineSinkhorn.Radial.T
#check NonAffineSinkhorn.Radial.phi
#print axioms NonAffineSinkhorn.Radial.phi
#check NonAffineSinkhorn.Radial.lam
#print axioms NonAffineSinkhorn.Radial.lam
#check NonAffineSinkhorn.Radial.factor_pos
#print axioms NonAffineSinkhorn.Radial.factor_pos
#check NonAffineSinkhorn.Radial.lam_pos
#print axioms NonAffineSinkhorn.Radial.lam_pos
#check NonAffineSinkhorn.Radial.norm_T
#print axioms NonAffineSinkhorn.Radial.norm_T
#check NonAffineSinkhorn.Radial.depth_poly
#print axioms NonAffineSinkhorn.Radial.depth_poly
#check NonAffineSinkhorn.Radial.T_body
#print axioms NonAffineSinkhorn.Radial.T_body
#check NonAffineSinkhorn.Radial.depth_T
#print axioms NonAffineSinkhorn.Radial.depth_T
#check NonAffineSinkhorn.Radial.T_depth_lower
#print axioms NonAffineSinkhorn.Radial.T_depth_lower
#check NonAffineSinkhorn.Radial.smooth_T
#print axioms NonAffineSinkhorn.Radial.smooth_T
#check NonAffineSinkhorn.Radial.smooth_phi
#print axioms NonAffineSinkhorn.Radial.smooth_phi
#check NonAffineSinkhorn.Radial.deriv_T
#print axioms NonAffineSinkhorn.Radial.deriv_T
#check NonAffineSinkhorn.Radial.elliptic
#print axioms NonAffineSinkhorn.Radial.elliptic
#check NonAffineSinkhorn.Radial.det_ne
#print axioms NonAffineSinkhorn.Radial.det_ne
#check NonAffineSinkhorn.Radial.fixes
#print axioms NonAffineSinkhorn.Radial.fixes
#check NonAffineSinkhorn.Radial.eigen
#print axioms NonAffineSinkhorn.Radial.eigen
#check NonAffineSinkhorn.Radial.nonaffine
#print axioms NonAffineSinkhorn.Radial.nonaffine
#check NonAffineSinkhorn.Radial.gradient_T
#print axioms NonAffineSinkhorn.Radial.gradient_T
#check NonAffineSinkhorn.Radial.T_anti
#print axioms NonAffineSinkhorn.Radial.T_anti
#check NonAffineSinkhorn.Radial.T_surj
#print axioms NonAffineSinkhorn.Radial.T_surj
#check NonAffineSinkhorn.Radial.diffeo
#print axioms NonAffineSinkhorn.Radial.diffeo
#check NonAffineSinkhorn.Radial.inverse_smooth
#print axioms NonAffineSinkhorn.Radial.inverse_smooth
#check NonAffineSinkhorn.Radial.onBody
#print axioms NonAffineSinkhorn.Radial.onBody

-- Positive.lean
#check NonAffineSinkhorn.Body.bias
#print axioms NonAffineSinkhorn.Body.bias
#check NonAffineSinkhorn.Body.self_density
#print axioms NonAffineSinkhorn.Body.self_density
#check NonAffineSinkhorn.Body.Gradient.surfaceTerm
#print axioms NonAffineSinkhorn.Body.Gradient.surfaceTerm
#check NonAffineSinkhorn.Body.Gradient.secondTerm
#print axioms NonAffineSinkhorn.Body.Gradient.secondTerm
#check NonAffineSinkhorn.Body.Gradient.target_density
#print axioms NonAffineSinkhorn.Body.Gradient.target_density
#check NonAffineSinkhorn.Body.Gradient.bias_sq
#print axioms NonAffineSinkhorn.Body.Gradient.bias_sq
#check NonAffineSinkhorn.Body.Gradient.sinkhorn_expansion
#print axioms NonAffineSinkhorn.Body.Gradient.sinkhorn_expansion

-- ProfileSlope.lean
#check NonAffineSinkhorn.Slice.row_deriv_cont
#print axioms NonAffineSinkhorn.Slice.row_deriv_cont
#check NonAffineSinkhorn.Slice.slopeAt
#print axioms NonAffineSinkhorn.Slice.slopeAt
#check NonAffineSinkhorn.Slice.profile_strict
#print axioms NonAffineSinkhorn.Slice.profile_strict
#check NonAffineSinkhorn.Slice.profile_difference
#print axioms NonAffineSinkhorn.Slice.profile_difference
#check NonAffineSinkhorn.Slice.plane_ae
#print axioms NonAffineSinkhorn.Slice.plane_ae

-- ProgressBound.lean
#check NonAffineSinkhorn.Iteration.scalar_gain
#print axioms NonAffineSinkhorn.Iteration.scalar_gain
#check NonAffineSinkhorn.Iteration.Box.gain
#print axioms NonAffineSinkhorn.Iteration.Box.gain
#check NonAffineSinkhorn.Iteration.Box.progress
#print axioms NonAffineSinkhorn.Iteration.Box.progress
#check NonAffineSinkhorn.Iteration.Box.tangent_row
#print axioms NonAffineSinkhorn.Iteration.Box.tangent_row
#check NonAffineSinkhorn.Iteration.Box.tangent
#print axioms NonAffineSinkhorn.Iteration.Box.tangent

-- Pullback.lean
#check NonAffineSinkhorn.right
#print axioms NonAffineSinkhorn.right
#check NonAffineSinkhorn.right_apply
#print axioms NonAffineSinkhorn.right_apply
#check NonAffineSinkhorn.Margins.mapRight
#print axioms NonAffineSinkhorn.Margins.mapRight
#check NonAffineSinkhorn.kl_equiv
#print axioms NonAffineSinkhorn.kl_equiv
#check NonAffineSinkhorn.product_right
#print axioms NonAffineSinkhorn.product_right
#check NonAffineSinkhorn.transportValues
#print axioms NonAffineSinkhorn.transportValues
#check NonAffineSinkhorn.transport
#print axioms NonAffineSinkhorn.transport
#check NonAffineSinkhorn.transportValues_subset
#print axioms NonAffineSinkhorn.transportValues_subset
#check NonAffineSinkhorn.transport_pullback
#print axioms NonAffineSinkhorn.transport_pullback
#check NonAffineSinkhorn.values_subset
#print axioms NonAffineSinkhorn.values_subset
#check NonAffineSinkhorn.cost_pullback
#print axioms NonAffineSinkhorn.cost_pullback

-- Push.lean
#check NonAffineSinkhorn.centered_pullback_sub
#print axioms NonAffineSinkhorn.centered_pullback_sub
#check NonAffineSinkhorn.Model.jac_density
#print axioms NonAffineSinkhorn.Model.jac_density
#check NonAffineSinkhorn.Model.push
#print axioms NonAffineSinkhorn.Model.push
#check NonAffineSinkhorn.Frame.boundary_row
#print axioms NonAffineSinkhorn.Frame.boundary_row
#check NonAffineSinkhorn.Frame.layer_row
#print axioms NonAffineSinkhorn.Frame.layer_row

-- Radial.lean
#check NonAffineSinkhorn.Radial.Param
#print axioms NonAffineSinkhorn.Radial.Param
#check NonAffineSinkhorn.Radial.flat
#print axioms NonAffineSinkhorn.Radial.flat
#check NonAffineSinkhorn.Radial.wave
#print axioms NonAffineSinkhorn.Radial.wave
#check NonAffineSinkhorn.Radial.body
#print axioms NonAffineSinkhorn.Radial.body
#check NonAffineSinkhorn.Radial.depth
#print axioms NonAffineSinkhorn.Radial.depth
#check NonAffineSinkhorn.Radial.raw
#print axioms NonAffineSinkhorn.Radial.raw
#check NonAffineSinkhorn.Radial.depth_nonneg
#print axioms NonAffineSinkhorn.Radial.depth_nonneg
#check NonAffineSinkhorn.Radial.depth_eq
#print axioms NonAffineSinkhorn.Radial.depth_eq
#check NonAffineSinkhorn.Radial.depth_lip
#print axioms NonAffineSinkhorn.Radial.depth_lip
#check NonAffineSinkhorn.Radial.raw_range
#print axioms NonAffineSinkhorn.Radial.raw_range
#check NonAffineSinkhorn.Radial.raw_lip
#print axioms NonAffineSinkhorn.Radial.raw_lip
#check NonAffineSinkhorn.Radial.grad
#print axioms NonAffineSinkhorn.Radial.grad
#check NonAffineSinkhorn.Radial.Z
#print axioms NonAffineSinkhorn.Radial.Z
#check NonAffineSinkhorn.Radial.Z_pos
#print axioms NonAffineSinkhorn.Radial.Z_pos
#check NonAffineSinkhorn.Radial.root
#print axioms NonAffineSinkhorn.Radial.root
#check NonAffineSinkhorn.Radial.root_lip
#print axioms NonAffineSinkhorn.Radial.root_lip
#check NonAffineSinkhorn.Radial.data
#print axioms NonAffineSinkhorn.Radial.data
#check NonAffineSinkhorn.Radial.euclidean
#print axioms NonAffineSinkhorn.Radial.euclidean
#check NonAffineSinkhorn.Radial.f_eq
#print axioms NonAffineSinkhorn.Radial.f_eq
#check NonAffineSinkhorn.Radial.probability
#print axioms NonAffineSinkhorn.Radial.probability

-- RadialError.lean
#check NonAffineSinkhorn.Radial.radial_normal
#print axioms NonAffineSinkhorn.Radial.radial_normal
#check NonAffineSinkhorn.Radial.radial_plane
#print axioms NonAffineSinkhorn.Radial.radial_plane
#check NonAffineSinkhorn.Radial.depth_ok
#print axioms NonAffineSinkhorn.Radial.depth_ok
#check NonAffineSinkhorn.Radial.err
#print axioms NonAffineSinkhorn.Radial.err
#check NonAffineSinkhorn.Radial.shared_deficit
#print axioms NonAffineSinkhorn.Radial.shared_deficit
#check NonAffineSinkhorn.Radial.err_same
#print axioms NonAffineSinkhorn.Radial.err_same
#check NonAffineSinkhorn.Radial.err_cont
#print axioms NonAffineSinkhorn.Radial.err_cont
#check NonAffineSinkhorn.Radial.boundary_eq
#print axioms NonAffineSinkhorn.Radial.boundary_eq
#check NonAffineSinkhorn.Radial.boundaryDiff
#print axioms NonAffineSinkhorn.Radial.boundaryDiff
#check NonAffineSinkhorn.Radial.average
#print axioms NonAffineSinkhorn.Radial.average
#check NonAffineSinkhorn.Radial.compare_limit
#print axioms NonAffineSinkhorn.Radial.compare_limit
#check NonAffineSinkhorn.Radial.boundary_diff_limit
#print axioms NonAffineSinkhorn.Radial.boundary_diff_limit

-- RayJet.lean
#check NonAffineSinkhorn.small_mul
#print axioms NonAffineSinkhorn.small_mul
#check NonAffineSinkhorn.log_difference
#print axioms NonAffineSinkhorn.log_difference
#check NonAffineSinkhorn.Cone.jac
#print axioms NonAffineSinkhorn.Cone.jac
#check NonAffineSinkhorn.Cone.jacSlope
#print axioms NonAffineSinkhorn.Cone.jacSlope
#check NonAffineSinkhorn.Cone.jac_zero
#print axioms NonAffineSinkhorn.Cone.jac_zero
#check NonAffineSinkhorn.Cone.jac_deriv
#print axioms NonAffineSinkhorn.Cone.jac_deriv
#check NonAffineSinkhorn.Cone.jac_limit
#print axioms NonAffineSinkhorn.Cone.jac_limit
#check NonAffineSinkhorn.Cone.jac_bounds
#print axioms NonAffineSinkhorn.Cone.jac_bounds
#check NonAffineSinkhorn.Model.Defining.depth_accel
#print axioms NonAffineSinkhorn.Model.Defining.depth_accel
#check NonAffineSinkhorn.Model.Defining.depth_slope
#print axioms NonAffineSinkhorn.Model.Defining.depth_slope
#check NonAffineSinkhorn.Model.Defining.depth_scale
#print axioms NonAffineSinkhorn.Model.Defining.depth_scale

-- Reciprocity.lean
#check NonAffineSinkhorn.cost_eq_lintegral
#print axioms NonAffineSinkhorn.cost_eq_lintegral
#check NonAffineSinkhorn.finite_euclidean_cost
#print axioms NonAffineSinkhorn.finite_euclidean_cost
#check NonAffineSinkhorn.swap_le
#print axioms NonAffineSinkhorn.swap_le
#check NonAffineSinkhorn.swap_cost
#print axioms NonAffineSinkhorn.swap_cost
#check NonAffineSinkhorn.swap_bias
#print axioms NonAffineSinkhorn.swap_bias
#check NonAffineSinkhorn.open_carried
#print axioms NonAffineSinkhorn.open_carried
#check NonAffineSinkhorn.open_costs
#print axioms NonAffineSinkhorn.open_costs
#check NonAffineSinkhorn.open_cost_eq_lintegral
#print axioms NonAffineSinkhorn.open_cost_eq_lintegral
#check NonAffineSinkhorn.coefficient_reciprocity
#print axioms NonAffineSinkhorn.coefficient_reciprocity

-- Recovery.lean
#check NonAffineSinkhorn.Recovery.Accurate
#print axioms NonAffineSinkhorn.Recovery.Accurate
#check NonAffineSinkhorn.Recovery.Expansion
#print axioms NonAffineSinkhorn.Recovery.Expansion
#check NonAffineSinkhorn.Recovery.Test
#print axioms NonAffineSinkhorn.Recovery.Test
#check NonAffineSinkhorn.Recovery.raw_accurate
#print axioms NonAffineSinkhorn.Recovery.raw_accurate
#check NonAffineSinkhorn.Recovery.first_limits
#print axioms NonAffineSinkhorn.Recovery.first_limits
#check NonAffineSinkhorn.Recovery.modulated
#print axioms NonAffineSinkhorn.Recovery.modulated
#check NonAffineSinkhorn.Recovery.second_iff
#print axioms NonAffineSinkhorn.Recovery.second_iff
#check NonAffineSinkhorn.Recovery.sequence_cluster
#print axioms NonAffineSinkhorn.Recovery.sequence_cluster
#check NonAffineSinkhorn.Recovery.sequence_iff
#print axioms NonAffineSinkhorn.Recovery.sequence_iff
#check NonAffineSinkhorn.Recovery.comparable_limit
#print axioms NonAffineSinkhorn.Recovery.comparable_limit
#check NonAffineSinkhorn.Recovery.criterion
#print axioms NonAffineSinkhorn.Recovery.criterion
#check NonAffineSinkhorn.Recovery.cauchy_iff
#print axioms NonAffineSinkhorn.Recovery.cauchy_iff
#check NonAffineSinkhorn.Recovery.laws_criterion
#print axioms NonAffineSinkhorn.Recovery.laws_criterion
#check NonAffineSinkhorn.Recovery.laws_cauchy
#print axioms NonAffineSinkhorn.Recovery.laws_cauchy
#check NonAffineSinkhorn.Recovery.laws_cluster
#print axioms NonAffineSinkhorn.Recovery.laws_cluster

-- RecoveryCases.lean
#check NonAffineSinkhorn.smooth_recovery
#print axioms NonAffineSinkhorn.smooth_recovery
#check NonAffineSinkhorn.smooth_laws
#print axioms NonAffineSinkhorn.smooth_laws
#check NonAffineSinkhorn.Radial.wave_recovery
#print axioms NonAffineSinkhorn.Radial.wave_recovery
#check NonAffineSinkhorn.Radial.wave_laws
#print axioms NonAffineSinkhorn.Radial.wave_laws

-- Reduction.lean
#check NonAffineSinkhorn.values_swap
#print axioms NonAffineSinkhorn.values_swap
#check NonAffineSinkhorn.cost_swap
#print axioms NonAffineSinkhorn.cost_swap
#check NonAffineSinkhorn.sinkhorn_pullback
#print axioms NonAffineSinkhorn.sinkhorn_pullback
#check NonAffineSinkhorn.sq_values_lower
#print axioms NonAffineSinkhorn.sq_values_lower
#check NonAffineSinkhorn.separate_cost
#print axioms NonAffineSinkhorn.separate_cost
#check NonAffineSinkhorn.affine_cost
#print axioms NonAffineSinkhorn.affine_cost
#check NonAffineSinkhorn.affine_sinkhorn
#print axioms NonAffineSinkhorn.affine_sinkhorn
#check NonAffineSinkhorn.Interval.bulk
#print axioms NonAffineSinkhorn.Interval.bulk
#check NonAffineSinkhorn.Interval.quantile_bulk
#print axioms NonAffineSinkhorn.Interval.quantile_bulk
#check NonAffineSinkhorn.Interval.quantile_boundary
#print axioms NonAffineSinkhorn.Interval.quantile_boundary
#check NonAffineSinkhorn.Interval.quantile_surface
#print axioms NonAffineSinkhorn.Interval.quantile_surface

-- Repair.lean
#check NonAffineSinkhorn.compact_int
#print axioms NonAffineSinkhorn.compact_int
#check NonAffineSinkhorn.Repair.mix
#print axioms NonAffineSinkhorn.Repair.mix
#check NonAffineSinkhorn.Repair.fixRow
#print axioms NonAffineSinkhorn.Repair.fixRow
#check NonAffineSinkhorn.Repair.Average
#print axioms NonAffineSinkhorn.Repair.Average
#check NonAffineSinkhorn.Repair.fixRow_symm
#print axioms NonAffineSinkhorn.Repair.fixRow_symm
#check NonAffineSinkhorn.Repair.Average.eval
#print axioms NonAffineSinkhorn.Repair.Average.eval
#check NonAffineSinkhorn.Repair.Average.mix_cont
#print axioms NonAffineSinkhorn.Repair.Average.mix_cont
#check NonAffineSinkhorn.Repair.Average.cont_fix
#print axioms NonAffineSinkhorn.Repair.Average.cont_fix
#check NonAffineSinkhorn.Repair.Average.mix_row
#print axioms NonAffineSinkhorn.Repair.Average.mix_row
#check NonAffineSinkhorn.Repair.Average.exact_row
#print axioms NonAffineSinkhorn.Repair.Average.exact_row
#check NonAffineSinkhorn.Repair.Average.mix_int
#print axioms NonAffineSinkhorn.Repair.Average.mix_int
#check NonAffineSinkhorn.Repair.Average.mix_mono
#print axioms NonAffineSinkhorn.Repair.Average.mix_mono
#check NonAffineSinkhorn.Repair.Average.mix_const
#print axioms NonAffineSinkhorn.Repair.Average.mix_const
#check NonAffineSinkhorn.Repair.Average.uniform_bound
#print axioms NonAffineSinkhorn.Repair.Average.uniform_bound
#check NonAffineSinkhorn.Repair.Average.mix_square
#print axioms NonAffineSinkhorn.Repair.Average.mix_square
#check NonAffineSinkhorn.Repair.Average.envelope
#print axioms NonAffineSinkhorn.Repair.Average.envelope
#check NonAffineSinkhorn.Repair.Average.quadratic
#print axioms NonAffineSinkhorn.Repair.Average.quadratic
#check NonAffineSinkhorn.Repair.Average.relative_square
#print axioms NonAffineSinkhorn.Repair.Average.relative_square
#check NonAffineSinkhorn.Repair.Average.envelope_cont
#print axioms NonAffineSinkhorn.Repair.Average.envelope_cont
#check NonAffineSinkhorn.Repair.Average.envelope_mass
#print axioms NonAffineSinkhorn.Repair.Average.envelope_mass
#check NonAffineSinkhorn.Repair.Average.energy
#print axioms NonAffineSinkhorn.Repair.Average.energy

-- Residual.lean
#check NonAffineSinkhorn.Frame.inv_continuous
#print axioms NonAffineSinkhorn.Frame.inv_continuous
#check NonAffineSinkhorn.Frame.image_nhds
#print axioms NonAffineSinkhorn.Frame.image_nhds
#check NonAffineSinkhorn.Frame.chart_interior
#print axioms NonAffineSinkhorn.Frame.chart_interior
#check NonAffineSinkhorn.Frame.interior_row
#print axioms NonAffineSinkhorn.Frame.interior_row
#check NonAffineSinkhorn.Model.ae_interior
#print axioms NonAffineSinkhorn.Model.ae_interior
#check NonAffineSinkhorn.Model.residual_ae
#print axioms NonAffineSinkhorn.Model.residual_ae
#check NonAffineSinkhorn.Model.residual_energy
#print axioms NonAffineSinkhorn.Model.residual_energy

-- Rigidity.lean
#check NonAffineSinkhorn.Body.Gradient.areaWeight
#print axioms NonAffineSinkhorn.Body.Gradient.areaWeight
#check NonAffineSinkhorn.Body.Gradient.areaWeight_pos
#print axioms NonAffineSinkhorn.Body.Gradient.areaWeight_pos
#check NonAffineSinkhorn.Body.Gradient.areaWeight_eq
#print axioms NonAffineSinkhorn.Body.Gradient.areaWeight_eq
#check NonAffineSinkhorn.Body.Gradient.normalLoss
#print axioms NonAffineSinkhorn.Body.Gradient.normalLoss
#check NonAffineSinkhorn.Body.Gradient.firstDensity
#print axioms NonAffineSinkhorn.Body.Gradient.firstDensity
#check NonAffineSinkhorn.Body.Gradient.lastDensity
#print axioms NonAffineSinkhorn.Body.Gradient.lastDensity
#check NonAffineSinkhorn.Body.Gradient.signedDensity
#print axioms NonAffineSinkhorn.Body.Gradient.signedDensity
#check NonAffineSinkhorn.Body.Gradient.first_cont
#print axioms NonAffineSinkhorn.Body.Gradient.first_cont
#check NonAffineSinkhorn.Body.Gradient.last_cont
#print axioms NonAffineSinkhorn.Body.Gradient.last_cont
#check NonAffineSinkhorn.Body.Gradient.signed_cont
#print axioms NonAffineSinkhorn.Body.Gradient.signed_cont
#check NonAffineSinkhorn.Body.Gradient.density_formula
#print axioms NonAffineSinkhorn.Body.Gradient.density_formula
#check NonAffineSinkhorn.Body.Gradient.normal_loss
#print axioms NonAffineSinkhorn.Body.Gradient.normal_loss
#check NonAffineSinkhorn.Body.Gradient.integral_signed
#print axioms NonAffineSinkhorn.Body.Gradient.integral_signed
#check NonAffineSinkhorn.Body.Gradient.normal_formula
#print axioms NonAffineSinkhorn.Body.Gradient.normal_formula
#check NonAffineSinkhorn.Body.Gradient.rigidity
#print axioms NonAffineSinkhorn.Body.Gradient.rigidity

-- Root.lean
#check NonAffineSinkhorn.retract_convex
#print axioms NonAffineSinkhorn.retract_convex
#check NonAffineSinkhorn.Root.repr
#print axioms NonAffineSinkhorn.Root.repr
#check NonAffineSinkhorn.Root.repr_nonneg
#print axioms NonAffineSinkhorn.Root.repr_nonneg
#check NonAffineSinkhorn.Root.repr_mul
#print axioms NonAffineSinkhorn.Root.repr_mul
#check NonAffineSinkhorn.Root.root
#print axioms NonAffineSinkhorn.Root.root
#check NonAffineSinkhorn.Root.root_pos
#print axioms NonAffineSinkhorn.Root.root_pos
#check NonAffineSinkhorn.Root.root_square
#print axioms NonAffineSinkhorn.Root.root_square
#check NonAffineSinkhorn.Root.root_cont
#print axioms NonAffineSinkhorn.Root.root_cont
#check NonAffineSinkhorn.Root.inv_cont
#print axioms NonAffineSinkhorn.Root.inv_cont
#check NonAffineSinkhorn.Model.positive_M
#print axioms NonAffineSinkhorn.Model.positive_M
#check NonAffineSinkhorn.Model.has_frame
#print axioms NonAffineSinkhorn.Model.has_frame
#check NonAffineSinkhorn.Model.frame
#print axioms NonAffineSinkhorn.Model.frame

-- RoundCount.lean
#check NonAffineSinkhorn.Iteration.reciprocal_step
#print axioms NonAffineSinkhorn.Iteration.reciprocal_step
#check NonAffineSinkhorn.Iteration.rounds
#print axioms NonAffineSinkhorn.Iteration.rounds
#check NonAffineSinkhorn.Iteration.Box.small_defect
#print axioms NonAffineSinkhorn.Iteration.Box.small_defect
#check NonAffineSinkhorn.Iteration.Box.certified_error
#print axioms NonAffineSinkhorn.Iteration.Box.certified_error
#check NonAffineSinkhorn.Iteration.Box.rate
#print axioms NonAffineSinkhorn.Iteration.Box.rate
#check NonAffineSinkhorn.Iteration.error_at_rounds
#print axioms NonAffineSinkhorn.Iteration.error_at_rounds

-- Row.lean
#check NonAffineSinkhorn.Model.exp_bound
#print axioms NonAffineSinkhorn.Model.exp_bound
#check NonAffineSinkhorn.Frame.rowKernel
#print axioms NonAffineSinkhorn.Frame.rowKernel
#check NonAffineSinkhorn.Frame.rowLimit
#print axioms NonAffineSinkhorn.Frame.rowLimit
#check NonAffineSinkhorn.Frame.rowKernel_cont
#print axioms NonAffineSinkhorn.Frame.rowKernel_cont
#check NonAffineSinkhorn.Frame.rowKernel_limit
#print axioms NonAffineSinkhorn.Frame.rowKernel_limit
#check NonAffineSinkhorn.Frame.rowEnvelope
#print axioms NonAffineSinkhorn.Frame.rowEnvelope
#check NonAffineSinkhorn.Frame.rowLimit_zero
#print axioms NonAffineSinkhorn.Frame.rowLimit_zero
#check NonAffineSinkhorn.Frame.rowChange
#print axioms NonAffineSinkhorn.Frame.rowChange
#check NonAffineSinkhorn.Frame.rowChange_eq
#print axioms NonAffineSinkhorn.Frame.rowChange_eq
#check NonAffineSinkhorn.Frame.rowChange_bound
#print axioms NonAffineSinkhorn.Frame.rowChange_bound
#check NonAffineSinkhorn.Frame.rowChange_limit
#print axioms NonAffineSinkhorn.Frame.rowChange_limit

-- RowMoments.lean
#check NonAffineSinkhorn.Slice.flux_moment
#print axioms NonAffineSinkhorn.Slice.flux_moment
#check NonAffineSinkhorn.Slice.slope_moment
#print axioms NonAffineSinkhorn.Slice.slope_moment
#check NonAffineSinkhorn.Slice.slope_cont
#print axioms NonAffineSinkhorn.Slice.slope_cont
#check NonAffineSinkhorn.Slice.slope_bound
#print axioms NonAffineSinkhorn.Slice.slope_bound
#check NonAffineSinkhorn.Slice.flux_second
#print axioms NonAffineSinkhorn.Slice.flux_second
#check NonAffineSinkhorn.Slice.slope_kernel
#print axioms NonAffineSinkhorn.Slice.slope_kernel
#check NonAffineSinkhorn.Slice.jump_identity
#print axioms NonAffineSinkhorn.Slice.jump_identity
#check NonAffineSinkhorn.Slice.folded
#print axioms NonAffineSinkhorn.Slice.folded
#check NonAffineSinkhorn.Slice.folded_moment
#print axioms NonAffineSinkhorn.Slice.folded_moment
#check NonAffineSinkhorn.Slice.normalRow
#print axioms NonAffineSinkhorn.Slice.normalRow
#check NonAffineSinkhorn.Slice.normal_moment
#print axioms NonAffineSinkhorn.Slice.normal_moment

-- RowTrace.lean
#check NonAffineSinkhorn.Slice.split_integrable
#print axioms NonAffineSinkhorn.Slice.split_integrable
#check NonAffineSinkhorn.Slice.extSlope
#print axioms NonAffineSinkhorn.Slice.extSlope
#check NonAffineSinkhorn.Slice.regular_integral
#print axioms NonAffineSinkhorn.Slice.regular_integral
#check NonAffineSinkhorn.Slice.polynomial_row
#print axioms NonAffineSinkhorn.Slice.polynomial_row
#check NonAffineSinkhorn.Slice.variation_moment
#print axioms NonAffineSinkhorn.Slice.variation_moment

-- RowVariation.lean
#check NonAffineSinkhorn.Slice.stepDiff
#print axioms NonAffineSinkhorn.Slice.stepDiff
#check NonAffineSinkhorn.Slice.step_mass
#print axioms NonAffineSinkhorn.Slice.step_mass
#check NonAffineSinkhorn.Slice.regularPart
#print axioms NonAffineSinkhorn.Slice.regularPart
#check NonAffineSinkhorn.Slice.Approach.strip_point
#print axioms NonAffineSinkhorn.Slice.Approach.strip_point
#check NonAffineSinkhorn.Slice.Approach.regular_point
#print axioms NonAffineSinkhorn.Slice.Approach.regular_point
#check NonAffineSinkhorn.Slice.Approach.strip_limit
#print axioms NonAffineSinkhorn.Slice.Approach.strip_limit
#check NonAffineSinkhorn.Slice.Approach.regular_limit
#print axioms NonAffineSinkhorn.Slice.Approach.regular_limit
#check NonAffineSinkhorn.Slice.Approach.variation
#print axioms NonAffineSinkhorn.Slice.Approach.variation
#check NonAffineSinkhorn.Slice.Approach.deficit_limit
#print axioms NonAffineSinkhorn.Slice.Approach.deficit_limit

-- Sample.lean
#check NonAffineSinkhorn.sample_tendsto_iff
#print axioms NonAffineSinkhorn.sample_tendsto_iff
#check NonAffineSinkhorn.sample_subseq
#print axioms NonAffineSinkhorn.sample_subseq
#check NonAffineSinkhorn.sample_cluster_iff
#print axioms NonAffineSinkhorn.sample_cluster_iff
#check NonAffineSinkhorn.lipschitz_sample_cluster
#print axioms NonAffineSinkhorn.lipschitz_sample_cluster

-- SampleBound.lean
#check NonAffineSinkhorn.sample_leading_bound
#print axioms NonAffineSinkhorn.sample_leading_bound
#check NonAffineSinkhorn.open_cost_scale
#print axioms NonAffineSinkhorn.open_cost_scale
#check NonAffineSinkhorn.sample_cost_bound
#print axioms NonAffineSinkhorn.sample_cost_bound
#check NonAffineSinkhorn.sampleConstant
#print axioms NonAffineSinkhorn.sampleConstant
#check NonAffineSinkhorn.sample_error_bound
#print axioms NonAffineSinkhorn.sample_error_bound
#check NonAffineSinkhorn.sample_error
#print axioms NonAffineSinkhorn.sample_error
#check NonAffineSinkhorn.sample_error_tendsto
#print axioms NonAffineSinkhorn.sample_error_tendsto

-- SampleScale.lean
#check NonAffineSinkhorn.sample
#print axioms NonAffineSinkhorn.sample
#check NonAffineSinkhorn.sampleIndex
#print axioms NonAffineSinkhorn.sampleIndex
#check NonAffineSinkhorn.sample_pos
#print axioms NonAffineSinkhorn.sample_pos
#check NonAffineSinkhorn.sample_strictAnti
#print axioms NonAffineSinkhorn.sample_strictAnti
#check NonAffineSinkhorn.sample_le_one
#print axioms NonAffineSinkhorn.sample_le_one
#check NonAffineSinkhorn.sample_tendsto
#print axioms NonAffineSinkhorn.sample_tendsto
#check NonAffineSinkhorn.sample_fourth
#print axioms NonAffineSinkhorn.sample_fourth
#check NonAffineSinkhorn.sampleIndex_tendsto
#print axioms NonAffineSinkhorn.sampleIndex_tendsto
#check NonAffineSinkhorn.sample_mesh
#print axioms NonAffineSinkhorn.sample_mesh
#check NonAffineSinkhorn.sample_relative
#print axioms NonAffineSinkhorn.sample_relative
#check NonAffineSinkhorn.sample_normalized_bound
#print axioms NonAffineSinkhorn.sample_normalized_bound

-- Secant.lean
#check NonAffineSinkhorn.Frame.secant
#print axioms NonAffineSinkhorn.Frame.secant
#check NonAffineSinkhorn.Frame.quadraticMid
#print axioms NonAffineSinkhorn.Frame.quadraticMid
#check NonAffineSinkhorn.Frame.k_limit
#print axioms NonAffineSinkhorn.Frame.k_limit

-- SecondForm.lean
#check NonAffineSinkhorn.Body.Gradient.shape
#print axioms NonAffineSinkhorn.Body.Gradient.shape
#check NonAffineSinkhorn.Body.Gradient.shape_apply
#print axioms NonAffineSinkhorn.Body.Gradient.shape_apply
#check NonAffineSinkhorn.Body.Gradient.linearDepth
#print axioms NonAffineSinkhorn.Body.Gradient.linearDepth
#check NonAffineSinkhorn.Body.Gradient.linearDepth_apply
#print axioms NonAffineSinkhorn.Body.Gradient.linearDepth_apply
#check NonAffineSinkhorn.Body.Gradient.crossForm
#print axioms NonAffineSinkhorn.Body.Gradient.crossForm
#check NonAffineSinkhorn.Body.Gradient.crossLinear
#print axioms NonAffineSinkhorn.Body.Gradient.crossLinear
#check NonAffineSinkhorn.Body.Gradient.cross_unit
#print axioms NonAffineSinkhorn.Body.Gradient.cross_unit
#check NonAffineSinkhorn.Body.Gradient.cross_vector
#print axioms NonAffineSinkhorn.Body.Gradient.cross_vector
#check NonAffineSinkhorn.Body.Gradient.cross_pair
#print axioms NonAffineSinkhorn.Body.Gradient.cross_pair
#check NonAffineSinkhorn.Body.Gradient.cross_law
#print axioms NonAffineSinkhorn.Body.Gradient.cross_law
#check NonAffineSinkhorn.Body.Gradient.cross_height
#print axioms NonAffineSinkhorn.Body.Gradient.cross_height
#check NonAffineSinkhorn.Body.Gradient.imageForm
#print axioms NonAffineSinkhorn.Body.Gradient.imageForm
#check NonAffineSinkhorn.Body.Gradient.imageLinear
#print axioms NonAffineSinkhorn.Body.Gradient.imageLinear
#check NonAffineSinkhorn.Body.Gradient.image_vector
#print axioms NonAffineSinkhorn.Body.Gradient.image_vector
#check NonAffineSinkhorn.Body.Gradient.image_law_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.image_law_deriv
#check NonAffineSinkhorn.Body.Gradient.image_height
#print axioms NonAffineSinkhorn.Body.Gradient.image_height

-- SharpGap.lean
#check NonAffineSinkhorn.exp_cubic
#print axioms NonAffineSinkhorn.exp_cubic
#check NonAffineSinkhorn.kl_cubic
#print axioms NonAffineSinkhorn.kl_cubic
#check NonAffineSinkhorn.tilted_gap_eq
#print axioms NonAffineSinkhorn.tilted_gap_eq
#check NonAffineSinkhorn.gapBound
#print axioms NonAffineSinkhorn.gapBound
#check NonAffineSinkhorn.tilted_gap_bound
#print axioms NonAffineSinkhorn.tilted_gap_bound
#check NonAffineSinkhorn.sharp_gap
#print axioms NonAffineSinkhorn.sharp_gap
#check NonAffineSinkhorn.residual
#print axioms NonAffineSinkhorn.residual
#check NonAffineSinkhorn.residual_cont
#print axioms NonAffineSinkhorn.residual_cont
#check NonAffineSinkhorn.variation
#print axioms NonAffineSinkhorn.variation
#check NonAffineSinkhorn.variation_cont
#print axioms NonAffineSinkhorn.variation_cont
#check NonAffineSinkhorn.repaired_plan
#print axioms NonAffineSinkhorn.repaired_plan
#check NonAffineSinkhorn.repaired_cost
#print axioms NonAffineSinkhorn.repaired_cost

-- Sharpness.lean
#check NonAffineSinkhorn.Radial.unit_norm
#print axioms NonAffineSinkhorn.Radial.unit_norm
#check NonAffineSinkhorn.Radial.unit_normal
#print axioms NonAffineSinkhorn.Radial.unit_normal
#check NonAffineSinkhorn.Radial.unit_defect
#print axioms NonAffineSinkhorn.Radial.unit_defect
#check NonAffineSinkhorn.Radial.ball_weight
#print axioms NonAffineSinkhorn.Radial.ball_weight
#check NonAffineSinkhorn.Radial.ball_area
#print axioms NonAffineSinkhorn.Radial.ball_area
#check NonAffineSinkhorn.Radial.leading_value
#print axioms NonAffineSinkhorn.Radial.leading_value
#check NonAffineSinkhorn.Radial.leading_neg
#print axioms NonAffineSinkhorn.Radial.leading_neg
#check NonAffineSinkhorn.Radial.amplitude_eq
#print axioms NonAffineSinkhorn.Radial.amplitude_eq
#check NonAffineSinkhorn.Radial.wave_not_C1
#print axioms NonAffineSinkhorn.Radial.wave_not_C1
#check NonAffineSinkhorn.Radial.no_expansion
#print axioms NonAffineSinkhorn.Radial.no_expansion
#check NonAffineSinkhorn.Radial.lipschitz_obstruction
#print axioms NonAffineSinkhorn.Radial.lipschitz_obstruction

-- Skew.lean
#check NonAffineSinkhorn.Local.W
#print axioms NonAffineSinkhorn.Local.W
#check NonAffineSinkhorn.Local.skewKernel
#print axioms NonAffineSinkhorn.Local.skewKernel
#check NonAffineSinkhorn.Local.skewLimit
#print axioms NonAffineSinkhorn.Local.skewLimit
#check NonAffineSinkhorn.Local.linear_gauss
#print axioms NonAffineSinkhorn.Local.linear_gauss
#check NonAffineSinkhorn.Local.gauss_envelope
#print axioms NonAffineSinkhorn.Local.gauss_envelope
#check NonAffineSinkhorn.Local.tilt_bound
#print axioms NonAffineSinkhorn.Local.tilt_bound
#check NonAffineSinkhorn.Local.interpolated_bound
#print axioms NonAffineSinkhorn.Local.interpolated_bound
#check NonAffineSinkhorn.Local.W_limit
#print axioms NonAffineSinkhorn.Local.W_limit
#check NonAffineSinkhorn.Local.skew_kernel_limit
#print axioms NonAffineSinkhorn.Local.skew_kernel_limit
#check NonAffineSinkhorn.Local.skew_moment
#print axioms NonAffineSinkhorn.Local.skew_moment

-- SmoothData.lean
#check NonAffineSinkhorn.Body
#print axioms NonAffineSinkhorn.Body
#check NonAffineSinkhorn.Body.Gradient
#print axioms NonAffineSinkhorn.Body.Gradient
#check NonAffineSinkhorn.Body.identity
#print axioms NonAffineSinkhorn.Body.identity
#check NonAffineSinkhorn.Body.retraction
#print axioms NonAffineSinkhorn.Body.retraction
#check NonAffineSinkhorn.Body.r
#print axioms NonAffineSinkhorn.Body.r
#check NonAffineSinkhorn.Body.cr
#print axioms NonAffineSinkhorn.Body.cr
#check NonAffineSinkhorn.Body.rm
#print axioms NonAffineSinkhorn.Body.rm
#check NonAffineSinkhorn.Body.re
#print axioms NonAffineSinkhorn.Body.re
#check NonAffineSinkhorn.Body.ext
#print axioms NonAffineSinkhorn.Body.ext
#check NonAffineSinkhorn.Body.ext_eq
#print axioms NonAffineSinkhorn.Body.ext_eq
#check NonAffineSinkhorn.Body.ext_cont
#print axioms NonAffineSinkhorn.Body.ext_cont
#check NonAffineSinkhorn.Body.ext_smooth
#print axioms NonAffineSinkhorn.Body.ext_smooth
#check NonAffineSinkhorn.Body.lip
#print axioms NonAffineSinkhorn.Body.lip
#check NonAffineSinkhorn.Body.Gradient.det_ne
#print axioms NonAffineSinkhorn.Body.Gradient.det_ne
#check NonAffineSinkhorn.Body.Gradient.vol
#print axioms NonAffineSinkhorn.Body.Gradient.vol
#check NonAffineSinkhorn.Body.Gradient.root
#print axioms NonAffineSinkhorn.Body.Gradient.root
#check NonAffineSinkhorn.Body.Gradient.logdet
#print axioms NonAffineSinkhorn.Body.Gradient.logdet
#check NonAffineSinkhorn.Body.Gradient.vol_pos
#print axioms NonAffineSinkhorn.Body.Gradient.vol_pos
#check NonAffineSinkhorn.Body.Gradient.det_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.det_smooth
#check NonAffineSinkhorn.Body.Gradient.vol_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.vol_smooth
#check NonAffineSinkhorn.Body.Gradient.root_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.root_smooth
#check NonAffineSinkhorn.Body.Gradient.log_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.log_smooth
#check NonAffineSinkhorn.Body.Gradient.lift_smooth
#print axioms NonAffineSinkhorn.Body.Gradient.lift_smooth
#check NonAffineSinkhorn.Body.Gradient.model
#print axioms NonAffineSinkhorn.Body.Gradient.model
#check NonAffineSinkhorn.Body.Gradient.defining
#print axioms NonAffineSinkhorn.Body.Gradient.defining
#check NonAffineSinkhorn.Body.Gradient.density_eq
#print axioms NonAffineSinkhorn.Body.Gradient.density_eq
#check NonAffineSinkhorn.Body.Gradient.injective
#print axioms NonAffineSinkhorn.Body.Gradient.injective
#check NonAffineSinkhorn.Body.law
#print axioms NonAffineSinkhorn.Body.law
#check NonAffineSinkhorn.Body.prob
#print axioms NonAffineSinkhorn.Body.prob
#check NonAffineSinkhorn.Body.push_val
#print axioms NonAffineSinkhorn.Body.push_val
#check NonAffineSinkhorn.Body.prob_instance
#print axioms NonAffineSinkhorn.Body.prob_instance
#check NonAffineSinkhorn.Body.Gradient.measure_eq
#print axioms NonAffineSinkhorn.Body.Gradient.measure_eq
#check NonAffineSinkhorn.Body.Gradient.first
#print axioms NonAffineSinkhorn.Body.Gradient.first
#check NonAffineSinkhorn.Body.Gradient.second
#print axioms NonAffineSinkhorn.Body.Gradient.second
#check NonAffineSinkhorn.Body.Gradient.probability
#print axioms NonAffineSinkhorn.Body.Gradient.probability
#check NonAffineSinkhorn.Body.Gradient.expansion
#print axioms NonAffineSinkhorn.Body.Gradient.expansion

-- Specializations.lean
#check NonAffineSinkhorn.manuscriptB
#print axioms NonAffineSinkhorn.manuscriptB
#check NonAffineSinkhorn.euclidean_eq_B
#print axioms NonAffineSinkhorn.euclidean_eq_B
#check NonAffineSinkhorn.transformed_B
#print axioms NonAffineSinkhorn.transformed_B
#check NonAffineSinkhorn.affineDifference
#print axioms NonAffineSinkhorn.affineDifference
#check NonAffineSinkhorn.affine_formula
#print axioms NonAffineSinkhorn.affine_formula
#check NonAffineSinkhorn.Interval.open_agreement
#print axioms NonAffineSinkhorn.Interval.open_agreement

-- SpeedLaw.lean
#check NonAffineSinkhorn.Body.Gradient.vector_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.vector_deriv
#check NonAffineSinkhorn.Body.Gradient.speed_formula
#print axioms NonAffineSinkhorn.Body.Gradient.speed_formula
#check NonAffineSinkhorn.Body.Gradient.cross_speed_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.cross_speed_deriv
#check NonAffineSinkhorn.Body.Gradient.target_speed_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.target_speed_deriv

-- Split.lean
#check NonAffineSinkhorn.Slice.point
#print axioms NonAffineSinkhorn.Slice.point
#check NonAffineSinkhorn.Slice.projection
#print axioms NonAffineSinkhorn.Slice.projection
#check NonAffineSinkhorn.Slice.energy
#print axioms NonAffineSinkhorn.Slice.energy
#check NonAffineSinkhorn.Slice.exchange
#print axioms NonAffineSinkhorn.Slice.exchange
#check NonAffineSinkhorn.Slice.exchange_twice
#print axioms NonAffineSinkhorn.Slice.exchange_twice
#check NonAffineSinkhorn.Slice.exchange_volume
#print axioms NonAffineSinkhorn.Slice.exchange_volume
#check NonAffineSinkhorn.Slice.weight
#print axioms NonAffineSinkhorn.Slice.weight
#check NonAffineSinkhorn.Slice.weight_int
#print axioms NonAffineSinkhorn.Slice.weight_int
#check NonAffineSinkhorn.Slice.weight_mass
#print axioms NonAffineSinkhorn.Slice.weight_mass
#check NonAffineSinkhorn.Slice.weight_line
#print axioms NonAffineSinkhorn.Slice.weight_line
#check NonAffineSinkhorn.Slice.weighted_int
#print axioms NonAffineSinkhorn.Slice.weighted_int
#check NonAffineSinkhorn.Slice.split
#print axioms NonAffineSinkhorn.Slice.split
#check NonAffineSinkhorn.Slice.projected
#print axioms NonAffineSinkhorn.Slice.projected
#check NonAffineSinkhorn.Slice.raised
#print axioms NonAffineSinkhorn.Slice.raised
#check NonAffineSinkhorn.Slice.raised_meas
#print axioms NonAffineSinkhorn.Slice.raised_meas
#check NonAffineSinkhorn.Slice.plane
#print axioms NonAffineSinkhorn.Slice.plane

-- Stop.lean
#check NonAffineSinkhorn.Slice.Approach
#print axioms NonAffineSinkhorn.Slice.Approach
#check NonAffineSinkhorn.Slice.small
#print axioms NonAffineSinkhorn.Slice.small
#check NonAffineSinkhorn.Slice.Approach.unit
#print axioms NonAffineSinkhorn.Slice.Approach.unit
#check NonAffineSinkhorn.Slice.Approach.stop
#print axioms NonAffineSinkhorn.Slice.Approach.stop
#check NonAffineSinkhorn.Slice.Approach.side
#print axioms NonAffineSinkhorn.Slice.Approach.side

-- Stream.lean
#check NonAffineSinkhorn.Stream.Form
#print axioms NonAffineSinkhorn.Stream.Form
#check NonAffineSinkhorn.Stream.wick
#print axioms NonAffineSinkhorn.Stream.wick
#check NonAffineSinkhorn.Stream.ψ
#print axioms NonAffineSinkhorn.Stream.ψ
#check NonAffineSinkhorn.Stream.ψ₁
#print axioms NonAffineSinkhorn.Stream.ψ₁
#check NonAffineSinkhorn.Stream.ψ₂
#print axioms NonAffineSinkhorn.Stream.ψ₂
#check NonAffineSinkhorn.Stream.gaussian_line
#print axioms NonAffineSinkhorn.Stream.gaussian_line
#check NonAffineSinkhorn.Stream.linear_line
#print axioms NonAffineSinkhorn.Stream.linear_line
#check NonAffineSinkhorn.Stream.ψ_line
#print axioms NonAffineSinkhorn.Stream.ψ_line
#check NonAffineSinkhorn.Stream.ψ₁_line
#print axioms NonAffineSinkhorn.Stream.ψ₁_line
#check NonAffineSinkhorn.Stream.disp
#print axioms NonAffineSinkhorn.Stream.disp
#check NonAffineSinkhorn.Stream.flux
#print axioms NonAffineSinkhorn.Stream.flux
#check NonAffineSinkhorn.Stream.primitive
#print axioms NonAffineSinkhorn.Stream.primitive
#check NonAffineSinkhorn.Stream.flux_skew
#print axioms NonAffineSinkhorn.Stream.flux_skew
#check NonAffineSinkhorn.Stream.primitive_line
#print axioms NonAffineSinkhorn.Stream.primitive_line
#check NonAffineSinkhorn.Stream.flux_interior
#print axioms NonAffineSinkhorn.Stream.flux_interior
#check NonAffineSinkhorn.Stream.integral_directional_zero
#print axioms NonAffineSinkhorn.Stream.integral_directional_zero
#check NonAffineSinkhorn.Stream.Cutoff
#print axioms NonAffineSinkhorn.Stream.Cutoff
#check NonAffineSinkhorn.Stream.flux_integrable
#print axioms NonAffineSinkhorn.Stream.flux_integrable
#check NonAffineSinkhorn.Stream.zero_margins
#print axioms NonAffineSinkhorn.Stream.zero_margins

-- Strip.lean
#check NonAffineSinkhorn.Slice.decay_lip
#print axioms NonAffineSinkhorn.Slice.decay_lip
#check NonAffineSinkhorn.Slice.quadratic_exp
#print axioms NonAffineSinkhorn.Slice.quadratic_exp
#check NonAffineSinkhorn.Slice.regular_bound
#print axioms NonAffineSinkhorn.Slice.regular_bound
#check NonAffineSinkhorn.Slice.jump_bound
#print axioms NonAffineSinkhorn.Slice.jump_bound
#check NonAffineSinkhorn.Slice.flag
#print axioms NonAffineSinkhorn.Slice.flag
#check NonAffineSinkhorn.Slice.face
#print axioms NonAffineSinkhorn.Slice.face
#check NonAffineSinkhorn.Slice.jump
#print axioms NonAffineSinkhorn.Slice.jump
#check NonAffineSinkhorn.Slice.regular
#print axioms NonAffineSinkhorn.Slice.regular
#check NonAffineSinkhorn.Slice.Control
#print axioms NonAffineSinkhorn.Slice.Control
#check NonAffineSinkhorn.Slice.separate
#print axioms NonAffineSinkhorn.Slice.separate
#check NonAffineSinkhorn.Slice.jump_le
#print axioms NonAffineSinkhorn.Slice.jump_le
#check NonAffineSinkhorn.Slice.regular_dom
#print axioms NonAffineSinkhorn.Slice.regular_dom
#check NonAffineSinkhorn.Slice.stripKernel
#print axioms NonAffineSinkhorn.Slice.stripKernel
#check NonAffineSinkhorn.Slice.strip_dom
#print axioms NonAffineSinkhorn.Slice.strip_dom

-- Subtraction.lean
#check NonAffineSinkhorn.subtract
#print axioms NonAffineSinkhorn.subtract
#check NonAffineSinkhorn.subtract_limits
#print axioms NonAffineSinkhorn.subtract_limits
#check NonAffineSinkhorn.unique_coefficients
#print axioms NonAffineSinkhorn.unique_coefficients
#check NonAffineSinkhorn.Model.Defining.independent
#print axioms NonAffineSinkhorn.Model.Defining.independent

-- Surface.lean
#check NonAffineSinkhorn.Cone.ray_scale
#print axioms NonAffineSinkhorn.Cone.ray_scale
#check NonAffineSinkhorn.Cone.ray_pos
#print axioms NonAffineSinkhorn.Cone.ray_pos
#check NonAffineSinkhorn.Cone.sample
#print axioms NonAffineSinkhorn.Cone.sample
#check NonAffineSinkhorn.Cone.error
#print axioms NonAffineSinkhorn.Cone.error
#check NonAffineSinkhorn.Cone.surface
#print axioms NonAffineSinkhorn.Cone.surface
#check NonAffineSinkhorn.Cone.error_meas
#print axioms NonAffineSinkhorn.Cone.error_meas
#check NonAffineSinkhorn.Cone.integrate_limit
#print axioms NonAffineSinkhorn.Cone.integrate_limit

-- SurfaceFormula.lean
#check NonAffineSinkhorn.Body.Gradient.ray_density
#print axioms NonAffineSinkhorn.Body.Gradient.ray_density
#check NonAffineSinkhorn.Body.Gradient.rate_image
#print axioms NonAffineSinkhorn.Body.Gradient.rate_image
#check NonAffineSinkhorn.Body.Gradient.ratio_deriv
#print axioms NonAffineSinkhorn.Body.Gradient.ratio_deriv
#check NonAffineSinkhorn.Body.Gradient.accel_image
#print axioms NonAffineSinkhorn.Body.Gradient.accel_image
#check NonAffineSinkhorn.Body.Gradient.cross_surface
#print axioms NonAffineSinkhorn.Body.Gradient.cross_surface
#check NonAffineSinkhorn.Body.Gradient.image_surface
#print axioms NonAffineSinkhorn.Body.Gradient.image_surface
#check NonAffineSinkhorn.Body.Gradient.leading_surface
#print axioms NonAffineSinkhorn.Body.Gradient.leading_surface
#check NonAffineSinkhorn.Body.DepthData.surfaceTerm
#print axioms NonAffineSinkhorn.Body.DepthData.surfaceTerm
#check NonAffineSinkhorn.Body.DepthData.boundary_eq
#print axioms NonAffineSinkhorn.Body.DepthData.boundary_eq

-- Symmetry.lean
#check NonAffineSinkhorn.Model.symmetric
#print axioms NonAffineSinkhorn.Model.symmetric
#check NonAffineSinkhorn.Model.second_line
#print axioms NonAffineSinkhorn.Model.second_line
#check NonAffineSinkhorn.Model.second_symmetric
#print axioms NonAffineSinkhorn.Model.second_symmetric
#check NonAffineSinkhorn.Frame.multilinear
#print axioms NonAffineSinkhorn.Frame.multilinear
#check NonAffineSinkhorn.Frame.multilinear_apply
#print axioms NonAffineSinkhorn.Frame.multilinear_apply
#check NonAffineSinkhorn.Frame.action
#print axioms NonAffineSinkhorn.Frame.action
#check NonAffineSinkhorn.Frame.swap
#print axioms NonAffineSinkhorn.Frame.swap
#check NonAffineSinkhorn.Frame.selfadjoint
#print axioms NonAffineSinkhorn.Frame.selfadjoint

-- Tangential.lean
#check NonAffineSinkhorn.Slice.Quad
#print axioms NonAffineSinkhorn.Slice.Quad
#check NonAffineSinkhorn.Slice.tangent
#print axioms NonAffineSinkhorn.Slice.tangent
#check NonAffineSinkhorn.Slice.projectedForm
#print axioms NonAffineSinkhorn.Slice.projectedForm
#check NonAffineSinkhorn.Slice.polynomial
#print axioms NonAffineSinkhorn.Slice.polynomial
#check NonAffineSinkhorn.Slice.tangentTrace
#print axioms NonAffineSinkhorn.Slice.tangentTrace
#check NonAffineSinkhorn.Slice.quadratic_average
#print axioms NonAffineSinkhorn.Slice.quadratic_average
#check NonAffineSinkhorn.Slice.linear_average
#print axioms NonAffineSinkhorn.Slice.linear_average
#check NonAffineSinkhorn.Slice.polynomial_int
#print axioms NonAffineSinkhorn.Slice.polynomial_int
#check NonAffineSinkhorn.Slice.plane_average
#print axioms NonAffineSinkhorn.Slice.plane_average

-- TargetCurvature.lean
#check NonAffineSinkhorn.Body.boundary_derivative
#print axioms NonAffineSinkhorn.Body.boundary_derivative
#check NonAffineSinkhorn.Body.Gradient.domainMap
#print axioms NonAffineSinkhorn.Body.Gradient.domainMap
#check NonAffineSinkhorn.Body.Gradient.traces_inverse
#print axioms NonAffineSinkhorn.Body.Gradient.traces_inverse
#check NonAffineSinkhorn.Body.Gradient.transported_normal
#print axioms NonAffineSinkhorn.Body.Gradient.transported_normal
#check NonAffineSinkhorn.Body.Gradient.image_curvature
#print axioms NonAffineSinkhorn.Body.Gradient.image_curvature

-- TargetSurface.lean
#check NonAffineSinkhorn.Body.Gradient.imageWeight
#print axioms NonAffineSinkhorn.Body.Gradient.imageWeight
#check NonAffineSinkhorn.Body.Gradient.imageWeight_cont
#print axioms NonAffineSinkhorn.Body.Gradient.imageWeight_cont
#check NonAffineSinkhorn.Body.Gradient.imageWeight_nonneg
#print axioms NonAffineSinkhorn.Body.Gradient.imageWeight_nonneg
#check NonAffineSinkhorn.Body.Gradient.imageTip_embedding
#print axioms NonAffineSinkhorn.Body.Gradient.imageTip_embedding
#check NonAffineSinkhorn.Body.Gradient.target_measure
#print axioms NonAffineSinkhorn.Body.Gradient.target_measure
#check NonAffineSinkhorn.Body.Gradient.target_integral
#print axioms NonAffineSinkhorn.Body.Gradient.target_integral

-- Tensor.lean
#check NonAffineSinkhorn.Frame.lin
#print axioms NonAffineSinkhorn.Frame.lin
#check NonAffineSinkhorn.Frame.tensor
#print axioms NonAffineSinkhorn.Frame.tensor
#check NonAffineSinkhorn.Frame.tensor_eval
#print axioms NonAffineSinkhorn.Frame.tensor_eval
#check NonAffineSinkhorn.Frame.tensor_trace
#print axioms NonAffineSinkhorn.Frame.tensor_trace
#check NonAffineSinkhorn.Frame.tensor_trace_square
#print axioms NonAffineSinkhorn.Frame.tensor_trace_square
#check NonAffineSinkhorn.Frame.ray_first
#print axioms NonAffineSinkhorn.Frame.ray_first
#check NonAffineSinkhorn.Frame.ray_second
#print axioms NonAffineSinkhorn.Frame.ray_second
#check NonAffineSinkhorn.Frame.cubic
#print axioms NonAffineSinkhorn.Frame.cubic
#check NonAffineSinkhorn.Frame.log_ratio
#print axioms NonAffineSinkhorn.Frame.log_ratio
#check NonAffineSinkhorn.Frame.trace_derivative
#print axioms NonAffineSinkhorn.Frame.trace_derivative
#check NonAffineSinkhorn.Frame.coeff_eq
#print axioms NonAffineSinkhorn.Frame.coeff_eq
#check NonAffineSinkhorn.Frame.W_eq
#print axioms NonAffineSinkhorn.Frame.W_eq

-- ThreeScales.lean
#check NonAffineSinkhorn.Recovery.offset
#print axioms NonAffineSinkhorn.Recovery.offset
#check NonAffineSinkhorn.Recovery.leading
#print axioms NonAffineSinkhorn.Recovery.leading
#check NonAffineSinkhorn.Recovery.second
#print axioms NonAffineSinkhorn.Recovery.second
#check NonAffineSinkhorn.Recovery.residual
#print axioms NonAffineSinkhorn.Recovery.residual
#check NonAffineSinkhorn.Recovery.sequence
#print axioms NonAffineSinkhorn.Recovery.sequence
#check NonAffineSinkhorn.Recovery.four_power
#print axioms NonAffineSinkhorn.Recovery.four_power
#check NonAffineSinkhorn.Recovery.decompose
#print axioms NonAffineSinkhorn.Recovery.decompose
#check NonAffineSinkhorn.Recovery.second_identity
#print axioms NonAffineSinkhorn.Recovery.second_identity
#check NonAffineSinkhorn.Recovery.perturbation
#print axioms NonAffineSinkhorn.Recovery.perturbation
#check NonAffineSinkhorn.Recovery.bounded
#print axioms NonAffineSinkhorn.Recovery.bounded
#check NonAffineSinkhorn.Recovery.lower_orders
#print axioms NonAffineSinkhorn.Recovery.lower_orders
#check NonAffineSinkhorn.Recovery.second_bound
#print axioms NonAffineSinkhorn.Recovery.second_bound
#check NonAffineSinkhorn.Recovery.second_error
#print axioms NonAffineSinkhorn.Recovery.second_error

-- Trace.lean
#check NonAffineSinkhorn.Trace.phase
#print axioms NonAffineSinkhorn.Trace.phase
#check NonAffineSinkhorn.Trace.osc
#print axioms NonAffineSinkhorn.Trace.osc
#check NonAffineSinkhorn.Trace.phase_bound
#print axioms NonAffineSinkhorn.Trace.phase_bound
#check NonAffineSinkhorn.Trace.log_one_lip
#print axioms NonAffineSinkhorn.Trace.log_one_lip
#check NonAffineSinkhorn.Trace.osc_bound
#print axioms NonAffineSinkhorn.Trace.osc_bound
#check NonAffineSinkhorn.Trace.osc_lip_ordered
#print axioms NonAffineSinkhorn.Trace.osc_lip_ordered
#check NonAffineSinkhorn.Trace.osc_lipschitz
#print axioms NonAffineSinkhorn.Trace.osc_lipschitz
#check NonAffineSinkhorn.Trace.angle
#print axioms NonAffineSinkhorn.Trace.angle
#check NonAffineSinkhorn.Trace.step
#print axioms NonAffineSinkhorn.Trace.step
#check NonAffineSinkhorn.Trace.angle_top
#print axioms NonAffineSinkhorn.Trace.angle_top
#check NonAffineSinkhorn.Trace.step_zero
#print axioms NonAffineSinkhorn.Trace.step_zero
#check NonAffineSinkhorn.Trace.phase_limit
#print axioms NonAffineSinkhorn.Trace.phase_limit
#check NonAffineSinkhorn.Trace.moment
#print axioms NonAffineSinkhorn.Trace.moment
#check NonAffineSinkhorn.Trace.layer
#print axioms NonAffineSinkhorn.Trace.layer
#check NonAffineSinkhorn.Trace.layer_limit
#print axioms NonAffineSinkhorn.Trace.layer_limit
#check NonAffineSinkhorn.Trace.difference
#print axioms NonAffineSinkhorn.Trace.difference
#check NonAffineSinkhorn.Trace.difference_limit
#print axioms NonAffineSinkhorn.Trace.difference_limit
#check NonAffineSinkhorn.Trace.difference_no_limit
#print axioms NonAffineSinkhorn.Trace.difference_no_limit
#check NonAffineSinkhorn.Trace.actual_profile_obstruction
#print axioms NonAffineSinkhorn.Trace.actual_profile_obstruction

-- Transport.lean
#check NonAffineSinkhorn.sqCost
#print axioms NonAffineSinkhorn.sqCost
#check NonAffineSinkhorn.bregman
#print axioms NonAffineSinkhorn.bregman
#check NonAffineSinkhorn.symCost
#print axioms NonAffineSinkhorn.symCost
#check NonAffineSinkhorn.leftPot
#print axioms NonAffineSinkhorn.leftPot
#check NonAffineSinkhorn.rightPot
#print axioms NonAffineSinkhorn.rightPot
#check NonAffineSinkhorn.cost_split
#print axioms NonAffineSinkhorn.cost_split
#check NonAffineSinkhorn.sym_split
#print axioms NonAffineSinkhorn.sym_split
#check NonAffineSinkhorn.midpoint_chord
#print axioms NonAffineSinkhorn.midpoint_chord
#check NonAffineSinkhorn.logSym
#print axioms NonAffineSinkhorn.logSym
#check NonAffineSinkhorn.tilt
#print axioms NonAffineSinkhorn.tilt
#check NonAffineSinkhorn.tilt_skew
#print axioms NonAffineSinkhorn.tilt_skew
#check NonAffineSinkhorn.trialL
#print axioms NonAffineSinkhorn.trialL
#check NonAffineSinkhorn.trialR
#print axioms NonAffineSinkhorn.trialR
#check NonAffineSinkhorn.trial_split
#print axioms NonAffineSinkhorn.trial_split
#check NonAffineSinkhorn.sinkhorn
#print axioms NonAffineSinkhorn.sinkhorn
#check NonAffineSinkhorn.diagonal_margins
#print axioms NonAffineSinkhorn.diagonal_margins
#check NonAffineSinkhorn.transport_cert
#print axioms NonAffineSinkhorn.transport_cert
#check NonAffineSinkhorn.graph_optimal
#print axioms NonAffineSinkhorn.graph_optimal
#check NonAffineSinkhorn.graph_dual
#print axioms NonAffineSinkhorn.graph_dual
#check NonAffineSinkhorn.graph_cost_bound
#print axioms NonAffineSinkhorn.graph_cost_bound

-- Transverse.lean
#check NonAffineSinkhorn.positive_min
#print axioms NonAffineSinkhorn.positive_min
#check NonAffineSinkhorn.Cone.rate
#print axioms NonAffineSinkhorn.Cone.rate
#check NonAffineSinkhorn.Cone.accel
#print axioms NonAffineSinkhorn.Cone.accel
#check NonAffineSinkhorn.Cone.line_cont
#print axioms NonAffineSinkhorn.Cone.line_cont
#check NonAffineSinkhorn.Cone.line_zero
#print axioms NonAffineSinkhorn.Cone.line_zero
#check NonAffineSinkhorn.Cone.line_mem
#print axioms NonAffineSinkhorn.Cone.line_mem
#check NonAffineSinkhorn.Model.Defining.supporting
#print axioms NonAffineSinkhorn.Model.Defining.supporting
#check NonAffineSinkhorn.Model.Defining.transverse
#print axioms NonAffineSinkhorn.Model.Defining.transverse
#check NonAffineSinkhorn.Model.Defining.rate_cont
#print axioms NonAffineSinkhorn.Model.Defining.rate_cont
#check NonAffineSinkhorn.Model.Defining.rate_pos
#print axioms NonAffineSinkhorn.Model.Defining.rate_pos
#check NonAffineSinkhorn.Model.Defining.depth_error
#print axioms NonAffineSinkhorn.Model.Defining.depth_error
#check NonAffineSinkhorn.Model.Defining.depth_lower
#print axioms NonAffineSinkhorn.Model.Defining.depth_lower

-- TwoScale.lean
#check NonAffineSinkhorn.cube_right
#print axioms NonAffineSinkhorn.cube_right
#check NonAffineSinkhorn.eliminate_lead
#print axioms NonAffineSinkhorn.eliminate_lead
#check NonAffineSinkhorn.twoScale
#print axioms NonAffineSinkhorn.twoScale
#check NonAffineSinkhorn.two_scale_bound
#print axioms NonAffineSinkhorn.two_scale_bound
#check NonAffineSinkhorn.modulated_expansion
#print axioms NonAffineSinkhorn.modulated_expansion
#check NonAffineSinkhorn.two_scale_error
#print axioms NonAffineSinkhorn.two_scale_error
#check NonAffineSinkhorn.two_scale_limit_iff
#print axioms NonAffineSinkhorn.two_scale_limit_iff
#check NonAffineSinkhorn.two_scale_criterion
#print axioms NonAffineSinkhorn.two_scale_criterion

-- Volume.lean
#check NonAffineSinkhorn.Repair.weighted_real
#print axioms NonAffineSinkhorn.Repair.weighted_real
#check NonAffineSinkhorn.Repair.subtype_ball
#print axioms NonAffineSinkhorn.Repair.subtype_ball
#check NonAffineSinkhorn.Repair.convex_lower
#print axioms NonAffineSinkhorn.Repair.convex_lower
#check NonAffineSinkhorn.Repair.ball_upper
#print axioms NonAffineSinkhorn.Repair.ball_upper
#check NonAffineSinkhorn.Repair.ball_density
#print axioms NonAffineSinkhorn.Repair.ball_density

-- WallIntegral.lean
#check NonAffineSinkhorn.Cone.wall
#print axioms NonAffineSinkhorn.Cone.wall
#check NonAffineSinkhorn.Cone.wall_integral
#print axioms NonAffineSinkhorn.Cone.wall_integral
#check NonAffineSinkhorn.Cone.evaluate
#print axioms NonAffineSinkhorn.Cone.evaluate

-- Wave.lean
#check NonAffineSinkhorn.Radial.smooth_flat
#print axioms NonAffineSinkhorn.Radial.smooth_flat
#check NonAffineSinkhorn.Radial.flat_limit
#print axioms NonAffineSinkhorn.Radial.flat_limit
#check NonAffineSinkhorn.Radial.wave_no_limit
#print axioms NonAffineSinkhorn.Radial.wave_no_limit
#check NonAffineSinkhorn.Radial.explicit_counterexample
#print axioms NonAffineSinkhorn.Radial.explicit_counterexample

-- WaveAsymptotics.lean
#check NonAffineSinkhorn.Radial.openBias
#print axioms NonAffineSinkhorn.Radial.openBias
#check NonAffineSinkhorn.Radial.openLead
#print axioms NonAffineSinkhorn.Radial.openLead
#check NonAffineSinkhorn.Radial.ratio
#print axioms NonAffineSinkhorn.Radial.ratio
#check NonAffineSinkhorn.Radial.controlB
#print axioms NonAffineSinkhorn.Radial.controlB
#check NonAffineSinkhorn.Radial.centre
#print axioms NonAffineSinkhorn.Radial.centre
#check NonAffineSinkhorn.Radial.amplitude
#print axioms NonAffineSinkhorn.Radial.amplitude
#check NonAffineSinkhorn.Radial.openBias_eq
#print axioms NonAffineSinkhorn.Radial.openBias_eq
#check NonAffineSinkhorn.Radial.common_surface
#print axioms NonAffineSinkhorn.Radial.common_surface
#check NonAffineSinkhorn.Radial.control_limit
#print axioms NonAffineSinkhorn.Radial.control_limit
#check NonAffineSinkhorn.Radial.amplitude_pos
#print axioms NonAffineSinkhorn.Radial.amplitude_pos
#check NonAffineSinkhorn.Radial.ratio_difference
#print axioms NonAffineSinkhorn.Radial.ratio_difference
#check NonAffineSinkhorn.Radial.wave_drift
#print axioms NonAffineSinkhorn.Radial.wave_drift
#check NonAffineSinkhorn.Radial.wave_bound
#print axioms NonAffineSinkhorn.Radial.wave_bound
#check NonAffineSinkhorn.Radial.wave_phase
#print axioms NonAffineSinkhorn.Radial.wave_phase
#check NonAffineSinkhorn.Radial.wave_cluster
#print axioms NonAffineSinkhorn.Radial.wave_cluster

-- WaveDomain.lean
#check NonAffineSinkhorn.Radial.unitBody
#print axioms NonAffineSinkhorn.Radial.unitBody
#check NonAffineSinkhorn.Radial.polynomial
#print axioms NonAffineSinkhorn.Radial.polynomial
#check NonAffineSinkhorn.Radial.open_image
#print axioms NonAffineSinkhorn.Radial.open_image
#check NonAffineSinkhorn.Radial.wave_data
#print axioms NonAffineSinkhorn.Radial.wave_data
#check NonAffineSinkhorn.Radial.no_coefficient
#print axioms NonAffineSinkhorn.Radial.no_coefficient
#check NonAffineSinkhorn.Radial.surface_remainder_fails
#print axioms NonAffineSinkhorn.Radial.surface_remainder_fails

-- Wick.lean
#check NonAffineSinkhorn.Gaussian.H
#print axioms NonAffineSinkhorn.Gaussian.H
#check NonAffineSinkhorn.Gaussian.polarization
#print axioms NonAffineSinkhorn.Gaussian.polarization
#check NonAffineSinkhorn.Gaussian.wickPair
#print axioms NonAffineSinkhorn.Gaussian.wickPair
#check NonAffineSinkhorn.Gaussian.pairJet
#print axioms NonAffineSinkhorn.Gaussian.pairJet
#check NonAffineSinkhorn.Gaussian.projected_orthogonal
#print axioms NonAffineSinkhorn.Gaussian.projected_orthogonal
#check NonAffineSinkhorn.Gaussian.wick_pair
#print axioms NonAffineSinkhorn.Gaussian.wick_pair
#check NonAffineSinkhorn.Gaussian.pair_jet
#print axioms NonAffineSinkhorn.Gaussian.pair_jet
#check NonAffineSinkhorn.Gaussian.cubicSq
#print axioms NonAffineSinkhorn.Gaussian.cubicSq
#check NonAffineSinkhorn.Gaussian.traceSq
#print axioms NonAffineSinkhorn.Gaussian.traceSq
#check NonAffineSinkhorn.Gaussian.tensorJet
#print axioms NonAffineSinkhorn.Gaussian.tensorJet
#check NonAffineSinkhorn.Gaussian.projected
#print axioms NonAffineSinkhorn.Gaussian.projected
#check NonAffineSinkhorn.Gaussian.projected_integral
#print axioms NonAffineSinkhorn.Gaussian.projected_integral
#check NonAffineSinkhorn.Gaussian.tensor_integral
#print axioms NonAffineSinkhorn.Gaussian.tensor_integral
#check NonAffineSinkhorn.Gaussian.tensor_average
#print axioms NonAffineSinkhorn.Gaussian.tensor_average

-- Window.lean
#check NonAffineSinkhorn.Slice.deficit
#print axioms NonAffineSinkhorn.Slice.deficit
#check NonAffineSinkhorn.Slice.jump_meas
#print axioms NonAffineSinkhorn.Slice.jump_meas
#check NonAffineSinkhorn.Slice.strip_meas
#print axioms NonAffineSinkhorn.Slice.strip_meas
#check NonAffineSinkhorn.Slice.strip_eq
#print axioms NonAffineSinkhorn.Slice.strip_eq
#check NonAffineSinkhorn.Slice.regular_meas
#print axioms NonAffineSinkhorn.Slice.regular_meas
#check NonAffineSinkhorn.Slice.split_deficit
#print axioms NonAffineSinkhorn.Slice.split_deficit
#check NonAffineSinkhorn.Slice.deficit_bound
#print axioms NonAffineSinkhorn.Slice.deficit_bound
