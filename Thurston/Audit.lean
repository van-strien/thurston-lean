import Thurston.Core.HilbertQuadraticDecay
import Thurston.Core.LevyCycleChains
import Thurston.Core.RiemannHurwitzPoles
import Thurston.Core.HyperbolicAnnulusArea
import Thurston.Core.PerronObstructionBounds
import Thurston.Core.PushforwardHolomorphic
import Thurston.Core.CoveringAreaPushforward
import Thurston.Core.IterateMatrix
import Thurston.Core.LevyObstruction
import Thurston.Core.BoundedOrbitFixedPoint
import Thurston.Core.PersistenceContradiction
import Thurston.Core.RationalComponentTree
import Thurston.Core.FiniteCoverSelection
import Thurston.Core.HyperbolicCircumcenter
import Thurston.Core.TransportL1Convergence
import Thurston.Core.VerticalCylinderObstruction
import Thurston.Core.AnnulusLaurentDecay
import Thurston.Core.Counterexamples
import Thurston.Conditional.WolffDenjoy.Proof
import Thurston.Conditional.WolffDenjoy.Reductions
import Thurston.Conditional.WolffDenjoy.Interface.SanityModel
import Thurston.Conditional.MatrixSpectralRadius

/-!
# Axiom audit (`Thurston/Audit.lean`)

The build fails if any audited theorem depends on `sorryAx` or any axiom outside Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

/-! ## Core: pure Mathlib theorems (`Thurston/Core/`) -/

/--
info: 'Thurston.Core.lemma_5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.lemma_5_1

/--
info: 'Thurston.Core.lemma_5_1_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.lemma_5_1_core

/--
info: 'Thurston.Core.chain_has_levy_cycle_of_deg_one_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.chain_has_levy_cycle_of_deg_one_block

/--
info: 'Thurston.Core.chain_prod_deg_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.chain_prod_deg_ge_two_pow

/--
info: 'Thurston.Core.cor_poles_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.cor_poles_lower_bound

/--
info: 'Thurston.Core.cor_poles_equality_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.cor_poles_equality_rigidity

/--
info: 'Thurston.Core.lem_saturation_counting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.lem_saturation_counting

/--
info: 'Thurston.Core.lem_saturation_uniform_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.lem_saturation_uniform_bound

/--
info: 'Thurston.Core.annulus_mod_mul_sq_le_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.annulus_mod_mul_sq_le_area

/--
info: 'Thurston.Core.hyparea_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.hyparea_sum_le

/--
info: 'Thurston.Core.necessity_no_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.necessity_no_obstruction

/--
info: 'Thurston.Core.ep_matrix_entries_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.ep_matrix_entries_bounded

/--
info: 'Thurston.Core.ep_matrix_eig_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.ep_matrix_eig_le_one

/--
info: 'Thurston.Core.pushHolomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.pushHolomorphic

/--
info: 'Thurston.Core.exists_sheetedCover_of_isCoveringMapOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.exists_sheetedCover_of_isCoveringMapOn

/--
info: 'Thurston.Core.areaFormula_of_isCoveringMapOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.areaFormula_of_isCoveringMapOn

/--
info: 'Thurston.Core.pushContraction_of_isCoveringMapOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.pushContraction_of_isCoveringMapOn

/--
info: 'Thurston.Core.pushCoeff_norm_lt_of_isCoveringMapOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.pushCoeff_norm_lt_of_isCoveringMapOn

/--
info: 'Thurston.Core.pow_thurstonMatrix_eq_sum_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.pow_thurstonMatrix_eq_sum_chains

/--
info: 'Thurston.Core.iterate_matrix_eq_sum_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.iterate_matrix_eq_sum_lifts

/--
info: 'Thurston.Core.levy_stable_multicurve_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.levy_stable_multicurve_exists

/--
info: 'Thurston.Core.levy_cycle_pow_diag_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.levy_cycle_pow_diag_ge_one

/--
info: 'Thurston.Core.spectralRadius_ge_one_of_pow_diag_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.spectralRadius_ge_one_of_pow_diag_ge_one

/--
info: 'Thurston.Core.levy_cycle_spectralRadius_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.levy_cycle_spectralRadius_ge_one

/--
info: 'Thurston.Core.levy_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.levy_obstruction

/--
info: 'Thurston.Core.cauchySeq_of_step_contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.cauchySeq_of_step_contraction

/--
info: 'Thurston.Core.prop_reduction_bounded_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.prop_reduction_bounded_orbit

/--
info: 'Thurston.Core.unbounded_orbit_of_no_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.unbounded_orbit_of_no_fixedPoint

/--
info: 'Thurston.Core.properSpace_strict_contraction_bounded_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.properSpace_strict_contraction_bounded_orbit

/--
info: 'Thurston.Core.rayModulus_tendsto_zero_of_nonvertical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.rayModulus_tendsto_zero_of_nonvertical

/--
info: 'Thurston.Core.rayModulus_exists_hitting_time' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.rayModulus_exists_hitting_time

/--
info: 'Thurston.Core.tendsto_coverage_of_sequential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.tendsto_coverage_of_sequential

/--
info: 'Thurston.Core.persistence_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.persistence_contradiction

/--
info: 'Thurston.Core.persistence_contradiction_rayModulus_of_sequential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.persistence_contradiction_rayModulus_of_sequential

/--
info: 'Thurston.Core.card_nonflat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.card_nonflat_le

/--
info: 'Thurston.Core.rat_components_j_star_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.rat_components_j_star_bound

/--
info: 'Thurston.Core.no_node_pole_at_depth_ge_r' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.no_node_pole_at_depth_ge_r

/--
info: 'Thurston.Core.flat_step_unramified_at_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.flat_step_unramified_at_node

/--
info: 'Thurston.Core.no_flat_run_with_node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.no_flat_run_with_node

/--
info: 'Thurston.Core.thm_rat_components_combinatorial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.thm_rat_components_combinatorial

/--
info: 'Thurston.Core.exists_sheet_density_gt_of_bounded_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.exists_sheet_density_gt_of_bounded_fiber

/--
info: 'Thurston.Core.fiber_alignment_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.fiber_alignment_defect_le

/--
info: 'Thurston.Core.fiber_alignment_defect_le_tsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.fiber_alignment_defect_le_tsum

/--
info: 'Thurston.Core.reach_card_ge_succ_of_orbit_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.reach_card_ge_succ_of_orbit_gt

/--
info: 'Thurston.Core.orbit_finite_and_card_le_of_mass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.orbit_finite_and_card_le_of_mass_bound

/--
info: 'Thurston.Core.subgroup_ne_top_of_finite_orbit_of_infinite_transitive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.subgroup_ne_top_of_finite_orbit_of_infinite_transitive

/--
info: 'Thurston.Core.strictMidpointSqConvex_of_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.strictMidpointSqConvex_of_convex

/--
info: 'Thurston.Core.circumcenter_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.circumcenter_exists_unique

/--
info: 'Thurston.Core.tailCircumcenter_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.tailCircumcenter_exists_unique

/--
info: 'Thurston.Core.tailCircumcenter_isometry_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.tailCircumcenter_isometry_equivariant

/--
info: 'Thurston.Core.measurable_unique_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.measurable_unique_minimizer

/--
info: 'Thurston.Core.measurable_tailCircumcenter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.measurable_tailCircumcenter

/--
info: 'Thurston.Core.ep_hilbert_decay_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.ep_hilbert_decay_core

/--
info: 'Thurston.Core.ep_hilbert_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.ep_hilbert_decay

/--
info: 'Thurston.Core.transport_L1_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.transport_L1_error_le

/--
info: 'Thurston.Core.transport_L1_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.transport_L1_tendsto_zero

/--
info: 'Thurston.Core.pushforward_ratio_tendsto_one_of_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.pushforward_ratio_tendsto_one_of_error

/--
info: 'Thurston.Core.acModulus_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.acModulus_tendsto_zero

/--
info: 'Thurston.Core.vertical_cylinder_double_cover_tsum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.vertical_cylinder_double_cover_tsum_ge

/--
info: 'Thurston.Core.tendsto_pow_zero_of_spectralRadius_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.tendsto_pow_zero_of_spectralRadius_lt_one

/--
info: 'Thurston.Core.spectralRadius_ge_one_of_pow_mulVec_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.spectralRadius_ge_one_of_pow_mulVec_sum_ge

/--
info: 'Thurston.Core.vertical_cylinder_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.vertical_cylinder_obstruction

/--
info: 'Thurston.Core.cylinder_gives_levy_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.cylinder_gives_levy_cycle

/--
info: 'Thurston.Core.simple_pole_ball_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.simple_pole_ball_integral_eq

/--
info: 'Thurston.Core.simple_pole_disk_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.simple_pole_disk_integral_le

/--
info: 'Thurston.Core.laurent_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.laurent_summable

/--
info: 'Thurston.Core.laurent_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.laurent_tail_bound

/--
info: 'Thurston.Core.laurent_annulus_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.laurent_annulus_integral_bound

/--
info: 'Thurston.Core.laurent_band_mass_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.laurent_band_mass_error_le

/--
info: 'Thurston.Core.middle_third_const_mode_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.middle_third_const_mode_bounds

/--
info: 'Thurston.Core.radialTwistHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.radialTwistHomeomorph

/--
info: 'Thurston.Core.radialTwist_no_continuous_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.radialTwist_no_continuous_extension

/--
info: 'Thurston.Core.polyMarks_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyMarks_card

/--
info: 'Thurston.Core.polyMarks_forward_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyMarks_forward_invariant

/--
info: 'Thurston.Core.polyMap2_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyMap2_fibers

/--
info: 'Thurston.Core.polyPullback_exact_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyPullback_exact_cancellation

/--
info: 'Thurston.Core.polyPullback_poles_in_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyPullback_poles_in_marks

/--
info: 'Thurston.Core.polyPushforward_zero_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Core.polyPushforward_zero_cancellation

/-! ## Conditional: proved from explicitly stated interfaces (`Thurston/Conditional/`) -/

/--
info: 'Thurston.lemma_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.lemma_2_1

/--
info: 'Thurston.theorem_2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.theorem_2_1

/--
info: 'Thurston.theorem_2_1_stated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.theorem_2_1_stated

/--
info: 'Thurston.exists_kuratowski_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.exists_kuratowski_subseq

/--
info: 'Thurston.exists_finset_coeff_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.exists_finset_coeff_bound

/--
info: 'Thurston.inter_eq_sum_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.inter_eq_sum_of_simple

/--
info: 'Thurston.finite_dim_of_invariance_of_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.finite_dim_of_invariance_of_dimension

/-- Consistency sanity model: `T = Unit`, `MF = ℝ × ℝ` satisfies `MeasuredFoliations` and
`ExtremalLength`. -/
theorem interface_has_model : ∃ inst : Thurston.MeasuredFoliations (ℝ × ℝ),
    Nonempty (@Thurston.ExtremalLength Unit (ℝ × ℝ) _ _ _ _ _ inst) :=
  ⟨Thurston.sanityMF, ⟨Thurston.sanityExt⟩⟩

/--
info: 'interface_has_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms interface_has_model

/--
info: 'Thurston.Conditional.matrix_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Conditional.matrix_lemma

/--
info: 'Thurston.Conditional.matrix_lemma_eigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Conditional.matrix_lemma_eigenvalue

/--
info: 'Thurston.Conditional.matrix_lemma_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Conditional.matrix_lemma_tendsto

/--
info: 'Thurston.Conditional.cycleMatrix_pow_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Conditional.cycleMatrix_pow_self

/--
info: 'Thurston.Conditional.cycleMatrix_eigenvalue_norm_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thurston.Conditional.cycleMatrix_eigenvalue_norm_pow
