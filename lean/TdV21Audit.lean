module

public import TdV21CompensatedAndPalette

/-!
# Axiom Audit for `TdV21CompensatedAndPalette`

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.
License: MIT

Checks all 28 public theorem declarations of `TdV21CompensatedAndPalette.lean`
(100% coverage, zero omitted helpers). The build fails if any declaration depends
on anything other than Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

/-! ### Part 1: Compensated Second-Order Local Law and Marginal Cancellation (8 theorems) -/

/-- info: 'TdV21.CompensatedAndPalette.sum_sigma_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.sum_sigma_eq_zero

/-- info: 'TdV21.CompensatedAndPalette.edgeQuadSum_eq_sum_edgeFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.edgeQuadSum_eq_sum_edgeFinset

/-- info: 'TdV21.CompensatedAndPalette.compPsiDelta_add_free_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.compPsiDelta_add_free_pair

/-- info: 'TdV21.CompensatedAndPalette.weighted_avg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.weighted_avg_one

/-- info: 'TdV21.CompensatedAndPalette.weighted_avg_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.weighted_avg_sigma

/-- info: 'TdV21.CompensatedAndPalette.weighted_avg_forbDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.weighted_avg_forbDeg

/-- info: 'TdV21.CompensatedAndPalette.weighted_avg_compTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.weighted_avg_compTheta

/-- info: 'TdV21.CompensatedAndPalette.compensated_marginal_cancellation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.compensated_marginal_cancellation_exact

/-! ### Part 2: Exact Finite Edge-Deletion Telescoping Identity (6 theorems) -/

/-- info: 'TdV21.CompensatedAndPalette.abel_summation_by_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.abel_summation_by_parts

/-- info: 'TdV21.CompensatedAndPalette.EdgeDeletionStep.meanDeg_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.EdgeDeletionStep.meanDeg_eq

/-- info: 'TdV21.CompensatedAndPalette.EdgeDeletionStep.sigma_prev_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.EdgeDeletionStep.sigma_prev_eq

/-- info: 'TdV21.CompensatedAndPalette.quadPotential_step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.quadPotential_step_exact

/-- info: 'TdV21.CompensatedAndPalette.varPotential_step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.varPotential_step_exact

/-- info: 'TdV21.CompensatedAndPalette.compensated_edge_deletion_telescoping_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.compensated_edge_deletion_telescoping_exact

/-! ### Part 3: Palette Variance Rate, Taylor Law, and Invariant-Restricted Decoupling (11 theorems) -/

/-- info: 'TdV21.CompensatedAndPalette.uExp_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.uExp_const

/-- info: 'TdV21.CompensatedAndPalette.palette_variance_rate_from_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.palette_variance_rate_from_moments

/-- info: 'TdV21.CompensatedAndPalette.palette_variance_le_inv_three_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.palette_variance_le_inv_three_k

/-- info: 'TdV21.CompensatedAndPalette.actionInvariant_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.actionInvariant_closure

/-- info: 'TdV21.CompensatedAndPalette.decoupling_prod_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.decoupling_prod_induction

/-- info: 'TdV21.CompensatedAndPalette.tuple_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.tuple_product_bound

/-- info: 'TdV21.CompensatedAndPalette.tuple_centered_sq_product_O_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.tuple_centered_sq_product_O_g

/-- info: 'TdV21.CompensatedAndPalette.neg_log_one_sub_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.neg_log_one_sub_bounds

/-- info: 'TdV21.CompensatedAndPalette.palette_log_taylor_exact_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.palette_log_taylor_exact_bounds

/-- info: 'TdV21.CompensatedAndPalette.palette_log_taylor_one_over_6k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.palette_log_taylor_one_over_6k

/-- info: 'TdV21.CompensatedAndPalette.palette_log_taylor_second_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.palette_log_taylor_second_order

/-! ### Part 4: Bounded-Horizon Abstract Contraction Recursion (3 theorems) -/

/-- info: 'TdV21.CompensatedAndPalette.bounded_horizon_contraction_iteration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.bounded_horizon_contraction_iteration

/-- info: 'TdV21.CompensatedAndPalette.bounded_horizon_contraction_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.bounded_horizon_contraction_geometric

/-- info: 'TdV21.CompensatedAndPalette.centered_prescription_average_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdV21.CompensatedAndPalette.centered_prescription_average_vanishing
