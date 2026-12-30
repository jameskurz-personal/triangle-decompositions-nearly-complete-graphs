# Statement-Fidelity and Axiom Manifest: `TdV21CompensatedAndPalette`

- **Author:** James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.
- **License:** MIT
- **Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`
- **Coverage:** **28 / 28** public theorem declarations in `TdV21CompensatedAndPalette.lean` (`1,459` lines) audited via `#guard_msgs` in `TdV21Audit.lean` (`107` lines); zero `sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms, and `module` header on line 1 of both files.
- **Axioms:** Every declaration depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Explicit Paper-Only Boundaries

This additive Lean 4.37.0 module formalizes finite algebraic, analytic, and abstract recursion cores alongside the unchanged 125-file version 2.0 `TdHost` library. It does **not** formalize or close the following paper-only results:

- Full Section 13 compensated packing local law (genuine paired-toggle bijection invariance, restriction to allowed fresh/unoccupied vertex pairs, codegree term, and uniform probabilistic error bounds).
- Full Section 13 asymptotic edge-deletion telescoping (uniform `O(.)` bounds on the remainder sums `R_1`, `R_abel_Q`, and `R_abel_V`, harmonic-to-logarithm replacement, residual endpoint terms when `F M != bot`, and path independence).
- Full Lemma 4.10 derivation of the one-step signed contraction from approximate free/block marginals, paired-toggle discrepancy, and centered alternating-chain estimates.
- Full Lemma 6.6 concrete instantiation on `TdHost`/`StsV4` edge-disjoint degree classes (importing `TdHost.Palettes.palette_moments` and `StsV4.Colour.Disjoint.transfer`, plus proving `E[prod f_i^2] = 1 + o(1)`).
- Higher-degree version 3.0 extensions in Sections 13 to 16 (bounded-spread enumeration to `n^{1/3-eps}` and `n^{1/2-eps}`, compensated pair-marginal / maximum-entropy scaling equivalence, cubic empty-host pinning and regular-graph averages to `n^{2/3-eps}`, 3-GDDs to `g <= n^{1/2-eps}`, and growing-`k` parallel-class limit laws).

## Fidelity Breakdown (28 Public Theorems)

| Fidelity Category | Count |
| :--- | ---: |
| `exact paper statement` | 4 |
| `finite core` | 3 |
| `algebraic sub-step` | 16 |
| `abstract recursion assuming hard step` | 5 |
| **Total audited public theorems** | **28** |

## Verified SHA-256 Checksums

```text
e4b0711c50155ff023714a7061da37a26c4334960fe67e852fd1be86ec675126  TdV21CompensatedAndPalette.lean
556e39e9cdacca5631082857a27f1999ab41f5a1655103198cae9c8229f496b1  TdV21Audit.lean
```

## Per-Theorem Fidelity and Axiom Inventory (28/28 Public Theorems)

| # | Declaration | Fidelity | Helper? | Axioms | Scope Note |
| ---: | :--- | :--- | ---: | :--- | :--- |
| 1 | `sum_sigma_eq_zero` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Exact centering `sum_v sigma_v = 0`. |
| 2 | `edgeQuadSum_eq_sum_edgeFinset` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Double-counting identity relating neighbor quadratic sum to sum over `F.edgeFinset`. |
| 3 | `compPsiDelta_add_free_pair` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Exact fresh non-forbidden pair increment of `Delta Psi_comp`. |
| 4 | `weighted_avg_one` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Degree-weighted average of `1` equals `1`. |
| 5 | `weighted_avg_sigma` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Degree-weighted average of `sigma_j` equals `beta`. |
| 6 | `weighted_avg_forbDeg` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Degree-weighted average of `phi_j` equals `phi_bar + tau`. |
| 7 | `weighted_avg_compTheta` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Degree-weighted average of `theta_j` equals `tau + tau_2`. |
| 8 | `compensated_marginal_cancellation_exact` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | All-vertex (`j in V`) degree-weighted algebraic average sub-step of the compensated local law; omits constant `1`, codegree `-|F_i cap F_j|`, allowed-pair restriction, and probabilistic error bounds. |
| 9 | `abel_summation_by_parts` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Finite Abel summation-by-parts identity over `Finset.range M`. |
| 10 | `EdgeDeletionStep.meanDeg_eq` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Mean degree increment `h_{t+1} = h_t + 2/N` across one edge deletion. |
| 11 | `EdgeDeletionStep.sigma_prev_eq` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Centered degree update across one edge deletion. |
| 12 | `quadPotential_step_exact` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact Group I (`Q_t - Q_{t-1}`) finite step identity for one edge deletion. |
| 13 | `varPotential_step_exact` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact Group II (`V_t - V_{t-1}` and `beta`-term) finite step identity for one edge deletion. |
| 14 | `compensated_edge_deletion_telescoping_exact` | `finite core` | no | `propext, Classical.choice, Quot.sound` | Exact finite edge-deletion telescoping identity to `F M = bot`; does not prove uniform `O(.)` remainder bounds, harmonic-to-log replacement, residual `F M != bot` terms, or path independence. |
| 15 | `uExp_const` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Uniform expectation of a constant equals the constant. |
| 16 | `palette_variance_rate_from_moments` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Algebraic variance rewrite `E[(f-1)^2] = E[f^2] - 1` assuming second-moment bound `hmom`; `TdHost.Palettes.palette_moments` is not imported. |
| 17 | `palette_variance_le_inv_three_k` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Algebraic upper bound `1/(6(k-1)) + 7/(k-1)^2 <= 1/(3k)` for `k >= 152` assuming `hmom`. |
| 18 | `actionInvariant_closure` | `algebraic sub-step` | yes | `propext, Classical.choice, Quot.sound` | Non-vacuity and closure check proving `ActionInvariant` satisfies post-composition, constant-1, and diagonal product closure. |
| 19 | `decoupling_prod_induction` | `abstract recursion assuming hard step` | no | `propext, Classical.choice, Quot.sound` | Invariant-restricted single-coordinate decoupling induction assuming `htransfer` only for `InvCoord`-invariant and `InvTuple`-invariant nonnegative functions; transfer inequality itself is assumed. |
| 20 | `tuple_product_bound` | `abstract recursion assuming hard step` | no | `propext, Classical.choice, Quot.sound` | Invariant-restricted `|J|`-fold product bound at `c = 1 + 6/k` assuming `htransfer`; `StsV4.Colour.Disjoint.transfer` is not imported and full Lemma 6.6 remains paper-only. |
| 21 | `tuple_centered_sq_product_O_g` | `abstract recursion assuming hard step` | no | `propext, Classical.choice, Quot.sound` | Invariant-restricted centered-square product bound assuming `htransfer`, `hmean`, and `hmom`; full Lemma 6.6 (including `E[prod f_i^2] = 1 + o(1)` and concrete palette classes) remains paper-only. |
| 22 | `neg_log_one_sub_bounds` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Self-contained 5th-order two-sided analytic Taylor bracket for `-log(1 - u)` on `[0, 1/2]`. |
| 23 | `palette_log_taylor_exact_bounds` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Self-contained non-asymptotic two-sided bracket for `((k-1)^2/2) log((k-1)/(k-2)) - k/2 + 1/4` for all real `k >= 3`. |
| 24 | `palette_log_taylor_one_over_6k` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Self-contained exact quantitative Taylor bound `1/(6k) +/- 1/k^2` for all real `k >= 3`. |
| 25 | `palette_log_taylor_second_order` | `exact paper statement` | no | `propext, Classical.choice, Quot.sound` | Self-contained second-order Taylor refinement `1/(6k) + 7/(24k^2) +/- 2/k^3` for all real `k >= 4`. |
| 26 | `bounded_horizon_contraction_iteration` | `abstract recursion assuming hard step` | no | `propext, Classical.choice, Quot.sound` | Bounded-horizon abstract contraction recursion restricting `hstep_rec` to `M + step <= M_0 + t * step` (contraction step assumed; Lemma 4.10 derivation remains paper-only). |
| 27 | `bounded_horizon_contraction_geometric` | `abstract recursion assuming hard step` | no | `propext, Classical.choice, Quot.sound` | Bounded-horizon geometric-series corollary restricting `hstep_rec` to `M + step <= M_0 + t * step` (contraction step assumed; Lemma 4.10 derivation remains paper-only). |
| 28 | `centered_prescription_average_vanishing` | `algebraic sub-step` | no | `propext, Classical.choice, Quot.sound` | Algebraic check that a centered finite average vanishes at `emptyPres` and incompatible prescriptions; does not certify packing existence or Lemma 4.10. |
