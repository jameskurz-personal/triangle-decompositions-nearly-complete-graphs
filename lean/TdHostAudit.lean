module

public import TdHostSolution
public import TdHost

/-!
# Axiom audit

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The ten theorems of `TdHostSolution` and the main theorems of the sections. The build fails if one of them depends on
anything but the three standard axioms. `AxiomSweep` checks all constants of the library.
-/

/-! ### The ten main statements -/

/-- info: 'PalomarTdHost.main_thm_1_1_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.main_thm_1_1_i

/-- info: 'PalomarTdHost.main_thm_1_1_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.main_thm_1_1_ii

/-- info: 'PalomarTdHost.cor_1_2_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.cor_1_2_regular

/-- info: 'PalomarTdHost.thm_1_3_a_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.thm_1_3_a_mean

/-- info: 'PalomarTdHost.thm_1_3_b_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.thm_1_3_b_compare

/-- info: 'PalomarTdHost.thm_1_3_c_typical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.thm_1_3_c_typical

/-- info: 'PalomarTdHost.cor_1_4_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.cor_1_4_partial

/-- info: 'PalomarTdHost.cor_1_4_partial_o1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.cor_1_4_partial_o1

/-- info: 'PalomarTdHost.cor_1_5_parallel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.cor_1_5_parallel

/-- info: 'PalomarTdHost.cor_1_6_gdd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PalomarTdHost.cor_1_6_gdd

/-! ### Section 2 -/

/-- info: 'TdHost.Inputs.partial_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Inputs.partial_count

/-! ### Section 3 -/

/-- info: 'TdHost.chain_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.chain_count

/-- info: 'TdHost.smoothing_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.smoothing_ratio

/-- info: 'TdHost.empty_tests_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.empty_tests_ratio

/-- info: 'TdHost.random_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.random_graph

/-! ### Section 4. The statements in `TdHost.AllTests` have no smoothing input -/

/-- info: 'TdHost.LocalLaw.local_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.LocalLaw.local_law

/-- info: 'TdHost.AllTests.local_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.local_law

/-- info: 'TdHost.AllTests.one_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.one_pair

/-- info: 'TdHost.AllTests.switch_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.switch_law

/-! ### Section 5 -/

/-- info: 'TdHost.AllTests.pinning_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.pinning_ratio

/-- info: 'TdHost.AllTests.pinning_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.pinning_count

/-- info: 'TdHost.AllTests.pinning_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.pinning_input

/-! ### Section 6. Proposition 6.1 is `palette_moments` (finite bounds) and `palette_limits`; Proposition 6.5 is
`tuple_moments` and `tuple_limits` -/

/-- info: 'TdHost.Palettes.palette_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Palettes.palette_moments

/-- info: 'TdHost.Palettes.palette_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Palettes.palette_limits

/-- info: 'TdHost.Palettes.tuple_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Palettes.tuple_moments

/-- info: 'TdHost.Palettes.tuple_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Palettes.tuple_limits

/-! ### Section 7 -/

/-- info: 'TdHost.AllTests.all_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.all_tests

/-- info: 'TdHost.AllTests.all_tests_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.all_tests_ratio

/-- info: 'TdHost.AllTests.switch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.switch_all

/-- info: 'TdHost.AllTests.switch_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.AllTests.switch_input

/-! ### Section 8 -/

/-- info: 'TdHost.Removal.removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Removal.removal

/-! ### Section 9 -/

/-- info: 'TdHost.Reserve.proposition_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Reserve.proposition_9_1

/-- info: 'TdHost.Main.proposition_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Main.proposition_9_1

/-! ### The inputs of Section 10 -/

/-- info: 'TdHost.Main.testsInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Main.testsInput

/-- info: 'TdHost.Main.lawInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Main.lawInput

/-- info: 'TdHost.Main.allTestsSwitchInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Main.allTestsSwitchInput

/-- info: 'TdHost.Main.removalInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Main.removalInput

/-! ### Sections 11 and 12 -/

/-- info: 'TdHost.mckay_wormald' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.mckay_wormald

/-- info: 'TdHost.mckay_wormald_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.mckay_wormald_bound

/-- info: 'TdHost.mean_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.mean_triangles

/-- info: 'TdHost.thm_1_3_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.thm_1_3_a

/-- info: 'TdHost.thm_1_3_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.thm_1_3_b

/-- info: 'TdHost.Partition.partition_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TdHost.Partition.partition_count
