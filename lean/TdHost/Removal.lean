module

public import TdHost.Removal.Powers
public import TdHost.Removal.Bounds

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Filter

/-- Proposition 8.1. The formula for tested counts, positivity of both
endpoints and the estimates on the entire path are independent of Section 7.
The only use of the input is at the original graph. -/
theorem proposition_8_1 (J : AllTestsEndpointInput) :
    ∀ (κ c C : ℝ), 0 < κ → κ < 1/100 → 0 < c → 0 ≤ C →
    ∀ (A : ℕ) (ω : ℕ → ℝ), Tendsto ω atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, Growth κ c N k →
    ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      (∀ v, k-2 ≤ d v ∧ d v ≤ k) → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 →
      (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      ((DeltaPlus G:ℝ)^3 ≤ k / ω N ∨
        ((DeltaPlus G:ℝ)^2 ≤ k / ω N ∧ ∀ u v, (forbDeg G u:ℝ) - forbDeg G v ≤ C)) →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty ∧
      ∃ θ : ℝ, |θ| ≤ ε ∧ ((Omega G d).card:ℝ) =
        (1+θ) * (Omega ⊥ (delta G d)).card * factor G d := by
  intro κ c C hk hu hc hC A ω hw ε he
  obtain ⟨n,H⟩ := eventually_atTop.mp (full_product J hk hu hc hC A hw he)
  refine ⟨n,?_⟩
  intro N hn k hg G d hd hf hp h6 e
  obtain ⟨s,t,h,_⟩ := H N hn k hg G d hd hf hp h6 e
  exact ⟨s,t,h⟩

/-- info: 'TdHost.Removal.Fan.augment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Fan.augment

/-- info: 'TdHost.Removal.Fan.vizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Fan.vizing

/-- info: 'TdHost.Removal.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.balance

/-- info: 'TdHost.Removal.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.ordered

/-- info: 'TdHost.Removal.balanced_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.balanced_order

/-- info: 'TdHost.Removal.arbitrary_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.arbitrary_order

/-- info: 'TdHost.Removal.colour_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.colour_order

/-- info: 'TdHost.Removal.Run.totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Run.totals

/-- info: 'TdHost.Removal.Run.triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Run.triangles

/-- info: 'TdHost.Removal.Run.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Run.telescope

/-- info: 'TdHost.Removal.Run.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Run.product

/-- info: 'TdHost.Removal.Run.log_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Run.log_product

/-- info: 'TdHost.Removal.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.sandwich

/-- info: 'TdHost.Removal.mass_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.mass_mono

/-- info: 'TdHost.Removal.smooth_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.smooth_input

/-- info: 'TdHost.Removal.pair_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.pair_law

/-- info: 'TdHost.Removal.one_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.one_step

/-- info: 'TdHost.Removal.pin_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.pin_tests

/-- info: 'TdHost.Removal.pin_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.pin_law

/-- info: 'TdHost.Removal.empty_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.empty_positive

/-- info: 'TdHost.Removal.log_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.log_ratio

/-- info: 'TdHost.Removal.one_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.one_log

/-- info: 'TdHost.Removal.Accum.product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Accum.product

/-- info: 'TdHost.Removal.Accum.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Accum.formula

/-- info: 'TdHost.Removal.run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.run_bound

/-- info: 'TdHost.Removal.cubic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.cubic_error

/-- info: 'TdHost.Removal.quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.quadratic_error

/-- info: 'TdHost.Removal.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.plan

/-- info: 'TdHost.Removal.uniform_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.uniform_plan

/-- info: 'TdHost.Removal.tested_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.tested_log

/-- info: 'TdHost.Removal.proposition_8_1_Z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.proposition_8_1_Z

/-- info: 'TdHost.Removal.tested_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.tested_ratio

/-- info: 'TdHost.Removal.positivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.positivity

/-- info: 'TdHost.Removal.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.factor_pos

/-- info: 'TdHost.Removal.full_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.full_product

/-- info: 'TdHost.Removal.proposition_8_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.proposition_8_1

/-- info: 'TdHost.Removal.power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.power_bound

/-- info: 'TdHost.Removal.power_exponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.power_exponents

/-- info: 'TdHost.Removal.Ratios.log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Ratios.log_bound

/-- info: 'TdHost.Removal.Ratios.prob_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.Ratios.prob_bounds

end TdHost.Removal
end
end
