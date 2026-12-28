module

public import TdHost.Removal
public import TdHost.AllTests.Law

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

/-- Instantiate the starting endpoint using Section 7 with a = 1 and K = 1. -/
theorem endpoint : AllTestsEndpointInput where
  tests := by
    intro κ c hk hu hc
    obtain ⟨L,hL,H⟩ := AllTests.all_tests hk hu hc one_pos 1
    refine ⟨L,hL,?_⟩
    intro N hn k G d S hr hs hf hflat _
    have r : AllTests.InRange κ c k G d S :=
      ⟨by simpa only [Fintype.card_fin] using hr,hs,hf,hflat⟩
    simpa only [Fintype.card_fin,pow_one] using
      (H (by simpa only [Fintype.card_fin] using hn) k G d S r).2

/-- Proposition 8.1 with Section 7 supplied. -/
theorem removal :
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
        (1+θ) * (Omega ⊥ (delta G d)).card * factor G d :=
  proposition_8_1 endpoint

/-- info: 'TdHost.Removal.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.endpoint

/-- info: 'TdHost.Removal.removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Removal.removal

end TdHost.Removal
end
end
