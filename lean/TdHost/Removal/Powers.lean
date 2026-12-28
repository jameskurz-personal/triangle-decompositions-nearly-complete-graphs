module

public import TdHost.Removal.Endpoint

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

open StsV4.Host (one one_adj bump nbh mem_nbh)
open StsV4.Local (meanDeg degSum)
open LocalLaw (edges common pairCoeff freeProb)
variable {N k : ℕ} {G F : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N}

open Filter
variable {κ α c C B ε : ℝ} {p : ℕ}

theorem power_bound (J : AllTestsEndpointInput)
    (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 < B) (hp : α*p < κ) (A : ℕ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 →
      (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      (DeltaPlus G:ℝ) ≤ B*(N:ℝ)^α → (p = 3 ∨ (p = 2 ∧ Spread G C)) →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty ∧
      Approx ε (O G d) (O ⊥ (delta G d)) (factor G d) := by
  let ω := fun n : ℕ => (n:ℝ)^(κ-α*p) / (c*B^p)
  have hw : Tendsto ω atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by positivity : 0 < c*B^p)
  obtain ⟨n,H⟩ := eventually_atTop.mp (full_product J hk hu hc hC A hw he)
  refine ⟨max n 1,?_⟩
  intro N hn k hg G d hd hf hpar h6 hD hm
  have hn0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hw0 : 0 < ω N := by unfold ω; positivity
  have h : (DeltaPlus G:ℝ)^p ≤ k/ω N := by
    rw [le_div_iff₀ hw0]
    calc _ ≤ (B*(N:ℝ)^α)^p*ω N := by gcongr
         _ = (N:ℝ)^κ/c := by
           unfold ω
           rw [mul_pow,← Real.rpow_mul_natCast hn0.le,
             show (N:ℝ)^κ = (N:ℝ)^(α*p)*(N:ℝ)^(κ-α*p) by
               rw [← Real.rpow_add hn0,add_sub_cancel]]
           field_simp
         _ ≤ k := hg.1
  have e : Cases C (ω N) k G := by
    rcases hm with rfl|⟨rfl,hs⟩
    · exact .inl h
    exact .inr ⟨h,hs⟩
  obtain ⟨h1,h2,h3,_⟩ := H N (by omega) k hg G d hd hf hpar h6 e
  exact ⟨h1,h2,h3⟩

/-- Choose the intermediate exponent strictly between pα and 1/100. -/
theorem power_exponents (hα : 0 ≤ α)
    (h : (p = 3 ∧ α < 1/300) ∨ (p = 2 ∧ α < 1/200)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/100 ∧ α*p < κ := by
  have h1 : α*p < 1/100 := by
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> push_cast <;> linarith
  exact ⟨(α*p+1/100)/2,by positivity,by linarith,by linarith⟩

end TdHost.Removal
end
end
