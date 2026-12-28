module

public import TdHost.Reserve.Sequences

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Colour.Palette
variable {n k r : ℕ} {F : SimpleGraph (Fin n)}

def interchange (F : SimpleGraph (Fin n)) (r : ℕ) :
    (Σ x : Pattern F r, Realized F x.2.2.val) ≃
    Σ b : PalomarTdHost.TriangleDecomp Fᶜ, Named F b.val r where
  toFun x := ⟨⟨x.2.val,x.2.property.1⟩,x.1,x.2.property.2⟩
  invFun y := ⟨y.2.val,y.1.val,y.1.property,y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def split (x : Pattern F (3*k)) : Three.Exchangeable.Split x.1 k :=
  (Fintype.equivOfCardEq (by simp : Fintype.card (Fin 3 × Fin k) =
    Fintype.card (Fin (3*k)))).trans x.2.1

def largeTerm (x : Pattern F (3*k)) :=
  coloured (induced F x.1) (groups F x.2.2.val (split x))

def averagedTerm (x : Pattern F (3*k)) : ℝ :=
  let P := groups F x.2.2.val (split x)
  meanCol (P 2)*two (induced F x.1) P

def sampledTD (F : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  (n.descFactorial (3*k):ℝ) * PalomarTdHost.tdCount (PalomarTdHost.forbComplement F)

theorem sum_exact (F : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ x : Pattern F (3*k), largeTerm x =
    ∑ b : PalomarTdHost.TriangleDecomp Fᶜ, (Nat.card (Named F b.val (3*k)):ℝ) := by
  have e := Nat.card_congr (interchange F (3*k))
  rw [Nat.card_sigma,Nat.card_sigma] at e
  simp_rw [largeTerm,← step1_pattern _ (Subtype.property _),← Nat.cast_sum]
  exact_mod_cast e

/-- Step 1, in a two-sided form allowing zero decompositions. -/
theorem step1 (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hn : 165*k^3 ≤ n) :
    (1-495*(k:ℝ)^4/n) * sampledTD F k ≤ ∑ x : Pattern F (3*k), largeTerm x ∧
    ∑ x : Pattern F (3*k), largeTerm x ≤ sampledTD F k := by
  have b (x : PalomarTdHost.TriangleDecomp Fᶜ) := named_bounds
    (decomp_leave.mp x.property).1 (decomp_leave.mp x.property).2
    (by omega : maxForbDeg F ≤ 2*k) hk (le_refl (3*k)) hn
  rw [sum_exact,sampledTD,← mul_assoc]
  constructor
  · have a := sum_le_sum (s := univ) fun x _ => (b x).1
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at a
    exact a
  have a := sum_le_sum (s := univ) fun x _ => (b x).2
  rw [sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card _)] at a
  unfold PalomarTdHost.tdCount PalomarTdHost.forbComplement
  exact_mod_cast a

/-- Step 3 after summation over all patterns. -/
theorem step3_sum (S : AllTestsSwitchInput) {κ c : ℝ} (hκ : 0 < κ) (hu : κ < 1/100)
    (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n k : ℕ} {F : SimpleGraph (Fin n)}, N₀ ≤ n-3*k →
    Scale κ c (n-3*k) k → PalomarTdHost.IsDivisible F → maxForbDeg F ≤ k →
    |(∑ x : Pattern F (3*k), largeTerm x) - ∑ x : Pattern F (3*k), averagedTerm x| ≤
      ε*(∑ x : Pattern F (3*k), averagedTerm x) := by
  obtain ⟨m,b⟩ := step3 S hκ hu hc he
  refine ⟨m,?_⟩
  intro n k F hn hsc hd hm
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x _
  have size : Fintype.card (Outside x.1) = n-3*k := by
    rw [card_outside,Fintype.card_fin,show x.1.card = 3*k by
      simpa using (Fintype.card_congr x.2.1).symm]
  exact b (by rwa [size]) (by rwa [size]) (pattern_system x.2.2.property hd hm (split x))

#print axioms step1
#print axioms step3_sum

end TdHost.Reserve
end
end
