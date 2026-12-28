module

public import TdHost.Evaluation.Parameters

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Filter Real Local
variable {V : Type} [Fintype V] [DecidableEq V]

lemma empty_iff (d : V → ℕ) (P : Finset (Finset V)) :
    P ∈ Omega ⊥ d ↔ IsPacking P ∧ ∀ i, leaveDeg P i = d i := by
  have e (i : V) : freeDeg ⊥ P i = leaveDeg P i := by
    rw [freeDeg, leaveDeg, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp [Local.freeLeave]
  rw [mem_Omega]
  change _ ∧ _ ∧ (∀ i, freeDeg ⊥ P i = d i) ↔ _
  simp [e]

lemma empty_relabel (d : V → ℕ) (e : V ≃ Fin (Fintype.card V)) :
    (Omega ⊥ d).card = (Omega ⊥ (d ∘ e.symm)).card := by
  refine card_equiv (relabel e) fun P => ?_
  rw [empty_iff,empty_iff,isPacking_relabel_iff]
  apply and_congr_right
  intro _
  rw [← e.forall_congr_right]
  simp [leaveDeg_relabel]

def pin (D : ℕ) (d : V → ℕ) :=
  let N := Fintype.card V
  (2:ℝ) ^ (N - 1) * ((D.factorial : ℝ) / ((N : ℝ)^D * ∏ i, ((d i).factorial : ℝ))) *
    exp ((meanDeg d + 1) / 4 - degVar d / (4 * N) -
      degVar d ^ 2 / (4 * N ^ 2 * meanDeg d ^ 2))

omit [DecidableEq V] in
lemma pin_relabel (D : ℕ) (d : V → ℕ) (e : V ≃ Fin (Fintype.card V)) :
    Pinning.pinFormula D (d ∘ e.symm) = pin D d := by
  have h : meanDeg (d ∘ e.symm) = meanDeg d := by
    rw [meanDeg,meanDeg,Fintype.card_fin,degSum,degSum]
    simp only [Function.comp_apply]
    rw [e.symm.sum_comp (fun v => (d v:ℝ))]
  simp only [Pinning.pinFormula,pin,degVar,h,Function.comp_apply]
  rw [e.symm.sum_comp (fun v => ((d v:ℝ)-meanDeg d)^2),
    e.symm.prod_comp (fun v => ((d v).factorial:ℝ))]

structure Range (κ ε c : ℝ) (D : ℕ) (d : V → ℕ) : Prop where
  total : ∑ i, d i = D
  parity : ∀ i, d i % 2 = (Fintype.card V - 1) % 2
  six : 6 ∣ Fintype.card V * (Fintype.card V - 1) - D
  lo : (Fintype.card V : ℝ) ^ κ ≤ meanDeg d
  hi : meanDeg d ≤ (Fintype.card V : ℝ) ^ (1 / 3 - ε)
  win : ∀ i, |(d i : ℝ) - meanDeg d| ≤ c * √(meanDeg d * log (Fintype.card V))

omit [DecidableEq V] in
lemma Range.transfer {κ ε c : ℝ} {D : ℕ} {d : V → ℕ} (w : Range κ ε c D d)
    (e : V ≃ Fin (Fintype.card V)) :
    Pinning.Window κ ε c D (d ∘ e.symm) := by
  have a : meanDeg d = (D:ℝ)/Fintype.card V := by rw [meanDeg,degSum,← Nat.cast_sum,w.total]
  refine ⟨(e.symm.sum_comp d).trans w.total,fun i => w.parity _,w.six,?_,?_,?_⟩
  · rw [← a]; exact w.lo
  · rw [← a]; exact w.hi
  rw [← a]
  exact fun i => w.win _

#print axioms empty_relabel
#print axioms pin_relabel

end TdHost.Evaluation
end
end
