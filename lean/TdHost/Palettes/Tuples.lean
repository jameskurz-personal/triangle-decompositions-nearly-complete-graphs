module

public import TdHost.Palettes.Moments
public import StsV4.Colour.Disjoint

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

open Prob.Finite StsV4.Colour.Disjoint

local notation "DClass" => StsV4.Colour.Disjoint.Class

variable {V J : Type} [Fintype V] [Fintype J] {d : J → V → ℕ}
  {G : SimpleGraph V} {H : Finset V} {k C : ℕ}

/-- A common bound for the fixed graph, the number of components, the degree
deviations, and the union of their exceptional sets. Components can be mixed. -/
structure TupleSystem (d : J → V → ℕ) (G : SimpleGraph V) (H : Finset V) (k C : ℕ) : Prop where
  count : Fintype.card J ≤ C
  few : H.card ≤ C*k^2
  fixed : Bounded G (C*k)
  inhabited : ∀ i, Nonempty (DClass (d i))
  close : ∀ i v, |(d i v:ℝ)-k| ≤ C
  flat : ∀ i, ∀ x ∉ H, ∀ y ∉ H, d i x = d i y

/-- Palette components of a tuple system may have different support lists. -/
structure PaletteAt (d : J → V → ℕ) (H : Finset V) (C : ℕ) (i : J)
    (P : V → Finset (Fin k)) : Prop where
  admissible : Admissible P C
  degree : ∀ v, d i v = (P v).card
  exceptional : Palette.exceptional P ⊆ H

def normalized (d : J → V → ℕ) (G : SimpleGraph V) (i : J)
    (P : V → Finset (Fin k)) (t : Tuples d G) := paletteValue (d i) P (t.val i)

theorem tuple_setting (h : TupleSystem d G H k C) (hk : 152 ≤ k) (hC : C+3 ≤ k)
    (hn : k^100 ≤ Fintype.card V) :
    Setting H d G ((C+1)*k) k (C+1) (1/(k:ℝ)) := by
  have kp : (152:ℝ) ≤ k := by exact_mod_cast hk
  refine setting_of_size (by omega) hn ?_ ?_ (by linarith [Nat.cast_nonneg (α := ℝ) C]) ?_ le_rfl ?_ ?_ h.inhabited ?_ ?_ h.flat
  · apply h.few.trans
    rw [show k^3 = k*k^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [← one_add_mul,← mul_assoc,show k^3 = k*k*k by ring]
    have := h.count
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  · exact_mod_cast (show C+1+2 ≤ k by omega)
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · intro x
    exact (h.fixed x).trans (Nat.mul_le_mul_right _ (by omega))
  · intro i v
    have a : d i v ≤ C + k := by
      exact_mod_cast sub_le_iff_le_add.mp (abs_le.mp (h.close i v)).2
    rw [add_mul,one_mul]
    exact a.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right C (by omega)) _)
  · intro i v
    exact (h.close i v).trans (by linarith)

theorem tuples_exist (h : TupleSystem d G H k C) (hk : 152 ≤ k) (hC : C+3 ≤ k)
    (hn : k^100 ≤ Fintype.card V) : Nonempty (Tuples d G) :=
  StsV4.Colour.Disjoint.tuples_exist (tuple_setting h hk hC hn)

theorem normalized_input {I : Type} [Fintype I] [DecidableEq I] {K : V → Finset I} (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    {a : V → ℕ} (ha : ∀ v, a v = (K v).card) :
    PaletteMoments (paletteValue a K) (1/(Fintype.card I:ℝ)) := by
  apply palette_input ha (mean_pos hc hk hC hr)
  have h : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have g := (abs_le.mp (palette_moments hc hk hC hr).2).2
  apply le_trans (sub_le_iff_le_add.mp g)
  have hp : 0 < (Fintype.card I:ℝ)-1 := by linarith
  field_simp
  nlinarith

variable {i j : J} {P R : V → Finset (Fin k)}

omit [Fintype J] in
lemma PaletteAt.input (p : PaletteAt d H C i P) (hk : 152 ≤ k) (hC : C+3 ≤ k)
    (hn : k^100 ≤ Fintype.card V) :
    PaletteMoments (paletteValue (d i) P) (1/(k:ℝ)) := by
  simpa only [Fintype.card_fin] using normalized_input p.admissible
    (by simpa using hk) (by rw [Fintype.card_fin]; omega) (by simpa using hn) p.degree

omit [Fintype J] in
lemma PaletteAt.invariant (p : PaletteAt d H C i P) :
    Invariant H (paletteValue (d i) P) := by
  apply palette_invariant
  convert p.exceptional using 1
  unfold Palette.exceptional
  congr!

/-- Proposition 6.5 for one component, including a uniform probability bound. -/
theorem tuple_deviation (h : TupleSystem d G H k C) (hk : 152 ≤ k) (hC : C+3 ≤ k)
    (hn : k^100 ≤ Fintype.card V) (p : PaletteAt d H C i P) :
    uExp (fun t : Tuples d G => (normalized d G i P t - 1)^2) ≤ 2/k ∧
    ∀ ε : ℝ, 0 < ε → uProb (fun t : Tuples d G => ε ≤ |normalized d G i P t - 1|) ≤
      (2/k)/ε^2 := by
  have s := tuple_setting h hk hC hn
  have a := p.input hk hC hn
  rw [show (2:ℝ)/k = 2*(1/k) by ring]
  exact ⟨deviation s i p.invariant a,fun _ he => in_probability s i p.invariant a he⟩

/-- Proposition 6.5 for two distinct palette components. -/
theorem tuple_moments (h : TupleSystem d G H k C) (hk : 152 ≤ k) (hC : C+3 ≤ k)
    (hn : k^100 ≤ Fintype.card V) (p : PaletteAt d H C i P) (r : PaletteAt d H C j R)
    (hne : i ≠ j) :
    let f := normalized d G i P
    let g := normalized d G j R
    |uExp (fun t => f t * g t) - 1| ≤ 36 * √(1/(k:ℝ)) ∧
    |uExp (fun t => f t ^ 2 * g t ^ 2) - 1| ≤ 36 * √(1/(k:ℝ)) := by
  have s := tuple_setting h hk hC hn
  have a := p.input hk hC hn
  have b := r.input hk hC hn
  have t : 0 < √(1/(k:ℝ)) := by positivity
  rw [← Real.sq_sqrt (by positivity : 0 ≤ 1/(k:ℝ))] at s a b
  have m := proposition57 t s hne p.invariant a r.invariant b
  refine ⟨m.first,?_⟩
  simpa only [normalized,mul_pow] using m.second

end TdHost.Palettes
end
end
