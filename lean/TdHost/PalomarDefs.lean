module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The definitions of the Palomar specification

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The definitions of `TdHostChallenge`, copied word for word and without the theorem statements. The library `TdHost`
and `TdHostSolution` use this module, so that `TdHostChallenge` is not among the modules behind the solution.
-/

@[expose] public section

namespace PalomarTdHost

open Filter Topology

/-! ### Triangle decompositions and partial systems -/

section Blocks

variable {α : Type*}

/-- A triangle decomposition of the graph `G`: every block has three elements, every block is a triangle of `G`, and
every edge of `G` lies in exactly one block. -/
def IsTriangleDecomp (G : SimpleGraph α) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
  (∀ b ∈ B, ∀ u ∈ b, ∀ v ∈ b, u ≠ v → G.Adj u v) ∧
  ∀ u v : α, G.Adj u v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

/-- A partial system: a set of triples of which any two have at most one common point. -/
def IsPartialSTS (Q : Finset (Finset α)) : Prop :=
  (∀ b ∈ Q, b.card = 3) ∧
  ∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → ∀ u v : α, u ∈ b → u ∈ b' → v ∈ b → v ∈ b' → u = v

/-- The graph of all pairs that are covered by `Q`. -/
def coverGraph (Q : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ b ∈ Q, u ∈ b ∧ v ∈ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hb => ⟨hb.1, hb.2.2, hb.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A parallel class of the system `S`: a set of blocks of `S` that partitions the point set. -/
def IsParallelClass (S P : Finset (Finset α)) : Prop :=
  P ⊆ S ∧ ∀ v : α, ∃! b, b ∈ P ∧ v ∈ b

/-- A `3`-group divisible design whose groups are the fibres of `grp`: a set of triples such that no triple contains
two points of the same group and every pair of points from different groups is in exactly one triple. -/
def IsGDD {γ : Type*} (grp : α → γ) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
  (∀ b ∈ B, ∀ u ∈ b, ∀ v ∈ b, u ≠ v → grp u ≠ grp v) ∧
  ∀ u v : α, grp u ≠ grp v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

end Blocks

/-- The triangle decompositions of the graph `G` on `Fin n`. -/
abbrev TriangleDecomp {n : ℕ} (G : SimpleGraph (Fin n)) := {B : Finset (Finset (Fin n)) // IsTriangleDecomp G B}

noncomputable instance {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (TriangleDecomp G) := Fintype.ofFinite _

/-- The number `TD(G)` of triangle decompositions of the labelled graph `G`. -/
noncomputable def tdCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Fintype.card (TriangleDecomp G)

/-- The Steiner triple systems on `Fin n`: the triangle decompositions of the complete graph. -/
abbrev SteinerTripleSystem (n : ℕ) := TriangleDecomp (⊤ : SimpleGraph (Fin n))

/-- The number `S_n = TD(K_n)` of Steiner triple systems on `n` labelled points. -/
noncomputable def stsCount (n : ℕ) : ℕ := tdCount (⊤ : SimpleGraph (Fin n))

/-- The partial systems with `I` blocks on `Fin N`, that is, the sets of `I` pairwise edge-disjoint triangles. -/
abbrev PartialSTS (N I : ℕ) := {Q : Finset (Finset (Fin N)) // IsPartialSTS Q ∧ Q.card = I}

noncomputable instance (N I : ℕ) : Fintype (PartialSTS N I) := Fintype.ofFinite _

/-- The number `a_I(N)` of sets of `I` pairwise edge-disjoint triangles in `K_N`. -/
noncomputable def partialStsCount (N I : ℕ) : ℕ := Fintype.card (PartialSTS N I)

/-! ### The forbidden graph -/

section Graph

variable {n : ℕ}

/-- The graph `K_n \ F`. -/
def forbComplement (F : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := Fᶜ

open Classical in
/-- The degree `a_v` of the point `v` in `F`. -/
noncomputable def vdeg (F : SimpleGraph (Fin n)) (v : Fin n) : ℕ := F.degree v

open Classical in
/-- The number `m = e(F)` of edges. -/
noncomputable def edgeCount (F : SimpleGraph (Fin n)) : ℕ := F.edgeFinset.card

open Classical in
/-- The number `t₃(F)` of triangles of `F`. -/
noncomputable def t3 (F : SimpleGraph (Fin n)) : ℕ :=
  ((Finset.univ.powersetCard 3).filter fun T : Finset (Fin n) =>
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → F.Adj u v).card

open Classical in
/-- The maximum degree `Δ(F)`. -/
noncomputable def maxDeg (F : SimpleGraph (Fin n)) : ℕ := F.maxDegree

open Classical in
/-- The minimum degree. -/
noncomputable def minDeg (F : SimpleGraph (Fin n)) : ℕ := F.minDegree

/-- The divisibility conditions (1.1): `a_v ≡ n - 1 (mod 2)` for all `v`, and `3 ∣ C(n, 2) - m`. -/
def IsDivisible (F : SimpleGraph (Fin n)) : Prop :=
  (∀ v, vdeg F v % 2 = (n - 1) % 2) ∧ 3 ∣ (n.choose 2 - edgeCount F)

end Graph

/-! ### The main terms -/

/-- `L_n = n (n - 1) / 6 · (log n - 2)`. -/
noncomputable def mainL (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 6 * (Real.log n - 2)

/-- `c = 1/12 + log 2 / 2`. -/
noncomputable def cLin : ℝ := 1 / 12 + Real.log 2 / 2

/-- `C₀ = 19/72 + log (3/2) / 2`. -/
noncomputable def cZero : ℝ := 19 / 72 + 1 / 2 * Real.log (3 / 2)

/-- The main term `𝒜(F)` of (1.3). -/
noncomputable def calA {n : ℕ} (F : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (mainL n + cLin * n + cZero - (edgeCount F : ℝ) / 3 * Real.log n +
    1 / (4 * (n : ℝ)) * ∑ v, (vdeg F v : ℝ) ^ 2 - (edgeCount F : ℝ) ^ 2 / (3 * (n : ℝ) ^ 2))

/-- The main term `𝒜(n, f)` of (1.6) for `f`-regular graphs. -/
noncomputable def calAReg (n f : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (19 / 72) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) * Real.exp (cLin * n) *
      (n : ℝ) ^ (-((n : ℝ) * f / 6)) * Real.exp ((f : ℝ) ^ 2 / 6)

/-! ### Regular graphs -/

/-- The divisibility conditions (1.5) for `f`-regular graphs: `f ≡ n - 1 (mod 2)` and `n f ≡ n (n - 1) (mod 6)`. -/
def DivRegular (n f : ℕ) : Prop := f % 2 = (n - 1) % 2 ∧ (n * f) % 6 = (n * (n - 1)) % 6

/-- The set `𝒢(n, f)` of `f`-regular graphs on `Fin n`. -/
abbrev regGraphs (n f : ℕ) := {F : SimpleGraph (Fin n) // ∀ v, vdeg F v = f}

noncomputable instance (n f : ℕ) : Fintype (regGraphs n f) := Fintype.ofFinite _

/-- The mean of `TD(K_n \ F)` over a uniformly random `f`-regular graph `F`. -/
noncomputable def meanTd (n f : ℕ) : ℝ :=
  (∑ F : regGraphs n f, (tdCount (forbComplement F.1) : ℝ)) / Fintype.card (regGraphs n f)

/-- The double factorial `s!! = s (s - 2) (s - 4) ⋯`. -/
def doubleFact (s : ℕ) : ℕ := s.doubleFactorial

/-- The right-hand side of Theorem 1.3 (b), `a_I(n) 2^{n - 1} (n f)!! n^{-n f} e^{f (f + 1) / 4}` with
`I = (n (n - 1) - n f) / 6`. -/
noncomputable def averageTerm (n f : ℕ) : ℝ :=
  (partialStsCount n ((n * (n - 1) - n * f) / 6) : ℝ) * 2 ^ (n - 1) * (doubleFact (n * f) : ℝ) *
    ((n : ℝ) ^ (n * f))⁻¹ * Real.exp ((f : ℝ) * ((f : ℝ) + 1) / 4)

/-! ### Applications -/

/-- The orders `n ≡ 1, 3 (mod 6)`. -/
def Admissible (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 3

section Applications

variable {n : ℕ}

/-- The number `r_v` of blocks of `Q` that contain `v`. -/
def repCount (Q : Finset (Finset (Fin n))) (v : Fin n) : ℕ := (Q.filter fun b => v ∈ b).card

/-- The probability `ℙ(Q ⊆ 𝐒)` for a uniformly random Steiner triple system `𝐒` on `Fin n`. -/
noncomputable def containProb (Q : Finset (Finset (Fin n))) : ℝ :=
  (Nat.card {S : SteinerTripleSystem n // Q ⊆ S.1} : ℝ) / stsCount n

/-- The main term of (1.7), `n^{-b} exp((1/n) ∑_v r_v² - 3 b² / n² - t₃(Q) / n)`. -/
noncomputable def partialTerm (Q : Finset (Finset (Fin n))) : ℝ :=
  ((n : ℝ) ^ Q.card)⁻¹ * Real.exp (1 / (n : ℝ) * ∑ v, (repCount Q v : ℝ) ^ 2 -
    3 * (Q.card : ℝ) ^ 2 / (n : ℝ) ^ 2 - (t3 (coverGraph Q) : ℝ) / n)

/-- The number of parallel classes of `S`. -/
noncomputable def parallelClassCount (S : Finset (Finset (Fin n))) : ℕ :=
  Nat.card {P : Finset (Finset (Fin n)) // IsParallelClass S P}

/-- The number of `3`-group divisible designs on `Fin n` whose groups are the fibres of `grp`. -/
noncomputable def gddCount {γ : Type*} (grp : Fin n → γ) : ℕ :=
  Nat.card {B : Finset (Finset (Fin n)) // IsGDD grp B}

end Applications

/-- The mean number of parallel classes in a uniformly random Steiner triple system on `Fin n`. -/
noncomputable def meanParallelClasses (n : ℕ) : ℝ :=
  (∑ S : SteinerTripleSystem n, (parallelClassCount S.1 : ℝ)) / stsCount n

/-- The main term of Corollary 1.5, `√3 e^{1/3} (n / (2 e²))^{n / 3}`. -/
noncomputable def parallelTerm (n : ℕ) : ℝ :=
  Real.sqrt 3 * Real.exp (1 / 3) * ((n : ℝ) / (2 * Real.exp 2)) ^ ((n : ℝ) / 3)

/-- The main term of Corollary 1.6,
`√(3/2) exp(19/72 + (g - 1)/6) (n / e²)^{n (n - 1) / 6} e^{c n} n^{-n (g - 1) / 6}`. -/
noncomputable def gddTerm (n g : ℕ) : ℝ :=
  Real.sqrt (3 / 2) * Real.exp (19 / 72 + ((g : ℝ) - 1) / 6) *
    ((n : ℝ) / Real.exp 2) ^ ((n : ℝ) * ((n : ℝ) - 1) / 6) * Real.exp (cLin * n) *
      (n : ℝ) ^ (-((n : ℝ) * ((g : ℝ) - 1) / 6))

end PalomarTdHost

end
