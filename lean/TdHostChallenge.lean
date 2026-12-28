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
# The Palomar specification of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

This file imports only Mathlib. It contains the definitions and the ten main statements of the paper: Theorem 1.1
(i) and (ii), Corollary 1.2, Theorem 1.3 (a), (b) and (c), Corollary 1.4 (the general formula and the special case),
Corollary 1.5 and Corollary 1.6. The ten proofs are intentionally left open here.

The case `F = ∅` is the main theorem of *The Asymptotic Number of Steiner Triple Systems*, v5.0
(Concept DOI 10.5281/zenodo.25651760, v5.0 DOI 10.5281/zenodo.25704666).

**Conventions.**
* Graphs are simple graphs on `Fin n`, and blocks are elements of `Finset (Fin n)`.
* "`X = (1 + o(1)) Y` uniformly" is stated as: there is a function `ε : ℕ → ℝ` with `ε n → 0`, which depends only on
  the fixed parameters, such that `|X / Y - 1| ≤ ε n` for every `n` and every instance on `n` points. All the main
  terms `Y` are positive for `n ≥ 1`, except that Theorem 1.3 (b) divides by the count `a_I(n)`.
* Degrees, sets of graphs and numbers of systems use classical decidability and `Fintype.ofFinite`.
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

/-! ### The ten statements -/

/-- **Theorem 1.1 (i).** Let `0 ≤ α < 1/300`. Uniformly over all divisible graphs `F` on `n` points with
`Δ(F) ≤ n^α`, the number of triangle decompositions of `K_n \ F` is `(1 + o(1)) 𝒜(F) e^{-t₃(F) / n}`. -/
theorem main_thm_1_1_i (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n := by
  sorry

/-- **Theorem 1.1 (ii).** Let `0 ≤ α < 1/200` and `C ≥ 0`. The same formula holds uniformly over all divisible graphs
`F` on `n` points with `Δ(F) ≤ n^α` and `max a_v - min a_v ≤ C`. -/
theorem main_thm_1_1_ii (α C : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 200) (hC : 0 ≤ C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        (maxDeg F : ℝ) - minDeg F ≤ C →
          |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n := by
  sorry

/-- **Corollary 1.2.** Let `α < 1/200`. Uniformly over all `f ≤ n^α` with (1.5) and all `f`-regular graphs `F` on `n`
points, the number of triangle decompositions of `K_n \ F` is `(1 + o(1)) 𝒜(n, f) e^{-t₃(F) / n}`. -/
theorem cor_1_2_regular (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n f : ℕ, (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ F : regGraphs n f,
        |(tdCount (forbComplement F.1) : ℝ) / (calAReg n f * Real.exp (-(t3 F.1 : ℝ) / n)) - 1| ≤ ε n := by
  sorry

/-- **Theorem 1.3 (a).** Uniformly for `1 ≤ f ≤ n^{1/3 - ε}` with (1.5), the mean of `TD(K_n \ F)` over the
`f`-regular graphs `F` is `(1 + o(1)) 𝒜(n, f)`. -/
theorem thm_1_3_a_mean (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → DivRegular n f →
        |meanTd n f / calAReg n f - 1| ≤ δ n := by
  sorry

/-- **Theorem 1.3 (b).** Uniformly for `n^{κ₀} ≤ f ≤ n^{1/3 - ε}` with (1.5), and with `I = (n (n - 1) - n f) / 6`,
`𝒜(n, f) = (1 + o(1)) a_I(n) 2^{n - 1} (n f)!! n^{-n f} e^{f (f + 1) / 4}`. -/
theorem thm_1_3_b_compare (ε κ₀ : ℝ) (hε : 0 < ε) (hκ₀ : 0 < κ₀) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, (n : ℝ) ^ κ₀ ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → DivRegular n f →
        |calAReg n f / averageTerm n f - 1| ≤ δ n := by
  sorry

/-- **Theorem 1.3 (c).** Let `α < 1/200`. For large `n`, for all `1 ≤ f ≤ n^α` with (1.5) and every `η > 0`, the
inequality `t₃(F) ≤ η n` holds for all but a proportion of at most `(4/3) f³ / (n η)` of the `f`-regular graphs. If
`η_n → 0`, then uniformly all `f`-regular graphs `F` with `t₃(F) ≤ η_n n` satisfy
`TD(K_n \ F) = (1 + o(1)) 𝒜(n, f)`. -/
theorem thm_1_3_c_typical (α : ℝ) (hα : α < 1 / 200) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ η : ℝ, 0 < η →
      (Nat.card {F : regGraphs n f // ¬(t3 F.1 : ℝ) ≤ η * n} : ℝ) ≤
        4 / 3 * (f : ℝ) ^ 3 / (n * η) * Fintype.card (regGraphs n f)) ∧
    ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ F : regGraphs n f,
          (t3 F.1 : ℝ) ≤ η n * n → |(tdCount (forbComplement F.1) : ℝ) / calAReg n f - 1| ≤ δ n := by
  sorry

/-- **Corollary 1.4.** Let `α < 1/300`. Uniformly over all `n ≡ 1, 3 (mod 6)` and all partial systems `Q` on `n`
points with `r_v ≤ n^α / 2` for every `v`, a uniformly random Steiner triple system `𝐒` contains `Q` with the
probability `(1 + o(1)) n^{-b} exp((1/n) ∑_v r_v² - 3 b² / n² - t₃(Q) / n)`. -/
theorem cor_1_4_partial (α : ℝ) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Admissible n → ∀ Q : Finset (Finset (Fin n)), IsPartialSTS Q →
        (∀ v, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
          |containProb Q / partialTerm Q - 1| ≤ ε n := by
  sorry

/-- **Corollary 1.4, special case.** If in addition `b · max_v r_v = o(n)`, then `ℙ(Q ⊆ 𝐒) = (1 + o(1)) n^{-b}`. The
hypothesis is stated as `b r_v ≤ η_n n` for all `v`, where `η_n → 0`. -/
theorem cor_1_4_partial_o1 (α : ℝ) (hα : α < 1 / 300) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Admissible n → ∀ Q : Finset (Finset (Fin n)), IsPartialSTS Q →
        (∀ v, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
        (∀ v, (Q.card : ℝ) * repCount Q v ≤ η n * n) →
          |containProb Q / ((n : ℝ) ^ Q.card)⁻¹ - 1| ≤ ε n := by
  sorry

/-- **Corollary 1.5.** As `n → ∞` with `n ≡ 3 (mod 6)`, the mean number of parallel classes in a uniformly random
Steiner triple system on `n` points is `(1 + o(1)) √3 e^{1/3} (n / (2 e²))^{n / 3}`. -/
theorem cor_1_5_parallel :
    Tendsto (fun n : ℕ => meanParallelClasses n / parallelTerm n) (atTop ⊓ 𝓟 {n | n % 6 = 3}) (𝓝 1) := by
  sorry

/-- **Corollary 1.6.** Let `α < 1/200`. Uniformly over all `n` and all divisors `g` of `n` with `1 ≤ g ≤ n^α`,
`n ≡ g (mod 2)` and `6 ∣ n (n - g)`, the number of `3`-GDDs of type `g^{n / g}` with given groups is
`(1 + o(1)) √(3/2) exp(19/72 + (g - 1)/6) (n / e²)^{n (n - 1) / 6} e^{c n} n^{-n (g - 1) / 6}`. The groups are the
fibres of a map `grp` onto `n / g` labels, each of size `g`. -/
theorem cor_1_6_gdd (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n g : ℕ, 1 ≤ g → (g : ℝ) ≤ (n : ℝ) ^ α → g ∣ n → n % 2 = g % 2 → 6 ∣ n * (n - g) →
        ∀ grp : Fin n → Fin (n / g), (∀ i, (Finset.univ.filter fun v => grp v = i).card = g) →
          |(gddCount grp : ℝ) / gddTerm n g - 1| ≤ ε n := by
  sorry

end PalomarTdHost

end
