module

public import TdHost.Defs
public import StsV4.Partial.Theorem12
public import StsV4.Partial.Typical
public import StsV4.Partial.Rare
public import StsV4.PathFlips
public import StsV4.Gauss.Permanent
public import StsV4.Colour.Pairing
public import StsV4.Colour.Disjoint
public import StsV4.Gap.Switching
public import StsV4.Gap.HighMoments

/-!
# The results used from the work on Steiner triple systems

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 2 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*. All statements are proved
from the library `StsV4`, the formalization of *The Asymptotic Number of Steiner Triple Systems*, v5.0
(Concept DOI 10.5281/zenodo.25651760, v5.0 DOI 10.5281/zenodo.25704666). No statement is assumed.

| Paper | Here | Source in `StsV4` |
| :-- | :-- | :-- |
| Theorem 2.1 | `partial_count`, `partial_count_palomar` | `Partial.Theorem12.main_thm_1_2_count` |
| Lemma 2.2 | `packing_exists`, `degree_concentration` | `Partial.Rare.rare`, `Partial.Typical.typical` |
| Lemma 2.3 | `flip_components`, `flip_exchange` | `PathFlips` |
| Lemma 2.4 | `norm_of_rectangles` | `Host.norm_of_rect` |
| Lemma 2.5 (i) | `log_permanent` | `Gauss.Permanent.local_expansion` |
| Lemma 2.5 (ii) | `permanent_gap`, `minor_bound`, `card_signMatrices` | `Gauss.Permanent.real_gap`, `minor_bound` |
| Lemma 2.6 | `pairing_probability`, `avoid_probability` | `Colour.Pairing.pairing_pool`, `sequential` |
| Lemma 2.7 | `independent_matchings` | `Colour.Pairing.independent_range` |
| Lemma 2.8 | `disjoint_relabelling` | `Colour.Disjoint.disjoint_uniform` |
| Lemma 2.9 | `switching_moments`, `switching_gap` | `Gap.corollary_5_9`, `Gap.proposition_5_8_scale` |

The hypotheses "`k → ∞`" and "`x = o(y)`" are stated with explicit thresholds: `k ≥ k₀` and `C x ≤ y`. The constants
depend only on the parameters that are quantified before them. The hypothesis `k ≤ N^{1/100}` is `k^100 ≤ N`.
-/

@[expose] public section

namespace TdHost.Inputs

open Finset

/-! ### Partial systems -/

section PartialSystems

open StsV4 StsV4.Partial StsV4.PathFlips

/-- The mean uncovered degree `h = (N - 1) (1 - I / B_N)` of a packing with `I` blocks on `N` points. -/
noncomputable def meanLeave (N I : ℕ) : ℝ := ((N : ℝ) - 1) * (1 - I / PalomarStsV4.blockBound N)

lemma meanLeave_eq (N I : ℕ) : meanLeave N I = Typical.h N I := by
  rw [meanLeave, Typical.h, Interop.density_eq, mul_comm]

/-- **Theorem 2.1** (Theorem 1.2 (ii) of `StsV4`). The number of packings with `I` blocks on `N` points, uniformly for
`I < B_N` and `N (1 - I / B_N) ≥ N^κ₀`. Here `fFun` and `gFun` are the functions `f` and `g_pk` of (2.1). -/
theorem partial_count {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < PalomarStsV4.blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / PalomarStsV4.blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * (Real.log N / N) ∧
          (StsV4.partialStsCount N I : ℝ) =
            1 / (I.factorial : ℝ) * (N.choose 3 : ℝ) ^ I *
              (Real.Gamma (PalomarStsV4.blockBound N + 1) /
                (Real.Gamma (PalomarStsV4.blockBound N - I + 1) * PalomarStsV4.blockBound N ^ I)) ^ 3 *
              Real.exp (((N : ℝ) + 1) * PalomarStsV4.fFun (I / PalomarStsV4.blockBound N) +
                PalomarStsV4.gFun (I / PalomarStsV4.blockBound N) + θ) := by
  obtain ⟨C, N₀, h⟩ := Theorem12.main_thm_1_2_count h0 h1
  refine ⟨C, N₀, fun N hN I hI hh => ?_⟩
  obtain ⟨θ, hθ, e⟩ := h N hN I hI hh
  refine ⟨θ, by rwa [← mul_div_assoc], ?_⟩
  rw [← TdHost.partialStsCount_eq, TdHost.partialStsCount_eq_palomar, e, PalomarStsV4.partialFormula, mul_assoc,
    ← Real.exp_add]

/-- The same count for the specification of this paper. -/
theorem partial_count_palomar {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (I : ℝ) < PalomarStsV4.blockBound N →
      (N : ℝ) ^ κ₀ ≤ (N : ℝ) * (1 - I / PalomarStsV4.blockBound N) →
        ∃ θ : ℝ, |θ| ≤ C * Real.log N / N ∧
          (PalomarTdHost.partialStsCount N I : ℝ) = PalomarStsV4.partialFormula N I * Real.exp θ := by
  simp_rw [TdHost.partialStsCount_eq_palomar]
  exact Theorem12.main_thm_1_2_count h0 h1

/-- **Lemma 2.2, existence** (Lemma 3.11 of `StsV4`). For large `N` there is a packing with `I` blocks whenever
`h = (N - 1) (1 - I / B_N) ≥ N^κ₀`. -/
theorem packing_exists {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℕ, (N : ℝ) ^ κ₀ ≤ meanLeave N I → Nonempty (StsV4.PartialSTS N I) := by
  obtain ⟨N₀, h⟩ := Rare.rare h0 h1 0
  refine ⟨N₀, fun N hN I hh => ?_⟩
  rw [meanLeave_eq] at hh
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ κ₀ := by positivity
  obtain ⟨P⟩ := (h N hN I (show (N : ℝ) ^ κ₀ / 2 ≤ Typical.h N I by linarith)).1
  exact ⟨(Interop.levelEquiv N I).symm P⟩

open scoped Classical in
/-- **Lemma 2.2, concentration** (Lemma 3.9 of `StsV4`). For every `K` there is a constant `C` such that in the uniform
law on the packings with `I` blocks, outside probability `C N^{-K}`, every point is in `h + ϑ` uncovered pairs with
`|ϑ| ≤ C √(h log N)`. The hypothesis `1 - I / B_N ≤ 1/2` of the paper is not needed. -/
theorem degree_concentration {κ₀ : ℝ} (h0 : 0 < κ₀) (h1 : κ₀ < 1) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 < C ∧ ∀ N ≥ N₀, ∀ I : ℕ, (N : ℝ) ^ κ₀ ≤ meanLeave N I →
      (Nat.card {P : StsV4.PartialSTS N I //
          ¬∀ v, |(StsV4.leaveDeg P.1 v : ℝ) - meanLeave N I| ≤ C * √(meanLeave N I * Real.log N)} : ℝ) ≤
        C * (N : ℝ) ^ (-K) * StsV4.partialStsCount N I := by
  obtain ⟨C, N₁, hC, h⟩ := Typical.typical κ₀ K h0 hK
  obtain ⟨N₂, h'⟩ := packing_exists h0 h1
  let A : ℝ := 4 + 2 * Real.exp 1 * Real.exp 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C + A, max N₁ N₂, by positivity, fun N hN I hh => ?_⟩
  have hne : Nonempty (Level N I) := (h' N (le_of_max_le_right hN) I hh).map (Interop.levelEquiv N I)
  have hh' := hh
  rw [meanLeave_eq] at hh'
  have key := h N (le_of_max_le_left hN) I hh'
  rw [StsV4.Colour.Pairing.prob_as_card] at key
  have hcard : (0 : ℝ) < Nat.card (Level N I) := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hcard] at key
  have hcount : (StsV4.partialStsCount N I : ℝ) = Nat.card (Level N I) := by
    rw [← Nat.card_congr (Interop.levelEquiv N I), Nat.card_eq_fintype_card]; rfl
  rw [hcount]
  have hinj : Nat.card {P : StsV4.PartialSTS N I //
      ¬∀ v, |(StsV4.leaveDeg P.1 v : ℝ) - meanLeave N I| ≤ (C + A) * √(meanLeave N I * Real.log N)} ≤
      Nat.card {P : Level N I // ¬Typical.Event C P} := by
    refine Nat.card_le_card_of_injective
      (fun P => ⟨Interop.levelEquiv N I P.1, fun hE => P.2 fun v => ?_⟩) ?_
    · have h2 := hE.1 v
      rw [Typical.degree_eq, ← meanLeave_eq] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    · intro P Q hPQ
      exact Subtype.ext ((Interop.levelEquiv N I).injective (congrArg Subtype.val hPQ))
  calc _ ≤ (Nat.card {P : Level N I // ¬Typical.Event C P} : ℝ) := by exact_mod_cast hinj
    _ ≤ A * (N : ℝ) ^ (-K) * Nat.card (Level N I) := key
    _ ≤ _ := by gcongr; linarith

end PartialSystems

/-! ### Flips -/

section Flips

open StsV4 StsV4.PathFlips
open scoped Classical

variable {N : ℕ} {P : Finset (Finset (Fin N))} {y z : Fin N}

/-- The neighbours of `u` in the matching `ℳ_y` of all pairs `u u'` with `{y, u, u'} ∈ 𝒫` and `z ∉ {u, u'}`. -/
noncomputable abbrev matchNbr (P : Finset (Finset (Fin N))) (y z u : Fin N) : Finset (Fin N) := spokes P y z u

/-- The graph `ℳ_y ∪ ℳ_z`. -/
abbrev flipGraph (P : Finset (Finset (Fin N))) (y z : Fin N) : SimpleGraph (Fin N) := link P y z

/-- The ends of the path of `w` in `ℳ_y ∪ ℳ_z`: the points `i ≠ y, z` of the component of `w` such that exactly one of
`y i`, `z i` is uncovered. -/
noncomputable def pathEnds (P : Finset (Finset (Fin N))) (y z w : Fin N) : Finset (Fin N) := ends P y z w

/-- The packing in which `y` and `z` are exchanged in all blocks that belong to the component of `w`. -/
noncomputable def exchangePath (P : Finset (Finset (Fin N))) (y z w : Fin N) : Finset (Finset (Fin N)) :=
  pathFlip P y z w

lemma leave_iff_not_covered {u v : Fin N} : (leaveGraph P).Adj u v ↔ u ≠ v ∧ ¬covered P u v := by
  simp only [leaveGraph_adj, covered, not_exists, not_and]

/-- `u u'` is in `ℳ_y` if and only if `u, u'` are different from each other and from `y, z` and `y, u, u'` are in a
common block. -/
lemma mem_matchNbr {u v : Fin N} : v ∈ matchNbr P y z u ↔
    u ≠ v ∧ (u ≠ y ∧ u ≠ z) ∧ (v ≠ y ∧ v ≠ z) ∧ ∃ b ∈ P, u ∈ b ∧ v ∈ b ∧ y ∈ b := mem_spokes

/-- `exchangePath` replaces every block that contains a point `u ≠ y, z` of the component of `w` by its image under
the transposition of `y` and `z`, and keeps all other blocks. -/
lemma exchangePath_eq (P : Finset (Finset (Fin N))) (y z w : Fin N) :
    exchangePath P y z w = P.image fun b =>
      if ∃ u ∈ b, (u ≠ y ∧ u ≠ z) ∧
          (flipGraph P y z).connectedComponentMk u = (flipGraph P y z).connectedComponentMk w
      then b.image (Equiv.swap y z) else b := by
  unfold exchangePath pathFlip PathFlips.flip
  refine image_congr fun b _ => ?_
  unfold move active part outside
  congr!

lemma mem_pathEnds {w i : Fin N} : i ∈ pathEnds P y z w ↔
    (flipGraph P y z).connectedComponentMk i = (flipGraph P y z).connectedComponentMk w ∧ (i ≠ y ∧ i ≠ z) ∧
      ¬((leaveGraph P).Adj y i ↔ (leaveGraph P).Adj z i) := by
  simp only [pathEnds, ends, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => and_congr_right fun ho => ?_
  rw [leave_iff_not_covered, leave_iff_not_covered, and_iff_right (Ne.symm ho.1), and_iff_right (Ne.symm ho.2)]
  exact not_congr not_iff_not.symm

/-- **Lemma 2.3, components** (Section 3.1 of `StsV4`). `ℳ_y` and `ℳ_z` are edge-disjoint matchings, so all degrees of
`ℳ_y ∪ ℳ_z` are at most two; a point has degree one if and only if it is different from `y, z` and exactly one of the
pairs with `y` and `z` is uncovered; and a component with more than one point is an alternating cycle or a path with
exactly two ends. -/
theorem flip_components (hP : IsPacking P) (hyz : y ≠ z) :
    (∀ u, (matchNbr P y z u).card ≤ 1 ∧ (matchNbr P z y u).card ≤ 1 ∧
      Disjoint (matchNbr P y z u) (matchNbr P z y u) ∧
      (flipGraph P y z).neighborFinset u = matchNbr P y z u ∪ matchNbr P z y u) ∧
    (∀ u, (flipGraph P y z).degree u ≤ 2) ∧
    (∀ w, (flipGraph P y z).degree w = 1 ↔
      (w ≠ y ∧ w ≠ z) ∧ ¬((leaveGraph P).Adj y w ↔ (leaveGraph P).Adj z w)) ∧
    ∀ w, (∃ u, u ≠ w ∧ (flipGraph P y z).connectedComponentMk u = (flipGraph P y z).connectedComponentMk w) →
      (∀ u, (flipGraph P y z).connectedComponentMk u = (flipGraph P y z).connectedComponentMk w →
        (flipGraph P y z).degree u = 2) ∨ (pathEnds P y z w).card = 2 := by
  have hp := (Interop.packing_iff P).1 hP
  have hend : ∀ w, (flipGraph P y z).degree w = 1 ↔
      (w ≠ y ∧ w ≠ z) ∧ ¬((leaveGraph P).Adj y w ↔ (leaveGraph P).Adj z w) := fun w => by
    have h := mem_pathEnds (P := P) (y := y) (z := z) (w := w) (i := w)
    rw [← endpoint_iff hp hyz w]
    simpa [pathEnds, ends, part] using h
  refine ⟨fun u => ⟨is_matching hp, is_matching hp, disjoint_colours hp hyz, neighbors P y z u⟩,
    degree_bound hp hyz, hend, fun w ⟨u, huw, hu⟩ => ?_⟩
  by_cases hc : ∃ i, i ∈ ends P y z w
  · obtain ⟨i, hi⟩ := hc
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
    right
    have h3 := two_ends hp hyz i h2
    have he : pathEnds P y z w = univ.filter fun j => part P y z i j ∧ endpoint P y z j := by
      ext j
      rw [pathEnds, ends, mem_filter, mem_filter]
      unfold part at h1 ⊢
      rw [h1]
    rw [he]
    exact h3
  · left
    let D := (link P y z).connectedComponentMk w
    have hnt : Nontrivial D := ⟨⟨⟨u, hu⟩, ⟨w, rfl⟩, fun h => huw (congrArg Subtype.val h)⟩⟩
    rcases component_cases hp hyz D with h | h
    · exact fun v hv => h ⟨v, hv⟩
    · exfalso
      obtain ⟨i, hi⟩ := card_pos.1 (by rw [h]; decide : 0 < (univ.filter fun i : D => endpoint P y z i.val).card)
      exact hc ⟨i.1, mem_filter.2 ⟨mem_univ _, i.2, (mem_filter.1 hi).2⟩⟩

/-- **Lemma 2.3, the operation** (Lemma 3.1 of `StsV4`). Exchanging `y` and `z` in the blocks of the component of `w`
gives a packing with the same number of blocks and with the same graph `ℳ_y ∪ ℳ_z`. It interchanges the status of
`y i` and `z i` for the ends `i` of the path, it changes the status of no other pair, and it is an involution. -/
theorem flip_exchange (hP : IsPacking P) (hyz : y ≠ z) (w : Fin N) :
    IsPacking (exchangePath P y z w) ∧ (exchangePath P y z w).card = P.card ∧
    flipGraph (exchangePath P y z w) y z = flipGraph P y z ∧
    exchangePath (exchangePath P y z w) y z w = P ∧
    (∀ i ∈ pathEnds P y z w,
      ((leaveGraph (exchangePath P y z w)).Adj y i ↔ (leaveGraph P).Adj z i) ∧
      ((leaveGraph (exchangePath P y z w)).Adj z i ↔ (leaveGraph P).Adj y i)) ∧
    ∀ u v, (∀ i ∈ pathEnds P y z w, s(u, v) ≠ s(y, i) ∧ s(u, v) ≠ s(z, i)) →
      ((leaveGraph (exchangePath P y z w)).Adj u v ↔ (leaveGraph P).Adj u v) := by
  have hp := (Interop.packing_iff P).1 hP
  refine ⟨(Interop.packing_iff _).2 (packing_preserved hp (part_closed ..)), level_preserved .., link_preserved ..,
    involution .., fun i hi => ?_, fun u v h => ?_⟩
  · obtain ⟨h1, h2, -⟩ := endpoint_swap P y z w i hi
    have ho := (mem_pathEnds.1 hi).2.1
    simp only [leave_iff_not_covered, ne_eq, Ne.symm ho.1, Ne.symm ho.2, not_false_eq_true, true_and]
    exact ⟨not_congr h1, not_congr h2⟩
  · rw [leave_iff_not_covered, leave_iff_not_covered]
    refine and_congr_right fun huv => not_congr ?_
    let P' : Level N P.card := ⟨P, hp, rfl⟩
    have key := unchanged hyz w P' (pair u v huv) (by
      intro hm
      obtain ⟨i, hi, hm⟩ := mem_biUnion.1 hm
      have h3 := h i hi
      have hs : ∀ a b : Fin N, ({u, v} : Finset (Fin N)) = {a, b} → s(u, v) = s(a, b) := by
        intro a b hab
        have h4 := congrArg (fun T : Finset (Fin N) => (T : Set (Fin N))) hab
        simp only [coe_insert, coe_singleton] at h4
        rw [Sym2.eq_iff]
        exact Set.pair_eq_pair_iff.1 h4
      rcases mem_insert.1 hm with hm | hm
      · exact h3.1 (hs _ _ hm)
      · exact h3.2 (hs _ _ (mem_singleton.1 hm)))
    rw [leave_pair, leave_pair] at key
    change (if covered P u v then (0 : ℝ) else 1) = if covered (pathFlip P y z w) u v then 0 else 1 at key
    change covered (pathFlip P y z w) u v ↔ covered P u v
    by_cases h1 : covered P u v <;> by_cases h2 : covered (pathFlip P y z w) u v <;> simp_all

end Flips

/-! ### Norms -/

section Norms

open scoped Matrix.Norms.L2Operator

/-- **Lemma 2.4** (Lemma 3.3 of `StsV4`). If `|X(S, T)| ≤ K₀ √(|S| |T|)` for all `S, T`, then the spectral norm of `X`
is at most `8 K₀ log(2 N)`. The symmetry of `X` is not needed. -/
theorem norm_of_rectangles {V : Type} [Fintype V] [DecidableEq V] (X : Matrix V V ℝ) {K₀ : ℝ} (hK : 0 ≤ K₀)
    (h : ∀ S T : Finset V, |∑ i ∈ S, ∑ j ∈ T, X i j| ≤ K₀ * √((S.card : ℝ) * T.card)) :
    ‖X‖ ≤ 8 * K₀ * Real.log (2 * Fintype.card V) := by
  rcases hK.eq_or_lt with rfl | hK
  · have hX : X = 0 := by
      ext i j
      have h1 := h {i} {j}
      simpa using h1
    simp [hX]
  · exact StsV4.Host.norm_of_rect X hK h

end Norms

/-! ### Permanents -/

section Permanents

open StsV4.Gauss StsV4.Gauss.Permanent

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared Frobenius norm. -/
def frobSq (X : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

/-- `φ(X) = per(X) / k!`. -/
noncomputable def phi (X : Matrix ι ι ℝ) : ℝ := X.permanent / (Fintype.card ι).factorial

/-- `φ_K(X) = per(X_{K,K}) / |K|!`. -/
noncomputable def phiOn (K : Finset ι) (X : Matrix ι ι ℝ) : ℝ :=
  (X.submatrix (fun i : K => (i : ι)) (fun i : K => (i : ι))).permanent / K.card.factorial

/-- The all-ones matrix `J`. -/
def allOnes (ι : Type) : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- The projection `P = I - J / k`. -/
noncomputable def proj (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - ((Fintype.card ι : ℝ)⁻¹) • allOnes ι

/-- The sign matrix `(σ_i σ'_j)`. -/
def signMatrix (s : (ι → Bool) × (ι → Bool)) : Matrix ι ι ℝ := Matrix.of fun i j => bit (s.1 i) * bit (s.2 j)

/-- `dist_F(B, 𝒥)²`, the squared Frobenius distance to the set `𝒥` of the sign matrices. -/
noncomputable def signDistSq (B : Matrix ι ι ℝ) : ℝ := ⨅ s : (ι → Bool) × (ι → Bool), frobSq (B - signMatrix s)

omit [DecidableEq ι] in
lemma frobSq_nonneg (X : Matrix ι ι ℝ) : 0 ≤ frobSq X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma phi_eq (X : Matrix ι ι ℝ) : phi X = Permanent.phi (fun i j => X i j) := rfl

omit [Fintype ι] in
lemma phiOn_eq (K : Finset ι) (X : Matrix ι ι ℝ) : phiOn K X = Moments.phi K (fun p => X p.1 p.2) := rfl

lemma proj_mul_apply (U : Matrix ι ι ℝ) (i j : ι) :
    (proj ι * U * proj ι) i j = U i j - (∑ l, U l j) / Fintype.card ι - (∑ l, U i l) / Fintype.card ι +
      mass (fun i j => U i j) / (Fintype.card ι : ℝ) ^ 2 := by
  have h1 : (allOnes ι * U) i j = ∑ l, U l j := by simp [Matrix.mul_apply, allOnes]
  have h2 : (U * allOnes ι) i j = ∑ l, U i l := by simp [Matrix.mul_apply, allOnes]
  have h3 : (allOnes ι * U * allOnes ι) i j = mass (fun i j => U i j) := by
    simp only [Matrix.mul_apply, allOnes, Matrix.of_apply, one_mul, mul_one, mass]
    exact sum_comm
  have e : proj ι * U * proj ι = U - (Fintype.card ι : ℝ)⁻¹ • (allOnes ι * U) -
      (Fintype.card ι : ℝ)⁻¹ • (U * allOnes ι) +
        ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹) • (allOnes ι * U * allOnes ι) := by
    unfold proj
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    abel
  rw [e]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

/-- `‖P U P‖_F²` in terms of the row and column sums. -/
lemma frobSq_proj (U : Matrix ι ι ℝ) (hk : 0 < Fintype.card ι) :
    frobSq (proj ι * U * proj ι) = spread (fun i j => U i j) := by
  have k0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set k : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  let r : ι → ℝ := fun i => ∑ l, U i l
  let c : ι → ℝ := fun j => ∑ l, U l j
  let m : ℝ := mass (fun i j => U i j)
  have hr : ∑ i, r i = m := rfl
  have hc : ∑ j, c j = m := sum_comm
  have e : ∀ i j, (proj ι * U * proj ι) i j ^ 2 = U i j ^ 2 + (c j ^ 2 / k ^ 2 - 2 * m * c j / k ^ 3) +
      (r i ^ 2 / k ^ 2 - 2 * m * r i / k ^ 3 + m ^ 2 / k ^ 4) - 2 / k * (U i j * c j) - 2 / k * (r i * U i j) +
      2 * m / k ^ 2 * U i j + 2 / k ^ 2 * (r i * c j) := fun i j => by
    rw [proj_mul_apply]
    change (U i j - c j / k - r i / k + m / k ^ 2) ^ 2 = _
    field_simp
    ring
  have s1 : ∑ i, ∑ j, U i j * c j = ∑ j, c j ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, sq]
  have s2 : ∑ i, ∑ j, r i * U i j = ∑ i, r i ^ 2 := sum_congr rfl fun i _ => by rw [← mul_sum, sq]
  have s3 : ∑ i, ∑ j, r i * c j = m ^ 2 := by rw [← sum_mul_sum, hr, hc, sq]
  have s4 : ∑ i, ∑ j, U i j = m := rfl
  have t1 : ∑ _i : ι, ∑ j, (c j ^ 2 / k ^ 2 - 2 * m * c j / k ^ 3) =
      k * ((∑ j, c j ^ 2) / k ^ 2 - 2 * m * m / k ^ 3) := by
    rw [sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum, hc]
  have t2 : ∑ i, ∑ _j : ι, (r i ^ 2 / k ^ 2 - 2 * m * r i / k ^ 3 + m ^ 2 / k ^ 4) =
      k * ((∑ i, r i ^ 2) / k ^ 2 - 2 * m * m / k ^ 3 + k * (m ^ 2 / k ^ 4)) := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← mul_sum, hr, sum_const, card_univ,
      nsmul_eq_mul]
  have lin : ∀ (A C R G₁ G₂ G₃ : ι → ι → ℝ) (p q t : ℝ),
      ∑ i, ∑ j, (A i j + C i j + R i j - p * G₁ i j - p * G₂ i j + q * U i j + t * G₃ i j) =
        (∑ i, ∑ j, A i j) + (∑ i, ∑ j, C i j) + (∑ i, ∑ j, R i j) - p * (∑ i, ∑ j, G₁ i j) -
          p * (∑ i, ∑ j, G₂ i j) + q * (∑ i, ∑ j, U i j) + t * ∑ i, ∑ j, G₃ i j := by
    intro A C R G₁ G₂ G₃ p q t
    simp only [sum_add_distrib, sum_sub_distrib, mul_sum]
  unfold frobSq
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j,
    lin (fun i j => U i j ^ 2) (fun _ j => c j ^ 2 / k ^ 2 - 2 * m * c j / k ^ 3)
      (fun i _ => r i ^ 2 / k ^ 2 - 2 * m * r i / k ^ 3 + m ^ 2 / k ^ 4) (fun i j => U i j * c j)
      (fun i j => r i * U i j) (fun i j => r i * c j), t1, t2, s1, s2, s3, s4]
  unfold spread
  change _ = (∑ i, ∑ j, U i j ^ 2) - ((∑ i, r i ^ 2) + ∑ j, c j ^ 2) / k + (m / k) ^ 2
  field_simp
  ring

/-- **Lemma 2.5 (i)** ((5.7) of `StsV4`). If `‖U‖_F ≤ k^{-5}`, then `φ(J + U) > 0` and
`log φ(J + U) = (1/k) ∑ U_{ij} + ½ (‖P U P‖² / (k - 1) - ‖U‖² / k) + O(k³ ‖U‖³)`, with the constant `19`. -/
theorem log_permanent (U : Matrix ι ι ℝ) (hk : 2 ≤ Fintype.card ι)
    (hU : √(frobSq U) ≤ ((Fintype.card ι : ℝ) ^ 5)⁻¹) :
    0 < phi (allOnes ι + U) ∧
    |Real.log (phi (allOnes ι + U)) - (1 / (Fintype.card ι : ℝ) * ∑ i, ∑ j, U i j +
      1 / 2 * (frobSq (proj ι * U * proj ι) / ((Fintype.card ι : ℝ) - 1) - frobSq U / Fintype.card ι))| ≤
        19 * (Fintype.card ι : ℝ) ^ 3 * √(frobSq U) ^ 3 := by
  have k2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have k0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hsmall : (Fintype.card ι : ℝ) * √(energy fun i j => U i j) ≤ 1 / 4 := by
    calc (Fintype.card ι : ℝ) * √(energy fun i j => U i j)
        ≤ Fintype.card ι * ((Fintype.card ι : ℝ) ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hU k0.le
      _ = ((Fintype.card ι : ℝ) ^ 4)⁻¹ := by field_simp
      _ ≤ ((2 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) k2 4)
      _ ≤ 1 / 4 := by norm_num
  obtain ⟨h1, h2⟩ := local_expansion (fun i j => U i j) hk hsmall
  refine ⟨h1, ?_⟩
  rw [frobSq_proj U (by omega)]
  have h3 : (19 : ℝ) * (Fintype.card ι : ℝ) ^ 3 * √(frobSq U) ^ 3 =
      19 * (Fintype.card ι * √(energy fun i j => U i j)) ^ 3 := by
    rw [mul_pow, mul_assoc]; rfl
  rw [h3]
  refine le_trans (le_of_eq ?_) h2
  congr 1
  change Real.log (Permanent.phi (shift fun i j => U i j)) - (1 / (Fintype.card ι : ℝ) * mass (fun i j => U i j) +
    1 / 2 * (spread (fun i j => U i j) / ((Fintype.card ι : ℝ) - 1) - energy (fun i j => U i j) / Fintype.card ι)) = _
  ring

/-- There are `2^{2k - 1}` sign matrices. -/
theorem card_signMatrices (hk : 0 < Fintype.card ι) :
    Nat.card (Set.range (signMatrix (ι := ι))) = 2 ^ (2 * Fintype.card ι - 1) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 hk
  rw [← sign_count a]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun B => ⟨?_, ?_⟩)
  · rintro ⟨s, rfl⟩
    exact ⟨fun i => bit (s.1 i), fun j => bit (s.2 j), fun _ => bit_abs _, fun _ => bit_abs _, rfl⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨(fun i => decide (0 ≤ s i), fun j => decide (0 ≤ t j)), ?_⟩
    ext i j
    change bit (decide (0 ≤ s i)) * bit (decide (0 ≤ t j)) = s i * t j
    rw [bit_of_abs _ (hs i), bit_of_abs _ (ht j)]

/-- **Lemma 2.5 (ii), the gap** ((5.9) of `StsV4`). If `‖B‖_F = k`, then
`|φ(B)| ≤ exp(-(c / k) min(dist_F(B, 𝒥)², k^{-10}))` with `c = 1/8`. -/
theorem permanent_gap (B : Matrix ι ι ℝ) (hk : 152 ≤ Fintype.card ι)
    (hB : √(frobSq B) = Fintype.card ι) :
    |phi B| ≤ Real.exp (-(1 / 8 / (Fintype.card ι : ℝ)) *
      min (signDistSq B) (((Fintype.card ι : ℝ) ^ 10)⁻¹)) := by
  have k0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have he : energy (fun i j => B i j) = (Fintype.card ι : ℝ) ^ 2 := by
    rw [← hB, Real.sq_sqrt (frobSq_nonneg B)]; rfl
  have h := real_gap hk he (signDistSq B) (fun s t hs ht => by
    have h1 : signDistSq B ≤
        frobSq (B - signMatrix (fun i => decide (0 ≤ s i), fun j => decide (0 ≤ t j))) :=
      ciInf_le (Set.finite_range _).bddBelow _
    refine h1.trans (le_of_eq ?_)
    unfold frobSq distanceSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply]
    change (B i j - bit (decide (0 ≤ s i)) * bit (decide (0 ≤ t j))) ^ 2 = _
    rw [bit_of_abs _ (hs i), bit_of_abs _ (ht j)])
  rw [phi_eq]
  refine h.trans (le_of_eq ?_)
  have e : (1 / (Fintype.card ι : ℝ) ^ 5) ^ 2 = ((Fintype.card ι : ℝ) ^ 10)⁻¹ := by
    rw [div_pow, one_pow, ← pow_mul, one_div]
  rw [e]
  congr 1
  field_simp

/-- **Lemma 2.5 (ii), the minors** (Step 3 in the proof of Lemma 5.3 of `StsV4`). If `‖B‖_F = k`, then
`|φ_K(B)| ≤ e²` for all `K` with `|K| ≥ k - 2`. -/
theorem minor_bound (B : Matrix ι ι ℝ) (hk : 3 ≤ Fintype.card ι) (hB : √(frobSq B) = Fintype.card ι)
    (K : Finset ι) (hK : Fintype.card ι ≤ K.card + 2) : |phiOn K B| ≤ Real.exp 2 := by
  have he : energy (fun i j => B i j) = (Fintype.card ι : ℝ) ^ 2 := by
    rw [← hB, Real.sq_sqrt (frobSq_nonneg B)]; rfl
  exact Permanent.minor_bound (fun i j => B i j) K (by omega) hK he

end Permanents

/-! ### Random pairings -/

section Pairings

open StsV4.Prob.Finite StsV4.Colour.Pairing
open scoped Classical

variable {X : Type} [Fintype X]

/-- A pairing (perfect matching) of the set `X`, as an involution without fixed point. -/
abbrev Pairing (X : Type) := StsV4.Prob.Finite.Matching X

/-- The pairings that contain no edge of the graph `G` of forbidden pairs and for which no event of `E` occurs. An
element `s(s(x, y), s(u, v))` of `E` is the event that the pairs `x y` and `u v` are both present. -/
noncomputable def allowedPairings (G : SimpleGraph X) (E : Set (Sym2 (Sym2 X))) : Finset (Pairing X) :=
  univ.filter fun m => (∀ x, ¬G.Adj x (m.val x)) ∧ ∀ x u, s(s(x, m.val x), s(u, m.val u)) ∉ E

/-- The conditional probability that the pair `x y` is present. -/
noncomputable def pairChance (G : SimpleGraph X) (E : Set (Sym2 (Sym2 X))) (x y : X) : ℝ :=
  (((allowedPairings G E).filter fun m => m.val x = y).card : ℝ) / (allowedPairings G E).card

/-- Every element of `E` consists of two disjoint pairs that link the same two bins. -/
def LinksSameBins {β : Type*} (bin : X → β) (E : Set (Sym2 (Sym2 X))) : Prop :=
  ∀ x y u v, s(s(x, y), s(u, v)) ∈ E → (x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v) ∧
    ((bin u = bin x ∧ bin v = bin y) ∨ (bin v = bin x ∧ bin u = bin y))

/-- The forbidden pairs and events in the format of `StsV4.Colour.Pairing`. -/
noncomputable def banOf {β : Type*} (bin : X → β) (G : SimpleGraph X) (E : Set (Sym2 (Sym2 X))) (b₀ b₁ : ℕ)
    (hG : ∀ x, TdHost.forbDeg G x ≤ b₀) (hbin : ∀ i, (univ.filter fun x => bin x = i).card ≤ b₁)
    (hloop : ∀ x y, x ≠ y → bin x = bin y → G.Adj x y) (hE : LinksSameBins bin E) : Ban X b₀ b₁ where
  forbid x := univ.filter fun y => G.Adj x y
  block x := univ.filter fun y => y ≠ x ∧ bin y = bin x
  clash x y u v := s(s(x, y), s(u, v)) ∈ E
  deg := hG
  size x := (card_le_card fun y hy =>
    mem_filter.2 ⟨mem_univ y, (mem_filter.1 hy).2.2⟩).trans (hbin (bin x))
  loops x y hy := mem_filter.2 ⟨mem_univ y, hloop x y (mem_filter.1 hy).2.1.symm (mem_filter.1 hy).2.2.symm⟩
  fsymm h := mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.symm⟩
  bsymm h := mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1.symm, (mem_filter.1 h).2.2.symm⟩
  flip {x y u v} h := by rwa [Sym2.eq_swap (a := y)]
  exchange {x y u v} h := by rwa [Sym2.eq_swap (a := s(u, v))]
  parallel {x y u v} h := by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hE x y u v h
    simp only [mem_filter, mem_univ, true_and]
    exact h5.imp (fun h => ⟨⟨h1.symm, h.1⟩, h4.symm, h.2⟩) fun h => ⟨⟨h2.symm, h.1⟩, h3.symm, h.2⟩
  distinct {x y} h := (hE x y x y h).1.1 rfl

/-- **Lemma 2.6, first part** (Lemma 5.5 of `StsV4`). The graph `G` of the individually forbidden pairs has degrees at
most `b₀`; the bins have size at most `b₁`, and all pairs within a bin are forbidden individually; `E` is any set of
events of the form "two disjoint pairs that link the same two bins are both present". If
`C (1 + b₀ + b₁²) ≤ K` and some pairing avoids everything that is forbidden, then conditionally on this every pair
that is not forbidden individually is present with probability `(1 / K) (1 + O((1 + b₀ + b₁²) / K))`. -/
theorem pairing_probability : ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] {β : Type} (bin : X → β)
    (G : SimpleGraph X) (E : Set (Sym2 (Sym2 X))) (b₀ b₁ : ℕ), (∀ x, TdHost.forbDeg G x ≤ b₀) →
    (∀ i, (univ.filter fun x => bin x = i).card ≤ b₁) → (∀ x y, x ≠ y → bin x = bin y → G.Adj x y) →
    LinksSameBins bin E → C * (1 + b₀ + (b₁ : ℝ) ^ 2) ≤ Fintype.card X → (allowedPairings G E).Nonempty →
    ∀ x y, x ≠ y → ¬G.Adj x y →
      |(Fintype.card X : ℝ) * pairChance G E x y - 1| ≤ C * (1 + b₀ + (b₁ : ℝ) ^ 2) / Fintype.card X := by
  refine ⟨12, by norm_num, fun {X} _ {β} bin G E b₀ b₁ hG hbin hloop hE hK hne x y hxy hadj => ?_⟩
  let D := banOf bin G E b₀ b₁ hG hbin hloop hE
  have hpool : pool D = allowedPairings G E := by
    ext m
    simp [pool, allowedPairings, Allowed, D, banOf]
  have hs : (2 : ℝ) * slack b₀ b₁ ≤ 12 * (1 + b₀ + (b₁ : ℝ) ^ 2) := by
    have h1 : (b₁ : ℝ) ≤ (b₁ : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) b₁
    unfold slack cost
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b₀]
  have key := pairing_pool D (x := x) (y := y) (by rw [hpool]; exact hne) hxy
    (fun h => hadj (mem_filter.1 h).2) (by exact_mod_cast hs.trans hK)
  rw [hpool] at key
  refine le_trans (le_of_eq ?_) (key.trans (by gcongr))
  unfold pairChance chance fiber
  congr!

/-- **Lemma 2.6, first part, without bins.** Only individual pairs are forbidden. -/
theorem pairing_probability_individual : ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (b₀ : ℕ),
    (∀ x, TdHost.forbDeg G x ≤ b₀) → C * (1 + b₀) ≤ Fintype.card X → (allowedPairings G ∅).Nonempty →
    ∀ x y, x ≠ y → ¬G.Adj x y →
      |(Fintype.card X : ℝ) * pairChance G ∅ x y - 1| ≤ C * (1 + b₀) / Fintype.card X := by
  obtain ⟨C, hC, h⟩ := pairing_probability
  refine ⟨2 * C, by positivity, fun {X} _ G b₀ hG hK hne x y hxy hadj => ?_⟩
  have h1 : C * (1 + b₀ + ((1 : ℕ) : ℝ) ^ 2) ≤ 2 * C * (1 + b₀) := by
    push_cast; nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) b₀)]
  refine (h (id : X → X) G ∅ b₀ 1 hG (fun i => ?_) (fun x y h1 h2 => absurd h2 h1)
    (fun _ _ _ _ h => absurd h (Set.notMem_empty _)) (h1.trans hK) hne x y hxy hadj).trans (by gcongr)
  exact card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm

/-- **Lemma 2.6, second part** ((5.13) of `StsV4`). If only the edges of `G` are forbidden, `s` is their number, all
degrees are at most `b₀` and `C (1 + b₀) ≤ K`, then a uniform pairing avoids all of them with probability
`exp(-s / K + O(s (1 + b₀) / K²))`. -/
theorem avoid_probability : ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (b₀ : ℕ),
    Even (Fintype.card X) → (∀ x, TdHost.forbDeg G x ≤ b₀) → C * (1 + b₀) ≤ Fintype.card X →
      (allowedPairings G ∅).Nonempty ∧
      |Real.log ((allowedPairings G ∅).card / (Fintype.card (Pairing X) : ℝ)) +
        (G.edgeFinset.card : ℝ) / Fintype.card X| ≤
          C * (G.edgeFinset.card * (1 + b₀) / (Fintype.card X : ℝ) ^ 2) := by
  refine ⟨20, by norm_num, fun {X} _ G b₀ heven hG hK => ?_⟩
  let e := Fintype.equivFin X
  let E : Finset (X × X) := univ.filter fun p => G.Adj p.1 p.2 ∧ e p.1 < e p.2
  have hnbr : ∀ x, nbr E x = univ.filter fun y => G.Adj x y := fun x => by
    ext y
    simp only [nbr, E, mem_filter, mem_univ, true_and]
    refine ⟨fun h => h.elim (fun h => h.1) fun h => h.1.symm, fun h => ?_⟩
    rcases lt_or_gt_of_ne (fun hh => h.ne (e.injective hh)) with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h.symm, h1⟩
  have hcard : E.card = G.edgeFinset.card := by
    refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp q hq h => ?_) fun s hs => ?_
    · exact SimpleGraph.mem_edgeFinset.2 (mem_filter.1 hp).2.1
    · rcases Sym2.eq_iff.1 h with h | h
      · exact Prod.ext h.1 h.2
      · have h1 := (mem_filter.1 hp).2.2
        have h2 := (mem_filter.1 hq).2.2
        rw [h.1, h.2] at h1
        exact absurd h1 h2.asymm
    · induction s with | _ x y =>
      have h : G.Adj x y := SimpleGraph.mem_edgeFinset.1 hs
      rcases lt_or_gt_of_ne (fun hh => h.ne (e.injective hh)) with h1 | h1
      · exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, h, h1⟩, rfl⟩
      · exact ⟨(y, x), mem_filter.2 ⟨mem_univ _, h.symm, h1⟩, Sym2.eq_swap⟩
  have hs : (2 : ℝ) * slack b₀ 0 ≤ 20 * (1 + b₀) := by
    unfold slack cost; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b₀]
  have key := sequential heven (by exact_mod_cast hs.trans hK) E
    (fun p hp hp' => (mem_filter.1 hp).2.2.asymm (mem_filter.1 hp').2.2) (d := b₀)
    (fun x => by rw [hnbr]; exact hG x)
  have hav : avoid E = allowedPairings G ∅ := by
    ext m
    simp only [avoid, allowedPairings, mem_filter, mem_univ, true_and, Set.mem_empty_iff_false, not_false_eq_true,
      implies_true, and_true]
    refine ⟨fun h x hx => ?_, fun h p hp hm => h p.1 (hm ▸ (mem_filter.1 hp).2.1)⟩
    have h1 : m.val x ∈ nbr E x := by rw [hnbr]; exact mem_filter.2 ⟨mem_univ _, hx⟩
    rcases (mem_filter.1 h1).2 with h2 | h2
    · exact h _ h2 rfl
    · exact h _ h2 (m.property.1 x)
  rw [hav, hcard] at key
  refine ⟨key.1, ?_⟩
  have hl : (G.edgeFinset.card : ℝ) * logCost (Fintype.card X) b₀ ≤
      20 * (G.edgeFinset.card * (1 + b₀) / (Fintype.card X : ℝ) ^ 2) := by
    have h1 : (8 : ℝ) + 2 * (slack b₀ 0 : ℝ) ≤ 20 * (1 + b₀) := by
      unfold slack cost; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) b₀]
    unfold logCost
    calc _ ≤ (G.edgeFinset.card : ℝ) * (20 * (1 + b₀) / (Fintype.card X : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (key.2.trans hl)
  congr!

/-- **Lemma 2.7** ((5.14) of `StsV4`). Let `|V| = N ≥ k^100` and `k ≥ 10`, and let `W_1, …, W_s`, `s ≤ k²`, be subsets
of `V` of even sizes at least `N / (2 k)`. Independent uniform perfect matchings of these sets are pairwise
edge-disjoint with probability `exp(-∑_{a < b} C(n_{ab}, 2) / (n_a n_b) + O(k⁵ N^{-3/10}))`. The hypothesis that every
point is in at most `k` of the sets is not needed. -/
theorem independent_matchings {V : Type} [Fintype V] [LinearOrder V] {s : ℕ} (W : Fin s → Finset V) {k : ℝ}
    (hk : 10 ≤ k) (hN : k ^ 100 ≤ Fintype.card V) (hs : (s : ℝ) ≤ k ^ 2)
    (hW : ∀ a, (Fintype.card V : ℝ) / (2 * k) ≤ (W a).card) (heven : ∀ a, Even (W a).card) :
    0 < (Nat.card {m : ∀ a, Pairing ↥(W a) // DisjointFamily m} : ℝ) / Nat.card (∀ a, Pairing ↥(W a)) ∧
    |Real.log ((Nat.card {m : ∀ a, Pairing ↥(W a) // DisjointFamily m} : ℝ) / Nat.card (∀ a, Pairing ↥(W a))) +
      ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin s × Fin s => p.1 < p.2),
        ((W p.1 ∩ W p.2).card.choose 2 : ℝ) / ((W p.1).card * (W p.2).card)| ≤
          40 * k ^ 5 * (Fintype.card V : ℝ) ^ (-(3 / 10) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := independent_range (W := W) hk hN (by simpa using hs) hW heven
  have e : probability W =
      (Nat.card {m : ∀ a, Pairing ↥(W a) // DisjointFamily m} : ℝ) / Nat.card (∀ a, Pairing ↥(W a)) :=
    prob_as_card _
  rw [← e]
  refine ⟨h1, ?_⟩
  rw [show (-(3 / 10) : ℝ) = -(3 : ℝ) / 10 by ring]
  exact h2.trans h3

end Pairings

/-! ### Random relabelling -/

section Relabelling

open StsV4.Colour
open scoped Classical

/-- The probability that `σ G ∩ G' = ∅` for a uniform permutation `σ` of `V` that fixes every point of `V₀`. -/
noncomputable def disjointChance {V : Type} [Fintype V] (V₀ : Finset V) (G G' : SimpleGraph V) : ℝ :=
  (Nat.card {σ : Equiv.Perm V // (∀ x ∈ V₀, σ x = x) ∧ Disjoint (G.map σ.toEmbedding) G'} : ℝ) /
    Nat.card {σ : Equiv.Perm V // ∀ x ∈ V₀, σ x = x}

lemma disjoint_map_iff {V : Type} (G G' : SimpleGraph V) (σ : Equiv.Perm V) :
    Disjoint (G.map σ.toEmbedding) G' ↔ ∀ x y, G.Adj x y → ¬G'.Adj (σ x) (σ y) := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h x y hxy hxy'
    exact (h (show ((G.map σ.toEmbedding) ⊓ G').Adj (σ x) (σ y) from
      ⟨(SimpleGraph.map_adj _ _ _ _).2 ⟨x, y, hxy, rfl, rfl⟩, hxy'⟩)).elim
  · rintro h u v ⟨h1, h2⟩
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h1
    exact (h x y hxy h2).elim

lemma disjointChance_eq {V : Type} [Fintype V] (V₀ : Finset V) (G G' : SimpleGraph V) :
    disjointChance V₀ G G' = Disjoint.probability V₀ G G' := by
  unfold disjointChance Disjoint.probability
  congr 2
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext σ
    simp only [Disjoint.clear, Disjoint.fixed, Disjoint.Fixes, Disjoint.OK, mem_filter, mem_univ, true_and,
      disjoint_map_iff]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext σ
    simp only [Disjoint.fixed, Disjoint.Fixes, mem_filter, mem_univ, true_and]

/-- **Lemma 2.8** (Lemma 5.6 of `StsV4`). Let `|V₀| ≤ A k²` and let `G, G'` have maximum degree at most `A k`, where
`k^100 ≤ N` and `k` is large. Then `ℙ(σ G ∩ G' = ∅) ≤ (1 + 1/k) exp(-2 e(G) e(G') / N²)`, and if `G` has no edge inside
`V₀`, then `ℙ(σ G ∩ G' = ∅) ≥ (1 - 1/k) exp(-2 e(G) e(G') / N²)`. -/
theorem disjoint_relabelling (A : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V : Type} [Fintype V] (V₀ : Finset V)
    (G G' : SimpleGraph V), k ^ 100 ≤ Fintype.card V → V₀.card ≤ A * k ^ 2 →
    (∀ v, TdHost.forbDeg G v ≤ A * k) → (∀ v, TdHost.forbDeg G' v ≤ A * k) →
      disjointChance V₀ G G' ≤ (1 + 1 / (k : ℝ)) *
        Real.exp (-(2 * (G.edgeFinset.card : ℝ) * G'.edgeFinset.card / (Fintype.card V : ℝ) ^ 2)) ∧
      ((∀ x ∈ V₀, ∀ y ∈ V₀, ¬G.Adj x y) → (1 - 1 / (k : ℝ)) *
        Real.exp (-(2 * (G.edgeFinset.card : ℝ) * G'.edgeFinset.card / (Fintype.card V : ℝ) ^ 2)) ≤
          disjointChance V₀ G G') := by
  refine ⟨max 10 A, fun k hk {V} _ V₀ G G' hN hV hG hG' => ?_⟩
  have h10 : 10 ≤ k := le_of_max_le_left hk
  have hA : A ≤ k := le_of_max_le_right hk
  have hb : ∀ H : SimpleGraph V, (∀ v, TdHost.forbDeg H v ≤ A * k) → Disjoint.Bounded H (A * k) := fun H hH v => by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← TdHost.forbDeg_eq_degree]
    exact hH v
  have key := Disjoint.disjoint_uniform (H := V₀) (hb G hG) (hb G' hG') h10 hN
    (hV.trans (by rw [pow_succ' k 2]; exact Nat.mul_le_mul_right _ hA))
    ((Nat.mul_le_mul_right k hA).trans (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)))
  rw [disjointChance_eq]
  simpa only [Disjoint.scale, Disjoint.edges, Disjoint.Clean] using key

end Relabelling

/-! ### Switchings -/

section Switchings

open StsV4.Gap

/-- The set `𝔛` of the tuples `(G_1, …, G_q)` of pairwise disjoint graphs on `V` that avoid `Fs` and have the degree
lists `d_1, …, d_q`. -/
abbrev GraphTuple {V ι : Type} [Fintype V] (Fs : SimpleGraph V) (d : ι → V → ℕ) : Type := Tuple Fs d

/-- `x → x'` is a switching: two edges `a b`, `c e` of the same `G_i`, whose four end points induce exactly these two
edges in the union of all `G_j` and `Fs`, are replaced by `a c`, `b e`. -/
abbrev Switching {V ι : Type} [DecidableEq ι] (Fs : SimpleGraph V) (x x' : ι → SimpleGraph V) : Prop :=
  IsSwitch Fs x x'

/-- **Lemma 2.9** (Proposition 5.8 and Corollary 5.9 of `StsV4`). Fix a bound `Q` for the number of classes, a bound
`c` for the deviations of the degrees from `k`, a bound `A k` for the degrees of `Fs` and a constant `C` in (2.5).
For large `k` with `k^100 ≤ N`, a function `ψ ≥ 0` on `𝔛` that is not identically zero and satisfies (2.5) is positive
everywhere, and `𝔼[(ψ / 𝔼 ψ)^s] = 1 + O(k³ / N)` for `s = 2, 4, 8`. -/
theorem switching_moments (Q c A : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ K : ℝ, ∃ k₀ : ℕ, 0 < K ∧ ∀ k ≥ k₀,
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {Fs : SimpleGraph V} {d : ι → V → ℕ},
      Fintype.card ι ≤ Q → k ^ 100 ≤ Fintype.card V → (∀ i v, k ≤ d i v + c ∧ d i v ≤ k + c) →
      (∀ v, TdHost.forbDeg Fs v ≤ A * k) → ∀ ψ : GraphTuple Fs d → ℝ, (∀ x, 0 ≤ ψ x) → (∃ x, ψ x ≠ 0) →
      (∀ x x', Switching Fs x.1 x'.1 → |ψ x' - ψ x| ≤ C * (k / Fintype.card V) * (ψ x + ψ x')) →
        (∀ x, 0 < ψ x) ∧ ∀ s ∈ ({2, 4, 8} : Finset ℕ),
          |mean (fun x => (ψ x / mean ψ) ^ s) - 1| ≤ K * ((k : ℝ) ^ 3 / Fintype.card V) := by
  obtain ⟨K₁, h1, H1⟩ := corollary_5_9.{0, 0} (A + 2) Q C hC 1
  obtain ⟨K₂, h2, H2⟩ := corollary_5_9.{0, 0} (A + 2) Q C hC 2
  obtain ⟨K₃, h3, H3⟩ := corollary_5_9.{0, 0} (A + 2) Q C hC 3
  refine ⟨K₁ + K₂ + K₃, max (2 * c + 1) ⌈K₁ + K₂ + K₃⌉₊, by positivity, ?_⟩
  intro k hk V ι _ _ _ _ Fs d hι hN hd hF ψ h0 hne hψ
  have hc : 2 * c + 1 ≤ k := le_of_max_le_left hk
  have hK : K₁ + K₂ + K₃ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hk)
  have hr : Range (A + 2) Q k Fs d := by
    refine ⟨by omega, by omega, hι, fun i v => ?_, fun i v => ?_, fun v => ?_⟩
    · have := (hd i v).1
      nlinarith [Nat.zero_le (A * d i v)]
    · have := (hd i v).2
      nlinarith [Nat.zero_le (A * k)]
    · refine (le_of_eq ?_).trans ((hF v).trans (Nat.mul_le_mul_right k (by omega)))
      unfold deg TdHost.forbDeg StsV4.Local.forbDeg
      congr!
  have hsize : (K₁ + K₂ + K₃) * (k : ℝ) ^ 3 ≤ Fintype.card V := by
    have h4 : (k : ℝ) ^ 100 ≤ Fintype.card V := by exact_mod_cast hN
    have h5 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    calc _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := by gcongr
      _ = (k : ℝ) ^ 4 := by ring
      _ ≤ (k : ℝ) ^ 100 := pow_le_pow_right₀ h5 (by decide)
      _ ≤ _ := h4
  have hL : RelLipschitz (C * (k / Fintype.card V)) ψ := fun x y hxy => by
    rw [abs_sub_comm]; exact hψ x y hxy
  have k3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  have hq : (0 : ℝ) ≤ (k : ℝ) ^ 3 / Fintype.card V := by positivity
  obtain ⟨p, l1, u1⟩ := H1 hr (le_trans (by gcongr; linarith) hsize) ψ h0 hne hL
  obtain ⟨-, l2, u2⟩ := H2 hr (le_trans (by gcongr; linarith) hsize) ψ h0 hne hL
  obtain ⟨-, l3, u3⟩ := H3 hr (le_trans (by gcongr; linarith) hsize) ψ h0 hne hL
  norm_num at l1 u1 l2 u2 l3 u3
  have b1 := mul_nonneg h1.le hq
  have b2 := mul_nonneg h2.le hq
  have b3 := mul_nonneg h3.le hq
  refine ⟨p, fun s hs => ?_⟩
  simp only [mem_insert, mem_singleton] at hs
  rw [add_mul, add_mul]
  rcases hs with rfl | rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- The spectral gap behind Lemma 2.9 (Proposition 5.8 of `StsV4`): for `K(A, Q) k³ ≤ N` the switching chain on `𝔛` is
irreducible and has the gap `N k / (2 A)`. -/
theorem switching_gap {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {Fs : SimpleGraph V}
    {d : ι → V → ℕ} {A Q k : ℕ} (h : Range A Q k Fs d) (hN : Range.K A Q * k ^ 3 ≤ Fintype.card V)
    (hne : ∀ i, ∃ G : SimpleGraph V, ∀ v, deg G v = d i v) :
    Nonempty (GraphTuple Fs d) ∧ StsV4.Gap.Irreducible (switchRate Fs d) ∧
      HasGap (switchRate Fs d) (Fintype.card V * k / (2 * A)) :=
  proposition_5_8_scale h hN hne

end Switchings

end TdHost.Inputs

/-! ### Axioms

The build fails if one of these theorems depends on anything but the three standard axioms. -/

/-- info: 'TdHost.Inputs.partial_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.partial_count

/-- info: 'TdHost.Inputs.partial_count_palomar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.partial_count_palomar

/-- info: 'TdHost.Inputs.packing_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.packing_exists

/-- info: 'TdHost.Inputs.degree_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.degree_concentration

/-- info: 'TdHost.Inputs.flip_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.flip_components

/-- info: 'TdHost.Inputs.flip_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.flip_exchange

/-- info: 'TdHost.Inputs.norm_of_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.norm_of_rectangles

/-- info: 'TdHost.Inputs.log_permanent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.log_permanent

/-- info: 'TdHost.Inputs.card_signMatrices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.card_signMatrices

/-- info: 'TdHost.Inputs.permanent_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.permanent_gap

/-- info: 'TdHost.Inputs.minor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.minor_bound

/-- info: 'TdHost.Inputs.pairing_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.pairing_probability

/-- info: 'TdHost.Inputs.pairing_probability_individual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.pairing_probability_individual

/-- info: 'TdHost.Inputs.avoid_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.avoid_probability

/-- info: 'TdHost.Inputs.independent_matchings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.independent_matchings

/-- info: 'TdHost.Inputs.disjoint_relabelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.disjoint_relabelling

/-- info: 'TdHost.Inputs.switching_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.switching_moments

/-- info: 'TdHost.Inputs.switching_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Inputs.switching_gap

/-- info: 'TdHost.isTriangleDecomp_iff_mem_Omega_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.isTriangleDecomp_iff_mem_Omega_zero

/-- info: 'TdHost.tdCount_eq_card_omega_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.tdCount_eq_card_omega_zero

/-- info: 'TdHost.card_blocks_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.card_blocks_add

/-- info: 'TdHost.stsCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.stsCount_eq

/-- info: 'TdHost.stsCount_eq_palomar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.stsCount_eq_palomar

/-- info: 'TdHost.partialStsCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.partialStsCount_eq

/-- info: 'TdHost.partialStsCount_eq_palomar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.partialStsCount_eq_palomar

/-- info: 'TdHost.calZ_eq_goodHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.calZ_eq_goodHost

/-- info: 'TdHost.calA_eq_calAReg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.calA_eq_calAReg

end
