module

public import TdHost.AllTests.Deletion
public import TdHost.AllTests.Coloured
public import TdHost.Palettes
public import StsV4.Host.SchemeBridge

/-!
# The deletion for an arbitrary forbidden graph, and its palettes

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

* `gmean`: the mean degree of a graph. `GoodPair`, `Good`: the condition (7.3), with every `T_i` at its own mean `h_i`.
* `dataEquiv`: Lemma 7.3 summed over the patterns, with the colourings split by groups.
* `missing_le_two`, `lists_close`: all degrees are `k + O(1)`.
* `pal_admissible`: the palette classes `𝒯'_i` in the sense of Section 6, with supports of different sizes.
* `tupleSystem`, `pairMoments`: Proposition 6.5 for the pairs of groups.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost.AllTests

open Finset StsV4 StsV4.Local StsV4.Local.Prescription
open StsV4.Host StsV4.Host.DeletionBridge StsV4.Host.SchemeBridge StsV4.Colour.PaletteBridge
open StsV4.Colour (Palette.Colouring Palette.IsColouring Palette.meanCol)
open StsV4.Prob.Finite (uExp uProb)

/-! ### The mean degree of a graph -/

/-- The mean degree of a graph. -/
noncomputable def gmean {W : Type} [Fintype W] (G : SimpleGraph W) : ℝ := meanDeg fun v => (nbh G v).card

lemma gmean_eq {W : Type} [Fintype W] {G : SimpleGraph W} {D : W → ℕ} (h : ∀ v, Gap.deg G v = D v) :
    gmean G = meanDeg D := congrArg meanDeg (funext h)

lemma gmean_nonneg {W : Type} [Fintype W] (G : SimpleGraph W) : 0 ≤ gmean G := meanDeg_nonneg _

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {F : SimpleGraph V} {d : V → ℕ} {ρ : Seq3 k V}

/-! ### Admissible and good pairs -/

/-- The patterns that occur: valid patterns of packings in `Ω(F, d)`. -/
abbrev Pat (F : SimpleGraph V) (d : V → ℕ) (ρ : Seq3 k V) : Type :=
  {p : HPattern (pts ρ) // Valid F d p ∧ ∃ P ∈ Omega F d, HasPattern F P p}

/-- **Good pairs, (7.3):** `T_i ∈ 𝒢_1(F_* + A' + ∑_{i' ≠ i} T_{i'}, h_i)` on `V'` for `i = 1, 2, 3`. -/
def GoodPair (F : SimpleGraph V) (P : Finset (Finset V)) (ρ : Seq3 k V) : Prop :=
  ∀ i, PassesTests (gmean (sGraph P ρ i)) 1 (others F P ρ i) (sGraph P ρ i)

/-- Admissible and good pairs. -/
def Good (F : SimpleGraph V) (P : Finset (Finset V)) (ρ : Seq3 k V) : Prop :=
  Admissible F P (pts ρ) ∧ GoodPair F P ρ

/-- The good data and colourings, for all patterns. -/
abbrev AllData (F : SimpleGraph V) (d : V → ℕ) (ρ : Seq3 k V) : Type :=
  Σ π : Pat F d ρ, Σ z : GroupData (restr (pts ρ) F) (lists F d ρ π.1),
    ∀ i, Palette.Colouring (pal F ρ π.1 i) (z.1.1 (some i))

lemma allData_ext {a b : AllData F d ρ} (h1 : a.1.1 = b.1.1) (h2 : a.2.1.1 = b.2.1.1)
    (h3 : ∀ i j, (a.2.2 i).1 j = (b.2.2 i).1 j) : a = b := by
  obtain ⟨⟨p, hp⟩, ⟨z, hz⟩, C⟩ := a
  obtain ⟨⟨p', hp'⟩, ⟨z', hz'⟩, C'⟩ := b
  dsimp only at h1 h2
  subst h1; subst h2
  have h4 : C = C' := funext fun i => Subtype.ext (funext fun j => h3 i j)
  rw [h4]

/-- The data of a packing. -/
noncomputable def split (P : {P // P ∈ host F d ∧ Good F P ρ}) : AllData F d ρ :=
  have h0 := existsUnique_pattern P.2.1 P.2.2.1
  have hp : HasPattern F P.1 h0.choose := h0.choose_spec.1
  have hr : ∃ P ∈ host F d, HasPattern F P h0.choose := ⟨P.1, P.2.1, hp⟩
  have hD := (isData_iff (lost_le hr)).1 (isData_graphs P.2.1 hp)
  ⟨⟨h0.choose, (admissible_iff_valid P.2.1 hp).1 P.2.2.1, hr⟩,
    ⟨(graphs F P.1 ρ, insidePart (pts ρ) P.1), hD.1, hD.2.1, hD.2.2.1, by
      rintro (_ | i) hi
      · exact absurd rfl hi
      · have h1 := P.2.2.2 i
        have h2 : gmean (sGraph P.1 ρ i) = meanDeg (lists F d ρ h0.choose (some i)) :=
          gmean_eq fun u => hD.1.1 (some i) u
        rw [others_eq, h2] at h1
        exact h1⟩,
    fun i => ⟨fun j => linkGraph (pts ρ) P.1 (ptAt ρ (i, j)), hD.2.2.2 i⟩⟩

/-- The packing of the data. -/
noncomputable def glueData (x : AllData F d ρ) : Finset (Finset V) :=
  assemble x.1.1.τ x.2.1.1.2 (join fun i j => (x.2.2 i).1 j)

lemma isData_glue (x : AllData F d ρ) :
    IsData F d x.1.1 (grp ρ) (x.2.1.1.1 none) (fun i => x.2.1.1.1 (some i)) x.2.1.1.2
      (join fun i j => (x.2.2 i).1 j) :=
  (isData_iff (lost_le x.1.2.2)).2 ⟨x.2.1.2.tuple, x.2.1.2.packing, x.2.1.2.leave, fun i => (x.2.2 i).2⟩

lemma glue_mem (x : AllData F d ρ) : glueData x ∈ host F d :=
  (mem_of_isData x.1.2.1 (isData_glue x)).1

lemma glue_pattern (x : AllData F d ρ) : HasPattern F (glueData x) x.1.1 :=
  (mem_of_isData x.1.2.1 (isData_glue x)).2.1

lemma graphs_glue (x : AllData F d ρ) : graphs F (glueData x) ρ = x.2.1.1.1 := by
  funext j
  rcases j with _ | i
  · ext u v; exact ((mem_of_isData x.1.2.1 (isData_glue x)).2.2 u v).symm
  · have h : (fun i => x.2.1.1.1 (some i)) = groupGraph (grp ρ) (linkGraph (pts ρ) (glueData x)) := by
      rw [glueData, linkGraph_assemble]; exact (isData_glue x).T_eq
    exact (congrFun h i).symm

lemma glue_good (x : AllData F d ρ) : Good F (glueData x) ρ := by
  refine ⟨(admissible_iff_valid (glue_mem x) (glue_pattern x)).2 x.1.2.1, fun i => ?_⟩
  have h1 : sGraph (glueData x) ρ i = x.2.1.1.1 (some i) := congrFun (graphs_glue x) (some i)
  rw [others_eq, graphs_glue, h1, gmean_eq fun u => x.2.1.2.tuple.1 (some i) u]
  exact x.2.1.2.good (some i) (by simp [IsGroup])

/-- **The bijection of Lemma 7.3, summed over the patterns.** The packings that are admissible and good
with `ρ` correspond to a pattern, good data `(A', T_1, T_2, T_3, 𝒫')` for the pattern, and a palette
colouring of each `T_i`. -/
noncomputable def dataEquiv (F : SimpleGraph V) (d : V → ℕ) (ρ : Seq3 k V) :
    {P // P ∈ host F d ∧ Good F P ρ} ≃ AllData F d ρ where
  toFun := split
  invFun x := ⟨glueData x, glue_mem x, glue_good x⟩
  left_inv P := by
    have hp := (existsUnique_pattern P.2.1 P.2.2.1).choose_spec.1
    refine Subtype.ext ?_
    change assemble _ (insidePart (pts ρ) P.1)
      (join fun i j => linkGraph (pts ρ) P.1 (ptAt ρ (i, j))) = P.1
    rw [join_split]
    exact assemble_parts (mem_host.1 P.2.1).1 hp.real
  right_inv x := by
    refine allData_ext ?_ (Prod.ext (graphs_glue x) insidePart_assemble) fun i j => ?_
    · exact (existsUnique_pattern (glue_mem x) (glue_good x).1).unique
        (existsUnique_pattern (glue_mem x) (glue_good x).1).choose_spec.1 (glue_pattern x)
    · change linkGraph (pts ρ) (glueData x) (ptAt ρ (i, j)) = _
      rw [glueData, linkGraph_assemble, join_ptAt]

/-! ### The degrees -/

section Degrees

variable {p : HPattern (pts ρ)}

lemma lost_le_one (hv : Valid F d p) (u : Outside (pts ρ)) : lost p u ≤ 1 := by
  refine card_le_one.2 fun r hr s hs => ?_
  by_contra h
  exact hv.nb_nb r s h u (mem_filter.1 hr).2 (mem_filter.1 hs).2

open Classical in
/-- **A point misses at most two colours.** -/
theorem missing_le_two (hv : Valid F d p) (u : Outside (pts ρ)) :
    (univ.filter fun r => u ∉ supp F p r).card ≤ 2 := by
  have hcase : ∀ r, u ∉ supp F p r → F.Adj r u ∨ u ∈ p.nb r ∨ ∃ e, (r : V) ∈ e.1 ∧ p.τ e = u := by
    intro r hr
    by_contra h
    push Not at h
    exact hr ⟨h.1, h.2.1, fun ⟨e, h1, h2⟩ => h.2.2 e h1 h2⟩
  by_cases h1 : ∃ r : pts ρ, F.Adj r u
  · obtain ⟨r, hr⟩ := h1
    refine (card_le_card (t := {r}) fun s hs => mem_singleton.2 ?_).trans (by simp)
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e, -, h⟩
    · by_contra hne; exact hv.forb_forb s r hne u h hr
    · exact absurd h (hv.forb_nb r s u hr)
    · exact absurd (h ▸ hr) (hv.forb_third r e)
  by_cases h2 : ∃ r : pts ρ, u ∈ p.nb r
  · obtain ⟨r, hr⟩ := h2
    refine (card_le_card (t := {r}) fun s hs => mem_singleton.2 ?_).trans (by simp)
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e, -, h⟩
    · exact absurd ⟨s, h⟩ h1
    · by_contra hne; exact hv.nb_nb s r hne u h hr
    · exact absurd (h ▸ hr) (hv.nb_third r e)
  by_cases h3 : ∃ e, p.τ e = u
  · obtain ⟨e, he⟩ := h3
    rw [← pair_card e]
    refine card_le_card_of_injOn Subtype.val (fun s hs => ?_) fun s _ t _ h => Subtype.ext h
    rcases hcase s (mem_filter.1 hs).2 with h | h | ⟨e', h, h'⟩
    · exact absurd ⟨s, h⟩ h1
    · exact absurd ⟨s, h⟩ h2
    · rwa [p.τ.injective (h'.trans he.symm)] at h
  · refine le_of_eq_of_le (card_eq_zero.2 (filter_eq_empty_iff.2 fun s _ => ?_)) (Nat.zero_le _)
    rw [not_not]
    by_contra h
    rcases hcase s h with h | h | ⟨e, -, h⟩
    exacts [h1 ⟨s, h⟩, h2 ⟨s, h⟩, h3 ⟨e, h⟩]

/-- Every palette has at least `k - 2` colours. -/
theorem le_card_pal (hv : Valid F d p) (i : Fin 3) (u : Outside (pts ρ)) :
    k - 2 ≤ (pal F ρ p i u).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    fun j => u ∈ supp F p (ptAt ρ (i, j))
  have h2 : (univ.filter fun j : Fin k => u ∉ supp F p (ptAt ρ (i, j))).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun j => ptAt ρ (i, j)) (fun j hj => ?_)
      fun j _ j' _ h => ?_) (missing_le_two hv u)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩)
    · exact congrArg Prod.snd (ptAt_injective h)
  have h3 : (pal F ρ p i u).card =
      (univ.filter fun j : Fin k => u ∈ supp F p (ptAt ρ (i, j))).card := by
    unfold pal; congr!
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-- **All degrees are `k + O(1)`.** -/
theorem lists_close {c : ℝ} (hS : Setting c k F d) (hv : Valid F d p) (j : Option (Fin 3))
    (u : Outside (pts ρ)) : |(lists F d ρ p j u : ℝ) - k| ≤ c + 2 := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hS.deg u)
  rcases j with _ | i
  · have h1 := abs_le.1 (hS.deg (u : V))
    have h2 := lost_le_one hv u
    have h3 : (d u : ℝ) ≤ (d u - lost p u : ℕ) + 1 := by exact_mod_cast (by omega)
    have h4 : ((d u - lost p u : ℕ) : ℝ) ≤ d u := by exact_mod_cast Nat.sub_le _ _
    rw [lists, abs_le]
    constructor <;> linarith
  · have h1 := le_card_pal hv i u
    have h2 : (pal F ρ p i u).card ≤ k := (card_le_univ _).trans (by simp)
    have h3 : (k : ℝ) ≤ (pal F ρ p i u).card + 2 := by exact_mod_cast (by omega)
    have h4 : ((pal F ρ p i u).card : ℝ) ≤ k := by exact_mod_cast h2
    rw [lists, abs_le]
    constructor <;> linarith

/-- The degrees of the graphs `T_i` of an admissible pair are `k - 2, k - 1` or `k`. -/
theorem gmean_sGraph {P : Finset (Finset V)} (hP : P ∈ Omega F d) (H : Admissible F P (pts ρ))
    (hN : 0 < Fintype.card (Outside (pts ρ))) (i : Fin 3) : |gmean (sGraph P ρ i) - k| ≤ 2 := by
  obtain ⟨p, hp, -⟩ := existsUnique_pattern hP H
  have hv := (admissible_iff_valid hP hp).1 H
  refine abs_meanDeg_sub_le hN fun u => ?_
  have h0 : (nbh (sGraph P ρ i) u).card = (pal F ρ p i u).card :=
    ((isData_of_mem (grp ρ) hP hp).deg_T i u).trans (by classical exact (card_pal p i u).symm ▸ by congr!)
  have h1 := le_card_pal hv i u
  have h2 : (pal F ρ p i u).card ≤ k := (card_le_univ _).trans (by simp)
  have h3 : (k : ℝ) ≤ (pal F ρ p i u).card + 2 := by exact_mod_cast (by omega)
  have h4 : ((pal F ρ p i u).card : ℝ) ≤ k := by exact_mod_cast h2
  rw [h0, abs_le]
  constructor <;> linarith

end Degrees

/-! ### The palette classes -/

section Palettes

/-- The constant of the palette classes and of the tuples. -/
noncomputable def palConst (c : ℝ) : ℕ := 7 * ⌈c⌉₊ + 12

variable {c : ℝ}

open Classical in
/-- **The deficit of a support:** `|U_r| = N' - O(k)`, for each `r` separately. -/
theorem card_compl_supp (hS : Setting c k F d) (hk : 1 ≤ k) {p : HPattern (pts ρ)} (hv : Valid F d p)
    (r : pts ρ) : (univ.filter fun u => u ∉ supp F p r).card ≤ (2 * ⌈c⌉₊ + 4) * k := by
  have hc := Nat.le_ceil c
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := univ.filter fun u : Outside (pts ρ) => F.Adj r u with hA
  have h1 : A.card ≤ ⌈c⌉₊ * k := by
    have h2 : A.card ≤ forbDeg F r := by
      refine card_le_card_of_injOn Subtype.val (fun u hu => ?_) fun u _ v _ h => Subtype.ext h
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
    have h3 : (forbDeg F r : ℝ) ≤ (⌈c⌉₊ * k : ℕ) := by
      push_cast
      exact (hS.forb r).trans (by gcongr)
    exact h2.trans (by exact_mod_cast h3)
  have h2 : (p.nb r).card ≤ (⌈c⌉₊ + 1) * k := by
    rw [hv.card_nb]
    have h3 := (abs_le.1 (hS.deg r)).2
    have h4 : (d r : ℝ) ≤ ((⌈c⌉₊ + 1) * k : ℕ) := by
      push_cast
      nlinarith [(Nat.cast_nonneg ⌈c⌉₊ : (0 : ℝ) ≤ _)]
    exact_mod_cast h4
  set B := univ.filter fun u : Outside (pts ρ) => u ∉ palette p.τ r with hB
  have h3 : B.card ≤ 3 * k := by
    have h4 := Colour.Palette.reserve_support p.τ r
    have h5 : (univ.filter fun u : Outside (pts ρ) => u ∈ palette p.τ r).card =
        Fintype.card (Outside (pts ρ)) - ((pts ρ).card - 1) := by
      rw [← h4]; congr 1; ext u; simp [Colour.Palette.support, Colour.Palette.reserve]
    have h6 : (univ.filter fun u : Outside (pts ρ) => u ∈ palette p.τ r).card + B.card =
        Fintype.card (Outside (pts ρ)) := by
      rw [← card_univ, hB]
      exact card_filter_add_card_filter_not (s := (univ : Finset (Outside (pts ρ)))) fun u => u ∈ palette p.τ r
    have h7 := card_pts ρ
    omega
  have h4 : (univ.filter fun u => u ∉ supp F p r) ⊆ A ∪ p.nb r ∪ B := by
    intro u hu
    have h5 : ¬(¬F.Adj r u ∧ u ∉ p.nb r ∧ u ∈ palette p.τ r) := (mem_filter.1 hu).2
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  calc _ ≤ _ := h5
    _ ≤ ⌈c⌉₊ * k + (⌈c⌉₊ + 1) * k + 3 * k := by omega
    _ = _ := by ring

/-- **The groups `R_i` define palette classes on `V'`** in the sense of Section 6: every point misses at most two
colours, `O(k²)` points miss a colour, and every support `U_r` is even and has size `N' - O(k)`. The sizes of the
supports are in general different. -/
theorem pal_admissible (hS : Setting c k F d) (hk : 1 ≤ k) (π : Pat F d ρ) (i : Fin 3) :
    Palettes.Admissible (pal F ρ π.1 i) (palConst c) := by
  classical
  obtain ⟨p, hv, P, hP, hp⟩ := π
  have hsupp : ∀ j, Colour.Palette.support (pal F ρ p i) j = univ.filter fun u => u ∈ supp F p (ptAt ρ (i, j)) := by
    intro j; ext u; simp [Colour.Palette.support, mem_pal]
  refine Palettes.Admissible.of_supports (fun u => ?_) (fun j => ?_) fun j => ?_
  · rw [Fintype.card_fin]; exact le_card_pal hv i u
  · have h1 := isData_of_mem (grp ρ) hP hp
    rw [hsupp]
    exact even_of_perfect (G := linkGraph (pts ρ) P (ptAt ρ (i, j)))
      (fun u v h => mem_filter.2 ⟨mem_univ _, h1.col_supp _ u v h⟩)
      fun u hu => h1.col_perfect _ u (mem_filter.1 hu).2
  · have h1 := card_compl_supp hS hk hv (ptAt ρ (i, j))
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Outside (pts ρ))))
      fun u => u ∈ supp F p (ptAt ρ (i, j))
    rw [card_univ] at h2
    rw [hsupp, Fintype.card_fin, ← h2]
    refine Nat.add_le_add_left (h1.trans (Nat.mul_le_mul_right _ ?_)) _
    unfold palConst; omega

open Classical in
/-- The exceptional points: the points of `X`, and the points outside some `U_r`. -/
noncomputable def excPts (F : SimpleGraph V) (X : Finset V) (p : HPattern (pts ρ)) : Finset (Outside (pts ρ)) :=
  univ.filter fun u => (u : V) ∈ X ∨ ∃ r, u ∉ supp F p r

lemma pal_eq_univ {X : Finset V} {p : HPattern (pts ρ)} {u : Outside (pts ρ)} (hu : u ∉ excPts F X p) (i : Fin 3) :
    pal F ρ p i u = univ := by
  classical
  refine eq_univ_iff_forall.2 fun j => mem_pal.2 ?_
  by_contra h
  exact hu (mem_filter.2 ⟨mem_univ _, Or.inr ⟨_, h⟩⟩)

/-- **The degree lists are constant outside the exceptional points.** This is the place where the assumption on `d` is
used; there is no assumption on the degrees of `F`. -/
theorem lists_flat {X : Finset V} (hX : ∀ u ∉ X, ∀ v ∉ X, d u = d v) {p : HPattern (pts ρ)}
    (j : Option (Fin 3)) {u v : Outside (pts ρ)} (hu : u ∉ excPts F X p) (hv : v ∉ excPts F X p) :
    lists F d ρ p j u = lists F d ρ p j v := by
  classical
  rcases j with _ | i
  · have key : ∀ w : Outside (pts ρ), w ∉ excPts F X p → (w : V) ∉ X ∧ lost p w = 0 := by
      intro w hw
      have hw' : ¬((w : V) ∈ X ∨ ∃ r, w ∉ supp F p r) := fun h => hw (mem_filter.2 ⟨mem_univ _, h⟩)
      push Not at hw'
      exact ⟨hw'.1, card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hw'.2 r).2.1 h)⟩
    rw [lists, lists, (key u hu).2, (key v hv).2, hX _ (key u hu).1 _ (key v hv).1]
  · rw [lists, lists, pal_eq_univ hu, pal_eq_univ hv]

/-- **There are `O(k²)` exceptional points.** -/
theorem card_excPts (hS : Setting c k F d) (hk : 1 ≤ k) {X : Finset V} (hX : (X.card : ℝ) ≤ c * k ^ 2)
    {p : HPattern (pts ρ)} (hv : Valid F d p) : (excPts F X p).card ≤ palConst c * k ^ 2 := by
  classical
  have h1 : excPts F X p ⊆ (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X) ∪
      univ.biUnion fun r => univ.filter fun u => u ∉ supp F p r := by
    intro u hu
    rcases (mem_filter.1 hu).2 with h | ⟨r, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨r, mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩)
  have h2 : (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X).card ≤ ⌈c⌉₊ * k ^ 2 := by
    have h3 : (univ.filter fun u : Outside (pts ρ) => (u : V) ∈ X).card ≤ X.card :=
      card_le_card_of_injOn Subtype.val (fun u hu => (mem_filter.1 hu).2) fun u _ v _ h => Subtype.ext h
    have h4 : (X.card : ℝ) ≤ (⌈c⌉₊ * k ^ 2 : ℕ) := by
      push_cast; exact hX.trans (by gcongr; exact Nat.le_ceil c)
    exact h3.trans (by exact_mod_cast h4)
  have h3 : (univ.biUnion fun r : pts ρ => univ.filter fun u => u ∉ supp F p r).card ≤
      3 * k * ((2 * ⌈c⌉₊ + 4) * k) := by
    refine (card_biUnion_le_card_mul _ _ _ fun r _ => card_compl_supp hS hk hv r).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_coe, card_pts]
  calc _ ≤ _ := card_le_card h1
    _ ≤ _ := card_union_le _ _
    _ ≤ ⌈c⌉₊ * k ^ 2 + 3 * k * ((2 * ⌈c⌉₊ + 4) * k) := add_le_add h2 h3
    _ = _ := by unfold palConst; ring

/-- The normalized number `f_i` of colourings. -/
noncomputable def colF (F : SimpleGraph V) (ρ : Seq3 k V) (p : HPattern (pts ρ)) (i : Fin 3)
    (G : SimpleGraph (Outside (pts ρ))) : ℝ :=
  Nat.card (Palette.Colouring (pal F ρ p i) G) / DeletionBridge.norm F ρ p i

lemma colF_nonneg (F : SimpleGraph V) (ρ : Seq3 k V) (p : HPattern (pts ρ)) (i : Fin 3)
    (G : SimpleGraph (Outside (pts ρ))) : 0 ≤ colF F ρ p i G :=
  div_nonneg (Nat.cast_nonneg _) (norm_pos p i).le

/-- **The tuples of Section 7.3 are tuples of Proposition 6.5:** the class of `A'` and two palette classes. -/
theorem tupleSystem (hS : Setting c k F d) (hk : 1 ≤ k) {X : Finset V} (hX : (X.card : ℝ) ≤ c * k ^ 2)
    (hflat : ∀ u ∉ X, ∀ v ∉ X, d u = d v) (π : Pat F d ρ)
    (hne : Nonempty (GroupData (restr (pts ρ) F) (lists F d ρ π.1))) (l : Fin 3) :
    Palettes.TupleSystem (cut (some l) (lists F d ρ π.1)) (restr (pts ρ) F) (excPts F X π.1) k (palConst c) := by
  obtain ⟨z⟩ := hne
  have hc := Nat.le_ceil c
  refine ⟨?_, card_excPts hS hk hX π.2.1, bounded_of_forbDeg fun v => ?_, fun j =>
    ⟨⟨z.1.1 j.1, fun v => z.2.tuple.1 j.1 v, fun _ _ _ h => h⟩⟩, fun j v => ?_, fun j x hx y hy =>
      lists_flat hflat j.1 hx hy⟩
  · refine (card_rest_le _).trans ?_
    rw [Fintype.card_option, Fintype.card_fin]
    unfold palConst; omega
  · refine (forbDeg_restr ρ F v).trans ?_
    have h4 : (forbDeg F (v : V) : ℝ) ≤ (palConst c * k : ℕ) := by
      refine (hS.forb v).trans ?_
      push_cast
      gcongr
      unfold palConst; push_cast; linarith [(Nat.cast_nonneg ⌈c⌉₊ : (0 : ℝ) ≤ _)]
    exact_mod_cast h4
  · refine (lists_close hS π.2.1 j.1 v).trans ?_
    unfold palConst; push_cast; linarith [(Nat.cast_nonneg ⌈c⌉₊ : (0 : ℝ) ≤ _)]

/-- The two palette components. -/
theorem paletteAt (hS : Setting c k F d) (hk : 1 ≤ k) (X : Finset V) (π : Pat F d ρ) (l i : Fin 3)
    (hi : (some i : Option (Fin 3)) ≠ some l) :
    Palettes.PaletteAt (cut (some l) (lists F d ρ π.1)) (excPts F X π.1) (palConst c) ⟨some i, hi⟩
      (pal F ρ π.1 i) := by
  classical
  refine ⟨pal_admissible hS hk π i, fun _ => rfl, fun u hu => ?_⟩
  by_contra h
  exact (mem_filter.1 hu).2 (pal_eq_univ h i)

/-- **Proposition 6.5 for the deletion:** under the uniform law `ℚ_l` on the triples `(A', T_i, T_{i'})` the first two
moments of `f_i f_{i'}` are `1 + O(k^{-1/2})`, uniformly over all patterns for which good data exist. -/
theorem pairMoments (hS : Setting c k F d) (hk : 152 ≤ k) (hC : palConst c + 3 ≤ k)
    (hn : k ^ 100 ≤ Fintype.card (Outside (pts ρ))) {X : Finset V} (hX : (X.card : ℝ) ≤ c * k ^ 2)
    (hflat : ∀ u ∉ X, ∀ v ∉ X, d u = d v) (π : Pat F d ρ)
    (hne : Nonempty (GroupData (restr (pts ρ) F) (lists F d ρ π.1))) :
    PairMoments (restr (pts ρ) F) (lists F d ρ π.1) (colF F ρ π.1) (36 * √(1 / (k : ℝ))) := by
  have hk1 : 1 ≤ k := by omega
  have hnorm : ∀ i, DeletionBridge.norm F ρ π.1 i = Palette.meanCol (pal F ρ π.1 i) := fun i =>
    norm_eq (Palettes.mean_pos (pal_admissible hS hk1 π i) (by rwa [Fintype.card_fin])
      (by rw [Fintype.card_fin]; omega) (by rwa [Fintype.card_fin]))
  have key : ∀ l : Fin 3, _ := fun l => Palettes.tuple_moments (tupleSystem hS hk1 hX hflat π hne l) hk hC hn
    (paletteAt hS hk1 X π l (l + 1) (some_ne l).1) (paletteAt hS hk1 X π l (l + 2) (some_ne l).2)
    (fun h => by
      have h4 := Option.some.inj (congrArg Subtype.val h)
      revert h4; revert l; decide)
  have hval : ∀ (l : Fin 3) (t : Colour.Disjoint.Tuples (cut (some l) (lists F d ρ π.1)) (restr (pts ρ) F)),
      pairF (colF F ρ π.1) l (tupleEquiv _ _ t).1 =
        Palettes.normalized (cut (some l) (lists F d ρ π.1)) (restr (pts ρ) F) ⟨some (l + 1), (some_ne l).1⟩
          (pal F ρ π.1 (l + 1)) t *
        Palettes.normalized (cut (some l) (lists F d ρ π.1)) (restr (pts ρ) F) ⟨some (l + 2), (some_ne l).2⟩
          (pal F ρ π.1 (l + 2)) t := by
    intro l t
    unfold pairF colF
    rw [hnorm, hnorm]
    rfl
  constructor
  · intro l
    rw [← uExp_equiv (tupleEquiv _ _)]
    simp only [hval]
    exact (key l).1
  · intro l
    rw [← uExp_equiv (tupleEquiv _ _)]
    simp only [hval, mul_pow]
    exact (key l).2

end Palettes

end TdHost.AllTests

end
