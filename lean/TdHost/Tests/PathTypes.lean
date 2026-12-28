module

public import TdHost.Inputs
public import StsV4.Host.Smoothing

/-!
# Path flips that preserve a degree list

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The first part of the proof of Lemma 3.3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete
Graphs*. Let `y ≠ z`. The paths of Lemma 2.3 have two ends each. A path has type `0`, `+` or `-` if `io = 0`, `2`, `-2`,
where `io` is the sum over the two ends `i` of the indicator that `y i` is uncovered minus the indicator that `z i` is
uncovered. Flipping a path of type `0`, or one path of type `+` together with one of type `-`, preserves all degrees.

* `Act`: the ends of the paths that avoid a set `X` of excluded points.
* `row_compare`: the inequality (3.13) between the rows of `y` and `z`, for the law with density proportional to
  `exp (t Y)`, a statistic `Y` that changes by at most `8` under a flip, and a set `T` that may depend on the packing if
  no flip changes it.
-/

@[expose] public section

namespace TdEmpty

open Finset StsV4 StsV4.Host TdHost.Inputs
open scoped Classical

variable {N : ℕ} {P : Finset (Finset (Fin N))} {y z w i j : Fin N}

/-- The indicator that the pair `u v` is uncovered. -/
noncomputable def lv (P : Finset (Finset (Fin N))) (u v : Fin N) : ℝ := adj (leaveGraph P) u v

lemma lv_symm (u v : Fin N) : lv P u v = lv P v u := adj_symm _ _ _
lemma lv_nonneg (u v : Fin N) : 0 ≤ lv P u v := adj_nonneg _ _ _
lemma lv_le_one (u v : Fin N) : lv P u v ≤ 1 := adj_le_one _ _ _
lemma lv_self (u : Fin N) : lv P u u = 0 := adj_of_not (SimpleGraph.irrefl _)

lemma lv_congr {Q : Finset (Finset (Fin N))} {u v a b : Fin N}
    (h : (leaveGraph Q).Adj u v ↔ (leaveGraph P).Adj a b) : lv Q u v = lv P a b := by
  unfold lv
  by_cases h1 : (leaveGraph P).Adj a b
  · rw [adj_of h1, adj_of (h.2 h1)]
  · rw [adj_of_not h1, adj_of_not fun h2 => h1 (h.1 h2)]

/-- `i` is an end of a path. -/
def IsEnd (P : Finset (Finset (Fin N))) (y z i : Fin N) : Prop :=
  (i ≠ y ∧ i ≠ z) ∧ ¬((leaveGraph P).Adj y i ↔ (leaveGraph P).Adj z i)

/-- The difference of the rows of `y` and `z`. -/
noncomputable def sg (P : Finset (Finset (Fin N))) (y z i : Fin N) : ℝ := lv P y i - lv P z i

lemma IsEnd.cases (h : IsEnd P y z i) :
    (lv P y i = 1 ∧ lv P z i = 0) ∨ (lv P y i = 0 ∧ lv P z i = 1) := by
  obtain ⟨-, h⟩ := h
  unfold lv
  by_cases h1 : (leaveGraph P).Adj y i <;> by_cases h2 : (leaveGraph P).Adj z i
  · exact absurd (iff_of_true h1 h2) h
  · exact Or.inl ⟨adj_of h1, adj_of_not h2⟩
  · exact Or.inr ⟨adj_of_not h1, adj_of h2⟩
  · exact absurd (iff_of_false h1 h2) h

lemma eq_of_not_isEnd (h1 : i ≠ y) (h2 : i ≠ z) (h : ¬IsEnd P y z i) : lv P y i = lv P z i :=
  lv_congr (not_not.1 fun h3 => h ⟨⟨h1, h2⟩, h3⟩)

lemma mem_ends : i ∈ pathEnds P y z w ↔
    (flipGraph P y z).connectedComponentMk i = (flipGraph P y z).connectedComponentMk w ∧ IsEnd P y z i :=
  mem_pathEnds

lemma IsEnd.self_mem (h : IsEnd P y z w) : w ∈ pathEnds P y z w := mem_ends.2 ⟨rfl, h⟩

lemma ends_congr (h : i ∈ pathEnds P y z w) : pathEnds P y z i = pathEnds P y z w := by
  ext j; rw [mem_ends, mem_ends, (mem_ends.1 h).1]

lemma ends_comm (hw : IsEnd P y z w) (h : i ∈ pathEnds P y z w) : w ∈ pathEnds P y z i := by
  rw [ends_congr h]; exact hw.self_mem

lemma card_ends_le (hP : IsPacking P) (hyz : y ≠ z) (w : Fin N) : (pathEnds P y z w).card ≤ 2 :=
  PathFlips.ends_le ((Interop.packing_iff P).1 hP) hyz w

lemma card_ends (hP : IsPacking P) (hyz : y ≠ z) (h : IsEnd P y z w) : (pathEnds P y z w).card = 2 := by
  have h1 : w ∈ PathFlips.ends P y z w := h.self_mem
  obtain ⟨-, -, h2⟩ := mem_filter.1 h1
  exact PathFlips.two_ends ((Interop.packing_iff P).1 hP) hyz w h2

/-! ### The effect of a flip -/

section Flip

variable (hP : IsPacking P) (hyz : y ≠ z) (w : Fin N)
include hP hyz

lemma flip_packing : IsPacking (exchangePath P y z w) := (flip_exchange hP hyz w).1

lemma flip_flip : exchangePath (exchangePath P y z w) y z w = P := (flip_exchange hP hyz w).2.2.2.1

lemma flip_adj_y (hi : i ∈ pathEnds P y z w) :
    (leaveGraph (exchangePath P y z w)).Adj y i ↔ (leaveGraph P).Adj z i :=
  ((flip_exchange hP hyz w).2.2.2.2.1 i hi).1

lemma flip_adj_z (hi : i ∈ pathEnds P y z w) :
    (leaveGraph (exchangePath P y z w)).Adj z i ↔ (leaveGraph P).Adj y i :=
  ((flip_exchange hP hyz w).2.2.2.2.1 i hi).2

lemma flip_adj_y_not (hi : i ∉ pathEnds P y z w) :
    (leaveGraph (exchangePath P y z w)).Adj y i ↔ (leaveGraph P).Adj y i := by
  refine (flip_exchange hP hyz w).2.2.2.2.2 y i fun j hj => ⟨fun h => ?_, fun h => ?_⟩
  · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hi (h ▸ hj)
    · exact (mem_ends.1 hj).2.1.1 h.symm
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hyz h
    · exact (mem_ends.1 hj).2.1.1 h.symm

lemma flip_adj_z_not (hi : i ∉ pathEnds P y z w) :
    (leaveGraph (exchangePath P y z w)).Adj z i ↔ (leaveGraph P).Adj z i := by
  refine (flip_exchange hP hyz w).2.2.2.2.2 z i fun j hj => ⟨fun h => ?_, fun h => ?_⟩
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hyz h.symm
    · exact (mem_ends.1 hj).2.1.2 h.symm
  · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hi (h ▸ hj)
    · exact (mem_ends.1 hj).2.1.2 h.symm

lemma flip_out {u v : Fin N} (hu : u ≠ y ∧ u ≠ z) (hv : v ≠ y ∧ v ≠ z) :
    lv (exchangePath P y z w) u v = lv P u v := by
  refine lv_congr ((flip_exchange hP hyz w).2.2.2.2.2 u v fun j hj => ⟨fun h => ?_, fun h => ?_⟩)
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    exacts [hu.1 h, hv.1 h]
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    exacts [hu.2 h, hv.2 h]

/-- The row of a point outside the path does not change. -/
lemma flip_row {x : Fin N} (hx : x ≠ y ∧ x ≠ z) (h : x ∉ pathEnds P y z w) (v : Fin N) :
    lv (exchangePath P y z w) x v = lv P x v := by
  by_cases h1 : v = y
  · rw [h1, lv_symm x, lv_symm x]; exact lv_congr (flip_adj_y_not hP hyz w h)
  by_cases h2 : v = z
  · rw [h2, lv_symm x, lv_symm x]; exact lv_congr (flip_adj_z_not hP hyz w h)
  · exact flip_out hP hyz w hx ⟨h1, h2⟩

lemma lv_flip_y (i : Fin N) : lv (exchangePath P y z w) y i =
    lv P y i - if i ∈ pathEnds P y z w then sg P y z i else 0 := by
  split_ifs with h
  · rw [lv_congr (flip_adj_y hP hyz w h), sg]; ring
  · rw [lv_congr (flip_adj_y_not hP hyz w h), sub_zero]

lemma lv_flip_z (i : Fin N) : lv (exchangePath P y z w) z i =
    lv P z i + if i ∈ pathEnds P y z w then sg P y z i else 0 := by
  split_ifs with h
  · rw [lv_congr (flip_adj_z hP hyz w h), sg]; ring
  · rw [lv_congr (flip_adj_z_not hP hyz w h), add_zero]

lemma sg_flip (i : Fin N) : sg (exchangePath P y z w) y z i =
    if i ∈ pathEnds P y z w then -sg P y z i else sg P y z i := by
  rw [sg, lv_flip_y hP hyz, lv_flip_z hP hyz]
  split_ifs <;> rw [sg] <;> ring

lemma isEnd_flip (i : Fin N) : IsEnd (exchangePath P y z w) y z i ↔ IsEnd P y z i := by
  refine and_congr_right fun _ => not_congr ?_
  by_cases h : i ∈ pathEnds P y z w
  · rw [flip_adj_y hP hyz w h, flip_adj_z hP hyz w h]; exact iff_comm
  · rw [flip_adj_y_not hP hyz w h, flip_adj_z_not hP hyz w h]

lemma ends_flip (i : Fin N) : pathEnds (exchangePath P y z w) y z i = pathEnds P y z i := by
  ext j
  rw [mem_ends, mem_ends, isEnd_flip hP hyz, (flip_exchange hP hyz w).2.2.1]

end Flip

/-! ### The types of the paths -/

/-- The imbalance of the path of `w`: `0`, `2` or `-2`. -/
noncomputable def io (P : Finset (Finset (Fin N))) (y z w : Fin N) : ℝ := ∑ i ∈ pathEnds P y z w, sg P y z i

/-- `w` is an end of a path that has no end in `X`. -/
def Act (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) (w : Fin N) : Prop :=
  IsEnd P y z w ∧ Disjoint (pathEnds P y z w) X

variable {X : Finset (Fin N)}

lemma io_spec (hP : IsPacking P) (hyz : y ≠ z) (h : IsEnd P y z w) :
    (lv P y w = 1 ∧ lv P z w = 0 ∧ (io P y z w = 0 ∨ io P y z w = 2)) ∨
      (lv P y w = 0 ∧ lv P z w = 1 ∧ (io P y z w = 0 ∨ io P y z w = -2)) := by
  have h1 : ((pathEnds P y z w).erase w).card = 1 := by
    rw [card_erase_of_mem h.self_mem, card_ends hP hyz h]
  obtain ⟨j, hj⟩ := card_eq_one.1 h1
  have h2 : IsEnd P y z j := (mem_ends.1 (mem_of_mem_erase (by rw [hj]; exact mem_singleton_self j))).2
  have h3 : io P y z w = sg P y z w + sg P y z j := by
    rw [io, ← add_sum_erase _ _ h.self_mem, hj, sum_singleton]
  rw [h3, sg, sg]
  rcases h.cases with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2.cases with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rw [a1, a2, b1, b2] <;> norm_num

lemma act_congr (h : Act P y z X w) (hi : i ∈ pathEnds P y z w) : Act P y z X i :=
  ⟨(mem_ends.1 hi).2, by rw [ends_congr hi]; exact h.2⟩

section Flip2

variable (hP : IsPacking P) (hyz : y ≠ z) (w : Fin N)
include hP hyz

lemma act_flip (i : Fin N) : Act (exchangePath P y z w) y z X i ↔ Act P y z X i := by
  unfold Act; rw [isEnd_flip hP hyz, ends_flip hP hyz]

lemma io_flip (hi : IsEnd P y z i) : io (exchangePath P y z w) y z i =
    if i ∈ pathEnds P y z w then -io P y z i else io P y z i := by
  rw [io, ends_flip hP hyz]
  split_ifs with h
  · rw [io, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [sg_flip hP hyz, ite_eq_left (ends_congr h ▸ hj)]
  · refine sum_congr rfl fun j hj => ?_
    rw [sg_flip hP hyz, ite_eq_right fun h1 => h ?_]
    rw [← ends_congr h1, ends_congr hj]
    exact hi.self_mem

/-- The degrees after a flip. -/
lemma deg_flip (u : Fin N) : ∑ v, lv (exchangePath P y z w) u v =
    ∑ v, lv P u v - (if u = y then io P y z w else 0) + if u = z then io P y z w else 0 := by
  have h0 : ∑ i, (if i ∈ pathEnds P y z w then sg P y z i else 0) = io P y z w := by
    rw [sum_ite_mem, univ_inter, io]
  by_cases h1 : u = y
  · rw [ite_eq_left h1, ite_eq_right fun h => hyz (h1.symm.trans h), h1]
    simp only [lv_flip_y hP hyz, sum_sub_distrib, h0, add_zero]
  by_cases h2 : u = z
  · rw [ite_eq_right h1, ite_eq_left h2, h2]
    simp only [lv_flip_z hP hyz, sum_add_distrib, h0, sub_zero]
  rw [ite_eq_right h1, ite_eq_right h2, sub_zero, add_zero]
  by_cases h : u ∈ pathEnds P y z w
  · rw [← Equiv.sum_comp (Equiv.swap y z) fun v => lv P u v]
    refine sum_congr rfl fun v _ => ?_
    by_cases h3 : v = y
    · rw [h3, Equiv.swap_apply_left, lv_symm u, lv_symm u]
      exact lv_congr (flip_adj_y hP hyz w h)
    by_cases h4 : v = z
    · rw [h4, Equiv.swap_apply_right, lv_symm u, lv_symm u]
      exact lv_congr (flip_adj_z hP hyz w h)
    · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      exact flip_out hP hyz w ⟨h1, h2⟩ ⟨h3, h4⟩
  · exact sum_congr rfl fun v _ => flip_row hP hyz w ⟨h1, h2⟩ h v

end Flip2

/-! ### The number of paths of each type -/

/-- The ends of the paths that have an end in `X`. -/
noncomputable def excl (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun i => IsEnd P y z i ∧ ¬Act P y z X i

/-- The ends of the paths of type `c`. -/
noncomputable def typ (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) (c : ℝ) : Finset (Fin N) :=
  univ.filter fun i => Act P y z X i ∧ io P y z i = c

lemma mem_typ {c : ℝ} : i ∈ typ P y z X c ↔ Act P y z X i ∧ io P y z i = c := by simp [typ]

/-- The contribution of the excluded ends. -/
noncomputable def exSum (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) : ℝ :=
  ∑ i ∈ excl P y z X, sg P y z i

/-- The number of ends of paths of the types `+` and `-`. -/
noncomputable def hom (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) : ℕ :=
  (univ.filter fun i => Act P y z X i ∧ io P y z i ≠ 0).card

section Count

variable (hP : IsPacking P) (hyz : y ≠ z)
include hP hyz

lemma card_excl_le (X : Finset (Fin N)) : (excl P y z X).card ≤ 2 * X.card := by
  have h : excl P y z X ⊆ X.biUnion fun x => pathEnds P y z x := by
    intro i hi
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
    have h3 : ¬Disjoint (pathEnds P y z i) X := fun h => h2 ⟨h1, h⟩
    obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.1 h3
    exact mem_biUnion.2 ⟨x, hx2, ends_comm h1 hx1⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ 2 fun x _ => card_ends_le hP hyz x).trans ?_)
  rw [mul_comm]

omit hP hyz in
lemma abs_sg_le (i : Fin N) : |sg P y z i| ≤ 1 := by
  rw [sg, abs_le]
  constructor <;> linarith [lv_nonneg (P := P) y i, lv_nonneg (P := P) z i, lv_le_one (P := P) y i,
    lv_le_one (P := P) z i]

lemma abs_exSum_le (X : Finset (Fin N)) : |exSum P y z X| ≤ 2 * X.card := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sg_le i).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_excl_le hP hyz X

lemma card_types (X : Finset (Fin N)) :
    ((typ P y z X 2).card : ℝ) + (typ P y z X (-2)).card = hom P y z X := by
  have h : typ P y z X 2 ∪ typ P y z X (-2) = univ.filter fun i => Act P y z X i ∧ io P y z i ≠ 0 := by
    ext i
    simp only [mem_union, mem_typ, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by rw [h2]; norm_num⟩
    · rintro ⟨h1, h2⟩
      rcases io_spec hP hyz h1.1 with ⟨-, -, h3 | h3⟩ | ⟨-, -, h3 | h3⟩
      exacts [absurd h3 h2, Or.inl ⟨h1, h3⟩, absurd h3 h2, Or.inr ⟨h1, h3⟩]
  have hd : Disjoint (typ P y z X 2) (typ P y z X (-2)) := Finset.disjoint_left.2 fun i h1 h2 => by
    have := (mem_typ.1 h1).2.symm.trans (mem_typ.1 h2).2
    norm_num at this
  rw [hom, ← h, card_union_of_disjoint hd]
  push_cast; rfl

/-- **The identity (3.11)**, with the excluded paths. -/
lemma imbalance (X : Finset (Fin N)) : ((typ P y z X 2).card : ℝ) - (typ P y z X (-2)).card =
    ∑ i, lv P y i - ∑ i, lv P z i - exSum P y z X := by
  set S := univ.filter fun i => Act P y z X i with hS
  have h1 : ∑ i, lv P y i - ∑ i, lv P z i = ∑ i ∈ S, sg P y z i + exSum P y z X := by
    have h2 : ∑ i, sg P y z i = ∑ i ∈ univ.filter fun i => IsEnd P y z i, sg P y z i := by
      rw [← sum_filter_add_sum_filter_not univ (fun i => IsEnd P y z i)]
      refine add_eq_left.2 ?_
      have h3 : ∀ i ∈ univ.filter fun i => ¬IsEnd P y z i, sg P y z i =
          (if i = z then lv P y z else 0) - if i = y then lv P y z else 0 := by
        intro i hi
        have hi' := (mem_filter.1 hi).2
        by_cases a1 : i = y
        · rw [ite_eq_left a1, ite_eq_right fun h => hyz (a1.symm.trans h), a1, sg, lv_self, lv_symm z y]
        by_cases a2 : i = z
        · rw [ite_eq_left a2, ite_eq_right a1, a2, sg, lv_self]
        · rw [ite_eq_right a1, ite_eq_right a2, sg, eq_of_not_isEnd a1 a2 hi', sub_self, sub_zero]
      rw [sum_congr rfl h3, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left, ite_eq_left, sub_self]
      · exact mem_filter.2 ⟨mem_univ _, fun h => h.1.1 rfl⟩
      · exact mem_filter.2 ⟨mem_univ _, fun h => h.1.2 rfl⟩
    rw [← sum_sub_distrib]
    change ∑ i, sg P y z i = _
    rw [h2, ← sum_filter_add_sum_filter_not (univ.filter fun i => IsEnd P y z i) (fun i => Act P y z X i),
      filter_filter, filter_filter]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [hS, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have h2 : ∑ i ∈ S, io P y z i = 2 * ∑ i ∈ S, sg P y z i := by
    unfold io
    rw [sum_comm' (t' := S) (s' := fun j => pathEnds P y z j), mul_sum]
    · refine sum_congr rfl fun j hj => ?_
      rw [sum_const, card_ends hP hyz (mem_filter.1 hj).2.1, nsmul_eq_mul]; norm_num
    · intro i j
      simp only [hS, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨ends_comm h.1.1 h.2, act_congr h.1 h.2⟩,
        fun h => ⟨act_congr h.2 h.1, ends_comm h.2.1 h.1⟩⟩
  have h3 : ∑ i ∈ S, io P y z i = 2 * ((typ P y z X 2).card : ℝ) - 2 * (typ P y z X (-2)).card := by
    have h4 : ∀ i ∈ S, io P y z i = 2 * (if io P y z i = 2 then 1 else 0) -
        2 * if io P y z i = -2 then 1 else 0 := by
      intro i hi
      rcases io_spec hP hyz (mem_filter.1 hi).2.1 with ⟨-, -, h3 | h3⟩ | ⟨-, -, h3 | h3⟩ <;>
        rw [h3] <;> norm_num
    rw [sum_congr rfl h4, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, hS, filter_filter,
      filter_filter]
    rfl
  linarith

variable (w : Fin N) (hw : Act P y z X w)
include hw

omit hw in
lemma excl_flip : excl (exchangePath P y z w) y z X = excl P y z X := by
  unfold excl
  refine filter_congr fun i _ => ?_
  rw [isEnd_flip hP hyz, act_flip hP hyz]

lemma exSum_flip : exSum (exchangePath P y z w) y z X = exSum P y z X := by
  rw [exSum, excl_flip hP hyz w, exSum]
  refine sum_congr rfl fun i hi => ?_
  rw [sg_flip hP hyz, ite_eq_right fun h => (mem_filter.1 hi).2.2 (act_congr hw h)]

omit hw in
lemma hom_flip : hom (exchangePath P y z w) y z X = hom P y z X := by
  unfold hom
  congr 1
  refine filter_congr fun i _ => ?_
  rw [act_flip hP hyz]
  refine and_congr_right fun h => ?_
  rw [io_flip hP hyz w h.1]
  split_ifs
  · exact neg_ne_zero
  · exact Iff.rfl

end Count

end TdEmpty

end
