module

public import TdHost.AllTests.Moments

/-!
# Lemma 7.5. Coloured data for a fixed pattern

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

The graphs `A', T_1, T_2, T_3` are indexed by `Option (Fin 3)`, with `none` for the free leave `A'`. Every graph is
tested at the mean `h_i` of its own degree list.

* `IsGoodData`, `GoodData`: the set `𝒟'` of Section 7.3 of the data (i), (ii) that satisfy (7.3).
* `fibre_le`, `le_fibre`: `Z_{1/4} ≤ W^*_l ≤ W_l`, the left one outside a rare event.
* `group_density`: the moments (7.5) of the density `g_l`, from Lemma 7.2, Lemma 3.2 and Lemma 3.4.
* `coloured_mean`, `coloured_event`: **Lemma 7.5 (i), (ii)**.

The elementary inequalities and the conditional uniformity are those of `StsV4.Host.Coloured`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost.AllTests

open Finset StsV4 StsV4.Local StsV4.Local.Prescription
open StsV4.Host
open StsV4.Prob.Finite (uExp uProb)

/-! ### The data -/

section GoodData

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {F : SimpleGraph V} {D : ι → V → ℕ} {T : ι → Prop}

/-- The data (i), (ii) of Lemma 7.3 with the condition (7.3): disjoint graphs `x_i` with the degree
lists `D_i` that avoid `F`, and a packing `P` that covers exactly the pairs outside `F` and these
graphs, such that every graph with an index in `T` passes the tests relative to all the others. -/
structure IsGoodData (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) (x : ι → SimpleGraph V)
    (P : Finset (Finset V)) : Prop where
  tuple : Gap.IsTuple F D x
  packing : IsPacking P
  leave : leaveGraph P = Gap.uni F x
  good : ∀ i, T i → PassesTests (meanDeg (D i)) 1 (allBut F x i) (x i)

/-- The set `𝒟'` of Section 7.3. -/
abbrev GoodData (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) : Type :=
  {z : (ι → SimpleGraph V) × Finset (Finset V) // IsGoodData F D T z.1 z.2}

noncomputable instance : Fintype (GoodData F D T) := Fintype.ofFinite _

lemma freeLeave_others {x : ι → SimpleGraph V} {P : Finset (Finset V)} (hx : Gap.IsTuple F D x)
    (h : leaveGraph P = Gap.uni F x) (l : ι) : freeLeave (allBut F x l) P = x l := by
  ext u v
  change (leaveGraph P).Adj u v ∧ ¬(allBut F x l).Adj u v ↔ _
  rw [h, uni_split l]
  have := IsTuple.avoids hx l u v
  tauto

lemma freeDeg_others {x : ι → SimpleGraph V} {P : Finset (Finset V)} (hx : Gap.IsTuple F D x)
    (h : leaveGraph P = Gap.uni F x) (l : ι) (v : V) : freeDeg (allBut F x l) P v = D l v := by
  classical
  have e : StsV4.Local.freeLeave (allBut F x l) P = x l := freeLeave_others hx h l
  rw [← hx.1 l v, Gap.deg, freeDeg, e]

/-- The graphs with an index different from `l`. -/
def res (l : ι) (z : GoodData F D T) : Gap.Tuple F (cut l D) := ⟨cut l z.1.1, IsTuple.cut z.2.tuple l⟩

open Classical in
/-- The number `W^*_l` of completions of the other graphs to data. -/
noncomputable def fibre (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) (l : ι)
    (y : Gap.Tuple F (cut l D)) : ℕ := (univ.filter fun z : GoodData F D T => res l z = y).card

/-- `W^*_l ≤ W_l`: the free leave of the packing, relative to the other graphs, is the graph `T_l`. -/
lemma fibre_le {l : ι} (hl : T l) (y : Gap.Tuple F (cut l D)) :
    fibre F D T l y ≤ Zcount 1 (Gap.uni F y.1) (D l) := by
  classical
  refine card_le_card_of_injOn (fun z => z.1.2) (fun z hz => ?_) fun z hz z' hz' h => ?_
  · have h1 : cut l z.1.1 = y.1 := congrArg Subtype.val (mem_filter.1 hz).2
    obtain ⟨h2, h3, h4, h5⟩ := z.2
    refine mem_calZ.2 ⟨mem_host.2 ⟨h3, ?_, fun v => ?_⟩, ?_⟩
    · rw [h4, ← h1]
      exact fun u v h => (uni_split l).2 (Or.inl h)
    · rw [← h1]; exact freeDeg_others h2 h4 l v
    · rw [← h1]
      change PassesTests (meanDeg (D l)) 1 (allBut F z.1.1 l) (freeLeave (allBut F z.1.1 l) z.1.2)
      rw [freeLeave_others h2 h4 l]; exact h5 l hl
  · have h1 : cut l z.1.1 = cut l z'.1.1 :=
      congrArg Subtype.val ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)
    have h2 : z.1.2 = z'.1.2 := h
    have h3 : z.1.1 l = z'.1.1 l := by
      rw [← freeLeave_others z.2.tuple z.2.leave l, ← freeLeave_others z'.2.tuple z'.2.leave l, h2]
      change freeLeave (Gap.uni F (cut l z.1.1)) _ = freeLeave (Gap.uni F (cut l z'.1.1)) _
      rw [h1]
    exact Subtype.ext (Prod.ext (family_ext l h1 h3) h2)

/-- The event that the other graphs pass the tests with multiplier `1/4` among themselves. -/
def Quarter (F : SimpleGraph V) (D : ι → V → ℕ) (T : ι → Prop) (l : ι) (y : Rest l → SimpleGraph V) : Prop :=
  ∀ i : Rest l, T i.1 → PassesTests (meanDeg (D i.1)) (1 / 4) (allBut F y i) (y i)

/-- `Z_{1/4} ≤ W^*_l` if the other graphs pass the tests with multiplier `1/4` among themselves. -/
lemma le_fibre {l : ι} (y : Gap.Tuple F (cut l D)) (hy : Quarter F D T l y.1)
    (hsc : ∀ i, T i → meanDeg (D l) ^ (7 / 10 : ℝ) ≤ 2 * meanDeg (D i) ^ (7 / 10 : ℝ)) :
    Zcount (1 / 4) (Gap.uni F y.1) (D l) ≤ fibre F D T l y := by
  classical
  refine (card_le_card (t := (univ.filter fun z : GoodData F D T => res l z = y).image
    fun z => z.1.2) fun P hP => ?_).trans card_image_le
  obtain ⟨h1, h2⟩ := mem_calZ.1 hP
  obtain ⟨h3, h4, h5⟩ := mem_host.1 h1
  set G := freeLeave (Gap.uni F y.1) P with hG
  have hx : Gap.IsTuple F D (glue l G y.1) :=
    glue_isTuple l y.2 (fun v => by rw [← h5 v]; rfl) fun u v h => h.2
  have hoth : allBut F (glue l G y.1) l = Gap.uni F y.1 := by rw [allBut, cut_glue]
  have hleave : leaveGraph P = Gap.uni F (glue l G y.1) := by
    ext u v
    rw [uni_split l, hoth, glue_self]
    change _ ↔ _ ∨ ((leaveGraph P).Adj u v ∧ ¬_)
    have := @h4 u v
    tauto
  refine mem_image.2 ⟨⟨(glue l G y.1, P), hx, h3, hleave, fun i hi => ?_⟩,
    mem_filter.2 ⟨mem_univ _, Subtype.ext (cut_glue _ _ _)⟩, rfl⟩
  have hk0 : 0 ≤ meanDeg (D i) ^ (7 / 10 : ℝ) := Real.rpow_nonneg (meanDeg_nonneg _) _
  change PassesTests (meanDeg (D i)) 1 (allBut F (glue l G y.1) i) (glue l G y.1 i)
  by_cases hil : i = l
  · subst hil
    rw [glue_self, hoth]
    exact h2.mono (meanDeg_nonneg _) (by norm_num)
  · have h6 := hy ⟨i, hil⟩ hi
    rw [glue_rest l G y.1 ⟨i, hil⟩]
    have h7 := h6.mono (meanDeg_nonneg _) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    have hav := IsTuple.avoids hx i
    rw [glue_rest l G y.1 ⟨i, hil⟩] at hav
    refine ⟨hav, h7.rect, h7.rows, fun u v => ?_⟩
    have h8 := h6.fixed u v
    have h9 := h2.fixed v u
    have h10 : nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F (glue l G y.1) i) v ⊆
        (nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F y.1 ⟨i, hil⟩) v) ∪ (nbh G v ∩ nbh (Gap.uni F y.1) u) := by
      intro w hw
      obtain ⟨h11, h12⟩ := mem_inter.1 hw
      rw [mem_nbh] at h11 h12
      rcases allBut_adj.1 h12 with h13 | ⟨j, hj, h13⟩
      · exact mem_union_left _ (mem_inter.2 ⟨mem_nbh.2 h11, mem_nbh.2 (allBut_adj.2 (Or.inl h13))⟩)
      · by_cases hjl : j = l
        · subst hjl
          rw [glue_self] at h13
          exact mem_union_right _ (mem_inter.2 ⟨mem_nbh.2 h13, mem_nbh.2 (Or.inr ⟨_, h11⟩)⟩)
        · rw [glue_rest l G y.1 ⟨j, hjl⟩] at h13
          exact mem_union_left _ (mem_inter.2 ⟨mem_nbh.2 h11, mem_nbh.2 (allBut_adj.2
            (Or.inr ⟨⟨j, hjl⟩, fun h => hj (congrArg Subtype.val h), h13⟩))⟩)
    have h11 : ((nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F (glue l G y.1) i) v).card : ℝ) ≤
        (nbh (y.1 ⟨i, hil⟩) u ∩ nbh (allBut F y.1 ⟨i, hil⟩) v).card +
          (nbh G v ∩ nbh (Gap.uni F y.1) u).card := by
      exact_mod_cast (card_le_card h10).trans (card_union_le _ _)
    have h12 := hsc i hi
    linarith

/-- A sum over the data of a function of the graphs different from `T_l`. -/
lemma sum_data (l : ι) (φ : Gap.Tuple F (cut l D) → ℝ) :
    ∑ z : GoodData F D T, φ (res l z) = ∑ y, (fibre F D T l y : ℝ) * φ y := by
  classical
  rw [← sum_fiberwise (univ : Finset (GoodData F D T)) (fun z => res l z) (fun z => φ (res l z))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun z hz => congrArg φ (mem_filter.1 hz).2, sum_const, nsmul_eq_mul]
  rfl

/-- **The density:** under the uniform law on `𝒟'` the graphs different from `T_l` have the density
`g_l = W^*_l / 𝔼 W^*_l`. -/
lemma density (l : ι) (hne : Nonempty (GoodData F D T)) (φ : Gap.Tuple F (cut l D) → ℝ) :
    uExp (fun z : GoodData F D T => φ (res l z)) =
      uExp fun y => (fibre F D T l y : ℝ) / uExp (fun y => (fibre F D T l y : ℝ)) * φ y := by
  have : Nonempty (Gap.Tuple F (cut l D)) := hne.map (res l)
  have h1 := sum_data (T := T) l (fun _ : Gap.Tuple F (cut l D) => (1 : ℝ))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : (0 : ℝ) < Fintype.card (GoodData F D T) := by exact_mod_cast Fintype.card_pos
  have h3 : (0 : ℝ) < Fintype.card (Gap.Tuple F (cut l D)) := by exact_mod_cast Fintype.card_pos
  have h4 := h2.ne'
  have h5 := h3.ne'
  rw [uExp, sum_data, uExp, uExp, ← h1, div_eq_div_iff h4 h5, sum_mul, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  field_simp

end GoodData

/-! ### Lemma 7.5 -/

section Lemma75

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The set `𝒟'` for one free leave and three groups. -/
abbrev GroupData (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) : Type := GoodData F D IsGroup

/-- The product `f_1 f_2 f_3` on the data. -/
def tripleF {F : SimpleGraph V} {D : Option (Fin 3) → V → ℕ} (f : Fin 3 → SimpleGraph V → ℝ)
    (z : GroupData F D) : ℝ := f 0 (z.1.1 (some 0)) * f 1 (z.1.1 (some 1)) * f 2 (z.1.1 (some 2))

/-- The density `g_l` of Section 7.3. -/
noncomputable def dens (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (l : Fin 3)
    (y : Gap.Tuple F (cut (some l) D)) : ℝ :=
  (fibre F D IsGroup (some l) y : ℝ) / uExp fun y => (fibre F D IsGroup (some l) y : ℝ)

lemma dens_nonneg {F : SimpleGraph V} {D : Option (Fin 3) → V → ℕ} (l : Fin 3)
    (y : Gap.Tuple F (cut (some l) D)) : 0 ≤ dens F D l y :=
  div_nonneg (Nat.cast_nonneg _) (uExp_nonneg fun _ => Nat.cast_nonneg _)

end Lemma75

/-- **The density bounds (7.4), (7.5):** for every `l` the density `g_l` satisfies `𝔼 g_l^4 ≤ 1 + ε` and `𝔼 g_l^8 ≤ 4`. -/
theorem group_density {κ c ε : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ), Range κ c k (Fintype.card V) →
      Param c k F D → Nonempty (GroupData F D) → ∀ l : Fin 3,
      uExp (fun y => dens F D l y ^ 4) ≤ 1 + ε ∧ uExp (fun y => dens F D l y ^ 8) ≤ 4 := by
  classical
  have hc' := le_groupConst hc
  have hc1 : 1 ≤ groupConst c := hc.trans hc'
  obtain ⟨N₁, h1⟩ := restricted_moments_small hκ hκ1 hc 4 (show 0 < ε / 32 by positivity)
  obtain ⟨N₂, h2⟩ := smoothing_small hκ hκ1 hc1 (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 : ℝ) / 4 ≤ 1 by norm_num) 1
  obtain ⟨N₃, h3⟩ := random_graph_small hκ hκ1 hc1 (show (0 : ℝ) < 1 / 4 by norm_num) 1
  obtain ⟨N₄, -, h4⟩ := range_small hκ hκ1 hc (3 * c) (4 / (ε / 128) ^ 2 + 64 / ε) one_pos
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro V _ _ hN k F D hR hP hne l
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4⟩ := hN
  obtain ⟨hk3, hk1, -, hsmall, -⟩ := h4 k _ n4 hR
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hcard : Fintype.card (Option (Fin 3)) = 4 := by simp
  have hQ : Fintype.card (Rest (some l)) ≤ 4 := (card_rest_le _).trans hcard.le
  have : Nonempty (Gap.Tuple F (cut (some l) D)) := hne.map (res (some l))
  have hNp : (0 : ℝ) < Fintype.card V := by
    obtain ⟨z⟩ := hne
    have : Nonempty V := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have h5 : Fintype.card V = 0 := Fintype.card_eq_zero
      have h6 := hR.hi
      rw [h5, Nat.cast_zero, Real.zero_rpow hκ.ne', mul_zero] at h6
      linarith
    exact_mod_cast Fintype.card_pos
  have hNi : (4 / (ε / 128) ^ 2 + 64 / ε) * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
    refine le_trans ?_ hsmall
    rw [div_eq_mul_inv]
    gcongr
    exact le_mul_of_one_le_left (by positivity) hk'
  have hi0 : 0 < (Fintype.card V : ℝ)⁻¹ := by positivity
  have hi1 : (Fintype.card V : ℝ)⁻¹ ≤ ε / 64 := by
    have h5 : 64 / ε * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ 4 / (ε / 128) ^ 2 * (Fintype.card V : ℝ)⁻¹ := by positivity
      linarith
    rw [div_mul_eq_mul_div, div_le_one hε] at h5
    linarith
  have hi2 : 4 * (Fintype.card V : ℝ)⁻¹ ≤ (ε / 128) ^ 2 := by
    have h5 : 4 / (ε / 128) ^ 2 * (Fintype.card V : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ 64 / ε * (Fintype.card V : ℝ)⁻¹ := by positivity
      linarith
    rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at h5
  have hm : ∀ j, |meanDeg (D j) - k| ≤ c := fun j => abs_meanDeg_sub_le (by exact_mod_cast hNp) (hP.deg j)
  have hsc : ∀ i, meanDeg (D (some l)) ^ (7 / 10 : ℝ) ≤ 2 * meanDeg (D i) ^ (7 / 10 : ℝ) := fun i =>
    scale_ratio (meanDeg_nonneg _) (meanDeg_nonneg _) (by norm_num) (by norm_num) (by
      linarith [(abs_le.1 (hm (some l))).2, (abs_le.1 (hm i)).1])
  -- the setting for the unions
  have hun : ∀ y : Gap.Tuple F (cut (some l) D), Setting (groupConst c) k (Gap.uni F y.1) (D (some l)) :=
    fun y => ⟨forb_uni hc hQ hk1 hP.forb (fun i => hP.deg i.1) y.2, fun v => (hP.deg _ v).trans hc'⟩
  -- the moments of `W_l`
  have hW := h1 n1 hQ k F (cut (some l) D) (D (some l)) hR hP.forb (fun i => hP.deg i.1)
    (hP.deg (some l)) (by
      obtain ⟨z⟩ := hne
      refine ⟨res (some l) z, ?_⟩
      have h5 : 0 < fibre F D IsGroup (some l) (res (some l) z) :=
        card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      exact (h5.trans_le (fibre_le (by simp [IsGroup]) _)).ne')
  -- the exceptional triples
  have hB : uProb (fun y : Gap.Tuple F (cut (some l) D) => ¬Quarter F D IsGroup (some l) y.1) ≤
      (ε / 128) ^ 2 := by
    have h5 : ∀ i : Rest (some l), uProb (fun y : Gap.Tuple F (cut (some l) D) =>
        ¬PassesTests (meanDeg (D i.1)) (1 / 4) (allBut F y.1 i) (y.1 i)) ≤ (Fintype.card V : ℝ)⁻¹ := by
      intro i
      refine cond_uniform i (fun G H => ¬PassesTests (meanDeg (D i.1)) (1 / 4) H G) hi0.le fun y => ?_
      have h6 := h3 n3 k (Gap.uni F y.1) (cut (some l) D i) (hR.mono hc')
        ⟨forb_uni hc ((card_rest_le _).trans hQ) hk1 hP.forb (fun j => hP.deg j.1.1) y.2,
          fun v => (hP.deg _ v).trans hc'⟩
      rw [pow_one] at h6
      exact h6
    refine (uProb_mono (Q := fun y : Gap.Tuple F (cut (some l) D) => ∃ i : Rest (some l),
      ¬PassesTests (meanDeg (D i.1)) (1 / 4) (allBut F y.1 i) (y.1 i)) fun y hy => ?_).trans
        ((uProb_exists_le _ h5).trans ?_)
    · unfold Quarter at hy
      push Not at hy
      obtain ⟨i, -, hi⟩ := hy
      exact ⟨i, hi⟩
    · refine le_trans ?_ hi2
      gcongr
      exact_mod_cast hQ
  have hmain := density_bounds hε hε1 hW
    (W' := fun y => (fibre F D IsGroup (some l) y : ℝ)) (fun y => Nat.cast_nonneg _)
    (fun y => Nat.cast_le.2 (fibre_le (by simp [IsGroup]) y)) _ (fun y hy => ?_) hB
  · exact hmain.2.2
  · rw [not_not] at hy
    refine le_trans ?_ (Nat.cast_le.2 (le_fibre y hy fun i _ => hsc i))
    have h5 := h2 n2 k (Gap.uni F y.1) (D (some l)) (hR.mono hc') (hun y)
    rw [pow_one] at h5
    have h6 : (Fintype.card V : ℝ)⁻¹ * (Zcount 1 (Gap.uni F y.1) (D (some l)) : ℝ) ≤
        ε / 64 * Zcount 1 (Gap.uni F y.1) (D (some l)) := by gcongr
    linarith

section Transfer711

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
  {D : Option (Fin 3) → V → ℕ} {f : Fin 3 → SimpleGraph V → ℝ}

/-- The mean of a function of the graphs different from `T_l`. -/
lemma uExp_group (l : Fin 3) (hne : Nonempty (GroupData F D))
    (φ : Gap.Tuple F (cut (some l) D) → ℝ) :
    uExp (fun z : GroupData F D => φ (res (some l) z)) = uExp fun y => dens F D l y * φ y :=
  density (some l) hne φ

lemma pairF_res (l : Fin 3) (z : GroupData F D) : pairF f l (res (some l) z).1 =
    f (l + 1) (z.1.1 (some (l + 1))) * f (l + 2) (z.1.1 (some (l + 2))) := rfl

/-- The three products in cyclic order. -/
lemma pairF_values (z : GroupData F D) :
    pairF f 2 (res (some 2) z).1 = f 0 (z.1.1 (some 0)) * f 1 (z.1.1 (some 1)) ∧
    pairF f 0 (res (some 0) z).1 = f 1 (z.1.1 (some 1)) * f 2 (z.1.1 (some 2)) ∧
    pairF f 1 (res (some 1) z).1 = f 2 (z.1.1 (some 2)) * f 0 (z.1.1 (some 0)) := ⟨rfl, rfl, rfl⟩

lemma pairF_nonneg (hf : ∀ i G, 0 ≤ f i G) (l : Fin 3) (y : Rest (some l) → SimpleGraph V) :
    0 ≤ pairF f l y := mul_nonneg (hf _ _) (hf _ _)

lemma tripleF_nonneg (hf : ∀ i G, 0 ≤ f i G) (z : GroupData F D) : 0 ≤ tripleF f z :=
  mul_nonneg (mul_nonneg (hf _ _) (hf _ _)) (hf _ _)

/-- The Hölder step (7.6), for an event `E` determined by the free leave. -/
lemma triple_upper (hne : Nonempty (GroupData F D)) (hf : ∀ i G, 0 ≤ f i G)
    (E : SimpleGraph V → Prop) [DecidablePred E] {B : ℝ}
    (h : ∀ l : Fin 3, uExp (fun y : Gap.Tuple F (cut (some l) D) =>
      if E (y.1 (freeIdx l)) then dens F D l y * pw (pairF f l y.1) else 0) ≤ B) :
    uExp (fun z : GroupData F D => if E (z.1.1 none) then tripleF f z else 0) ≤ B := by
  have h1 : ∀ l : Fin 3, uExp (fun z : GroupData F D =>
      if E (z.1.1 none) then pw (pairF f l (res (some l) z).1) else 0) ≤ B := by
    intro l
    have h2 := uExp_group l hne fun y =>
      if E (y.1 (freeIdx l)) then pw (pairF f l y.1) else 0
    simp only [mul_ite, mul_zero] at h2
    exact (le_of_eq h2).trans (h l)
  have h3 := Prob.Finite.mono
    (f := fun z : GroupData F D => 3 * if E (z.1.1 none) then tripleF f z else 0)
    (g := fun z => ((if E (z.1.1 none) then pw (pairF f 2 (res (some 2) z).1) else 0) +
      if E (z.1.1 none) then pw (pairF f 0 (res (some 0) z).1) else 0) +
        if E (z.1.1 none) then pw (pairF f 1 (res (some 1) z).1) else 0) fun z => by
      split_ifs
      · obtain ⟨e1, e2, e3⟩ := pairF_values (f := f) z
        rw [e1, e2, e3]
        exact amgm_pw (hf _ _) (hf _ _) (hf _ _)
      · norm_num
  rw [uExp_mul, uExp_add, uExp_add] at h3
  linarith [h1 0, h1 1, h1 2]

end Transfer711

/-- **Lemma 7.5 (i).** Let `0 < κ < 1/100` and `k ≍ N^κ`. If the moments of Proposition 6.5 hold with a
small error `δ` and good data exist, then `|𝔼_{𝒟'}[f_1 f_2 f_3] - 1| ≤ ε` for `N ≥ N₀`. -/
theorem coloured_mean {κ c ε : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (f : Fin 3 → SimpleGraph V → ℝ),
      Range κ c k (Fintype.card V) → Param c k F D → (∀ i G, 0 ≤ f i G) → PairMoments F D f δ →
      Nonempty (GroupData F D) → |uExp (fun z : GroupData F D => tripleF f z) - 1| ≤ ε := by
  classical
  set t := min 1 (ε / 9) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : 9 * t ≤ ε := by linarith [min_le_right 1 (ε / 9)]
  obtain ⟨N₀, h⟩ := group_density hκ hκ1 hc (show 0 < t ^ 2 by positivity) (pow_le_one₀ ht0.le ht1)
  refine ⟨t ^ 2, N₀, by positivity, ?_⟩
  intro V _ _ hN k F D f hR hP hf hm hne
  have hden := h hN k F D hR hP hne
  have hY : ∀ l, Nonempty (Gap.Tuple F (cut (some l) D)) := fun l => hne.map (res (some l))
  have hup : uExp (fun z : GroupData F D => tripleF f z) ≤ 1 + t ^ 2 := by
    have h1 := triple_upper (D := D) (f := f) hne hf (fun _ => True) (B := 1 + t ^ 2)
      fun l => ?_
    · simpa using h1
    · simp only [ite_true]
      refine (Prob.Finite.mono fun y => young_pw (dens F D l y) (pairF_nonneg hf l y.1)).trans ?_
      rw [uExp_add, uExp_mul, uExp_mul]
      linarith [(hden l).1, (abs_le.1 (hm.second l)).2]
  have hlow : 1 - uExp (fun z : GroupData F D => tripleF f z) ≤ 9 * t := by
    have h1 : ∀ l : Fin 3, uExp (fun z : GroupData F D =>
        |pairF f l (res (some l) z).1 - 1|) ≤ 3 * t := by
      intro l
      have := hY l
      rw [uExp_group l hne fun y => |pairF f l y.1 - 1|]
      exact loss_bound ht0 ht1 (hden l).1 (hm.first l) (hm.second l)
    have h2 := Prob.Finite.mono (f := fun z : GroupData F D => 1 - tripleF f z)
      (g := fun z => (|pairF f 2 (res (some 2) z).1 - 1| + |pairF f 0 (res (some 0) z).1 - 1|) +
        |pairF f 1 (res (some 1) z).1 - 1|) fun z => by
      obtain ⟨e1, e2, e3⟩ := pairF_values (f := f) z
      rw [e1, e2, e3]
      exact lower_cycle (hf _ _) (hf _ _) (hf _ _)
    rw [uExp_sub, uExp_add, uExp_add, Prob.Finite.constant] at h2
    linarith [h1 0, h1 1, h1 2]
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma 7.5 (ii).** Let `ℰ_0` be an event that is determined by the free leave `A'`. If its
probability is at most `N^{-8(K+1)}` for a uniform graph with the degrees `d'` that avoids `H`, for all
`H ⊇ F` of maximum degree `O(k)`, then `𝔼_{𝒟'}[1_{ℰ_0} f_1 f_2 f_3] ≤ N^{-K}`. The moments of
Proposition 6.5 are only needed up to a constant. -/
theorem coloured_event {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : Option (Fin 3) → V → ℕ) (f : Fin 3 → SimpleGraph V → ℝ),
      Range κ c k (Fintype.card V) → Param c k F D → (∀ i G, 0 ≤ f i G) → PairMoments F D f 1 →
      Nonempty (GroupData F D) → ∀ (E : SimpleGraph V → Prop) [DecidablePred E],
      (∀ H : SimpleGraph V, F ≤ H → (∀ v, (forbDeg H v : ℝ) ≤ groupConst c * k) →
        uProb (fun A : GraphState H (D none) => E A.1) ≤ ((Fintype.card V : ℝ) ^ (8 * (K + 1)))⁻¹) →
      uExp (fun z : GroupData F D => if E (z.1.1 none) then tripleF f z else 0) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ := by
  classical
  obtain ⟨N₀, h⟩ := group_density hκ hκ1 hc one_pos le_rfl
  obtain ⟨N₁, -, h1⟩ := range_small hκ hκ1 hc 1 1 one_pos
  refine ⟨max N₀ (max N₁ 7), ?_⟩
  intro V _ _ hN k F D f hR hP hf hm hne E _ hE
  simp only [max_le_iff] at hN
  obtain ⟨n0, n1, n2⟩ := hN
  obtain ⟨-, hk1, -, -, -⟩ := h1 k _ n1 hR
  have hden := h n0 k F D hR hP hne
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have hN7 : (7 : ℝ) ≤ N := by rw [hNd]; exact_mod_cast n2
  have hN0 : 0 < N := by linarith
  set t := (N ^ (K + 1))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  refine triple_upper hne hf E fun l => ?_
  have hYl : Nonempty (Gap.Tuple F (cut (some l) D)) := hne.map (res (some l))
  have hp : uProb (fun y : Gap.Tuple F (cut (some l) D) => E (y.1 (freeIdx l))) ≤ t ^ 8 := by
    have e : t ^ 8 = (N ^ (8 * (K + 1)))⁻¹ := by rw [ht, inv_pow, ← pow_mul, mul_comm]
    rw [e]
    refine cond_uniform (freeIdx l : Rest (some l)) (fun G _ => E G) (by positivity) fun y => ?_
    refine hE _ (fun u v huv => Or.inl huv) ?_
    exact forb_uni hc ((card_rest_le _).trans ((card_rest_le _).trans (by simp))) hk1 hP.forb
      (fun j => hP.deg j.1.1) y.2
  have h2 : ∀ y : Gap.Tuple F (cut (some l) D),
      (if E (y.1 (freeIdx l)) then dens F D l y * pw (pairF f l y.1) else 0) ≤
        t * (dens F D l y ^ 8 + pairF f l y.1 ^ 2) +
          1 / t ^ 7 * if E (y.1 (freeIdx l)) then (1 : ℝ) else 0 := by
    intro y
    split_ifs
    · rw [mul_one]; exact young_scaled (pairF_nonneg hf l y.1) ht0
    · rw [mul_zero, add_zero]; positivity
  refine (Prob.Finite.mono h2).trans ?_
  rw [uExp_add, uExp_mul, uExp_add, uExp_mul, ← uProb_eq]
  have h3 : 1 / t ^ 7 * uProb (fun y : Gap.Tuple F (cut (some l) D) => E (y.1 (freeIdx l))) ≤ t := by
    calc _ ≤ 1 / t ^ 7 * t ^ 8 := by gcongr
      _ = t := by field_simp
  have h4 : t * (uExp (fun y => dens F D l y ^ 8) +
      uExp fun y : Gap.Tuple F (cut (some l) D) => pairF f l y.1 ^ 2) ≤ t * 6 := by
    gcongr
    linarith [(hden l).2, (abs_le.1 (hm.second l)).2]
  have h5 : 7 * t ≤ (N ^ K)⁻¹ := by
    rw [ht, pow_succ, mul_inv, ← mul_assoc, mul_comm (7 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one hN0]; exact hN7
  linarith

end TdHost.AllTests

end
