module

public import TdHost.LocalLaw.Bounds

/-!
# Exact increments of the forbidden-graph correction

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


def overlap (F : SimpleGraph V) (S : Prescription V) (i j : V) : ℝ :=
  ((nb (S.pairs ∪ edges F) i ∩ nb (S.pairs ∪ edges F) j).card : ℝ) -
    (nb S.pairs i ∩ nb S.pairs j).card

lemma pair_change (hij : i ≠ j) (he : s(i,j) ∉ S.pairs) (hf : ¬F.Adj i j) :
    correction F (S ∪ pair s(i,j)) = correction F S + TdHost.forbDeg F i +
      TdHost.forbDeg F j - meanForbDeg F - overlap F S i j := by
  have hef : s(i, j) ∉ S.free := fun h => he (mem_pairs.2 (Or.inl h))
  have h1 : (S ∪ pair s(i,j)).size = S.size + 1 := by
    simp [size,hef,add_assoc]
  have h3 : ∀ v, (S ∪ pair s(i, j)).fdeg v =
      S.fdeg v + ((if v = i then 1 else 0) + if v = j then 1 else 0) := by
    intro v
    rw [fdeg_union (by simpa using hef)]
    congr 1
    simp only [fdeg, free_pair, filter_singleton, Sym2.mem_iff]
    by_cases hvi : v = i
    · simp [hvi, hij]
    · by_cases hvj : v = j
      · subst hvj; simp [hij.symm]
      · simp [hvi, hvj]
  have h4 : ∀ v, (S ∪ pair s(i, j)).gdeg v =
      S.gdeg v + ((if v = i then 1 else 0) + if v = j then 1 else 0) := by
    intro v
    rw [gdeg, pairs_union_pair, filter_insert]
    by_cases hv : v ∈ s(i, j)
    · simp only [hv, ite_true]
      rw [card_insert_of_notMem fun h => he (mem_filter.1 h).1]
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · simp [gdeg, hij]
      · simp [gdeg, hij.symm]
    · simp only [hv, ite_false]
      rw [Sym2.mem_iff, not_or] at hv
      simp [gdeg,hv.1,hv.2]

  have hu : s(i,j) ∉ S.pairs ∪ edges F := by simp [he,hf]
  rw [correction,correction,h1,triangles_eq,triangles_eq,pairs_union_pair,insert_union,
    tri_insert hij hu,tri_insert hij he,overlap]
  simp only [h3,h4]
  push_cast
  simp only [mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

lemma tri_three {E : Finset (Sym2 V)} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hp : s(i,j) ∉ E) (hi : s(i,l) ∉ E) (hj : s(j,l) ∉ E) :
    tri (insert s(j,l) (insert s(i,l) (insert s(i,j) E))) = tri E +
      (nb E i ∩ nb E j).card + (nb E i ∩ nb E l).card + (nb E j ∩ nb E l).card + 1 := by
  have hi' : s(i,l) ∉ insert s(i,j) E := by simp [hi,hjl.symm,hij]
  have hj' : s(j,l) ∉ insert s(i,l) (insert s(i,j) E) := by
    simp [hj,hij.symm,hil.symm]
  have hi2 : s(l,i) ∉ E := by rwa [Sym2.eq_swap]
  have hj2 : s(l,j) ∉ E := by rwa [Sym2.eq_swap]
  have h1 : nb (insert s(i,j) E) i ∩ nb (insert s(i,j) E) l = nb E i ∩ nb E l := by
    ext v
    simp only [mem_inter,mem_nb,mem_insert,Sym2.eq_iff]
    grind
  have h2 : nb (insert s(i,l) (insert s(i,j) E)) j ∩ nb (insert s(i,l) (insert s(i,j) E)) l =
      insert i (nb E j ∩ nb E l) := by
    ext v
    simp only [mem_inter,mem_nb,mem_insert,Sym2.eq_iff]
    grind
  rw [tri_insert hjl hj',tri_insert hil hi',tri_insert hij hp,h1,h2,
    card_insert_of_notMem (by simp [mem_nb,hi2])]
  omega

lemma block_pairs (S : Prescription V) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (S ∪ block {i,j,l}).pairs = insert s(j,l) (insert s(i,l) (insert s(i,j) S.pairs)) := by
  have h : (block {i,j,l}).pairs = {s(i,j),s(i,l),s(j,l)} := by
    rw [← pairsOf_triple hij hil hjl]
    ext z; simp [mem_pairs,blockPairs]
  rw [pairs_union,h]
  ext z
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

lemma not_block (hp : s(i,j) ∉ S.pairs) (hij : i ≠ j) (l : V) : {i,j,l} ∉ S.blocks :=
  fun h => hp (mem_pairs.2 (Or.inr (mem_blockPairs.2 ⟨by simp [hij],_,h,by simp,by simp⟩)))

lemma block_change (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hp : s(i,j) ∉ S.pairs) (hi : s(i,l) ∉ S.pairs) (hj : s(j,l) ∉ S.pairs)
    (f : ¬F.Adj i j) (fi : ¬F.Adj i l) (fj : ¬F.Adj j l) :
    correction F (S ∪ block {i,j,l}) = correction F S + TdHost.forbDeg F i +
      TdHost.forbDeg F j + TdHost.forbDeg F l - meanForbDeg F -
      overlap F S i j - overlap F S i l - overlap F S j l := by
  have e2 : s(i,l) ∉ insert s(i,j) S.pairs := by simp [hi,hjl.symm,hij]
  have e3 : s(j,l) ∉ insert s(i,l) (insert s(i,j) S.pairs) := by
    simp [hj,hij.symm,hil.symm]
  have h1 : (S ∪ block {i,j,l}).size = S.size + 1 := by
    simp [size,not_block hp hij l]; omega
  have h4 : ∀ v, (S ∪ block {i, j, l}).gdeg v =
      S.gdeg v + 2 * ((if v = i then 1 else 0) + (if v = j then 1 else 0) + if v = l then 1 else 0) := by
    intro v
    rw [gdeg,block_pairs S hij hil hjl,card_filter,sum_insert e3,sum_insert e2,sum_insert hp,
      ← card_filter,IsPath.ite_mem_pair hjl,IsPath.ite_mem_pair hil,IsPath.ite_mem_pair hij]
    rw [gdeg]; ring
  have h5 : ∀ v, (S ∪ block {i,j,l}).fdeg v = S.fdeg v := by simp [fdeg]
  rw [correction,correction,h1,triangles_eq,triangles_eq,block_pairs S hij hil hjl,
    insert_union,insert_union,insert_union,tri_three hij hil hjl (E := S.pairs ∪ edges F)
      (by simp [hp,f]) (by simp [hi,fi]) (by simp [hj,fj]),tri_three hij hil hjl hp hi hj]
  simp only [h4,h5,overlap]
  push_cast
  simp only [mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  ring

lemma sum_inter_nb (U : Finset V) (E : Finset (Sym2 V)) :
    ∑ j, (U ∩ nb E j).card = ∑ v ∈ U, (nb E v).card := by
  simp only [inter_comm U,nb,filter_inter,univ_inter,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => by rw [Sym2.eq_swap]

lemma extra_nb (hs : Compatible F S) (i : V) :
    (nb (S.pairs ∪ edges F) i).card = (nb S.pairs i).card + TdHost.forbDeg F i := by
  rw [nb_union,card_union_of_disjoint,nb_card]
  exact disjoint_left.2 fun v hv hv' => hs.avoids i v (mem_nb.1 hv) (mem_edges.1 (mem_nb.1 hv'))

lemma overlap_nonneg (F : SimpleGraph V) (S : Prescription V) (i j : V) :
    0 ≤ overlap F S i j := by
  rw [overlap,sub_nonneg, Nat.cast_le,nb_union,nb_union]
  exact card_le_card (inter_subset_inter subset_union_left subset_union_left)

lemma sum_overlap (hs : Compatible F S) (i : V) :
    ∑ j, |overlap F S i j| ≤ (2 * S.pairs.card + (maxForbDeg F : ℝ)) * maxForbDeg F := by
  simp_rw [abs_of_nonneg (overlap_nonneg F S i _),overlap]
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,sum_inter_nb,sum_inter_nb]
  have h1 : Disjoint (nb S.pairs i) (nb (edges F) i) :=
    disjoint_left.2 fun v hv hv' => hs.avoids i v (mem_nb.1 hv) (mem_edges.1 (mem_nb.1 hv'))
  rw [nb_union S.pairs (edges F) i,sum_union h1]
  simp_rw [extra_nb hs,sum_add_distrib]
  have h2 : ∀ U : Finset V, ∑ v ∈ U, TdHost.forbDeg F v ≤ U.card * maxForbDeg F :=
    fun U => by simpa using sum_le_sum (s := U) (fun v _ => forbDeg_le_max F v)
  have h3 : ∑ v ∈ nb (edges F) i, (nb S.pairs v).card ≤ (nb (edges F) i).card * S.pairs.card :=
    by simpa using sum_le_sum (s := nb (edges F) i) (fun v _ => nb_le S.pairs v)
  have h4 := (nb_card F i).le.trans (forbDeg_le_max F i)
  have h5 := (h2 _).trans (Nat.mul_le_mul_right _ (nb_le S.pairs i))
  have h6 := h3.trans (Nat.mul_le_mul_right _ h4)
  have h7 := (h2 _).trans (Nat.mul_le_mul_right _ h4)
  push_cast
  have hh : (∑ v ∈ nb S.pairs i, (TdHost.forbDeg F v : ℝ)) +
      (∑ v ∈ nb (edges F) i, ((nb S.pairs v).card : ℝ)) + ∑ v ∈ nb (edges F) i, (TdHost.forbDeg F v : ℝ)
      ≤ S.pairs.card * (maxForbDeg F : ℝ) + maxForbDeg F * (S.pairs.card : ℝ) +
        maxForbDeg F * (maxForbDeg F : ℝ) := by
    exact_mod_cast Nat.add_le_add (Nat.add_le_add h5 h6) h7
  linarith

end TdHost.LocalLaw
end
end
