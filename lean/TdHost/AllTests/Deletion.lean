module

public import TdHost.AllTests.Base
public import StsV4.Host.DeletionBridge
public import StsV4.Host.Law

/-!
# Lemma 7.3. Deleting three groups of points, for an arbitrary forbidden graph

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

The construction of `StsV4.Host.Deletion` without a condition on the degrees at the deleted points.

* `Admissible`: the conditions (a) and (b) of Section 7.2, and nothing else.
* `Valid`: the conditions on the pattern alone. The set `A_r` has `d_r` points, for the prescribed list `d`.
* `existsUnique_pattern`, `admissible_iff_valid`, `mem_of_isData`, `deletionEquiv`: the bijection for a set `R`.
* `bijection`: **Lemma 7.3** for sequences of `3 k` points.

The data `IsData`, the patterns `HPattern`, the supports `supp` (the sets `U_r`) and the direction
`isData_of_mem` are those of `StsV4`; they contain no condition on degrees.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost.AllTests

open Finset StsV4 StsV4.Local
open StsV4.Host hiding Admissible Valid mem_of_isData deletionEquiv existsUnique_pattern admissible_iff_valid

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Admissible pairs and patterns -/

section Patterns

variable {R : Finset V}

/-- **Admissible pairs** `(P, R)`. (a) Every pair in `R` is covered by a block whose third point is outside `R`.
(b) The sets `F_r`, `A_r` (`r ∈ R`) and `{t_{rs}}` are pairwise disjoint subsets of the complement of `R`, and the
points `t_{rs}` for different pairs are different. No condition is imposed on the degrees at the points of `R`. -/
structure Admissible (F : SimpleGraph V) (P : Finset (Finset V)) (R : Finset V) : Prop where
  third : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∃ t, t ∉ R ∧ ({r, s, t} : Finset V) ∈ P
  forb_out : ∀ r ∈ R, ∀ v, F.Adj r v → v ∉ R
  free_out : ∀ r ∈ R, ∀ v, (freeLeave F P).Adj r v → v ∉ R
  forb_forb : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ v, F.Adj r v → ¬F.Adj s v
  free_free : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ v, (freeLeave F P).Adj r v → ¬(freeLeave F P).Adj s v
  forb_free : ∀ r ∈ R, ∀ s ∈ R, ∀ v, F.Adj r v → ¬(freeLeave F P).Adj s v
  forb_third : ∀ r ∈ R, ∀ s ∈ R, ∀ t ∈ R, s ≠ t → ∀ v, ({s, t, v} : Finset V) ∈ P → ¬F.Adj r v
  free_third : ∀ r ∈ R, ∀ s ∈ R, ∀ t ∈ R, s ≠ t → ∀ v, ({s, t, v} : Finset V) ∈ P →
    ¬(freeLeave F P).Adj r v
  third_third : ∀ r ∈ R, ∀ s ∈ R, ∀ r' ∈ R, ∀ s' ∈ R, r ≠ s → r' ≠ s' → ∀ v,
    ({r, s, v} : Finset V) ∈ P → ({r', s', v} : Finset V) ∈ P → ({r, s} : Finset V) = {r', s'}

/-- The conditions of admissibility that concern the pattern alone, for the prescribed degree list `d`. -/
structure Valid (F : SimpleGraph V) (d : V → ℕ) (p : HPattern R) : Prop where
  card_nb : ∀ r : R, (p.nb r).card = d r
  forb_out : ∀ r s : R, ¬F.Adj r s
  forb_forb : ∀ r s : R, r ≠ s → ∀ v : Outside R, F.Adj r v → ¬F.Adj s v
  nb_nb : ∀ r s : R, r ≠ s → ∀ v, v ∈ p.nb r → v ∉ p.nb s
  forb_nb : ∀ (r s : R) (v : Outside R), F.Adj r v → v ∉ p.nb s
  forb_third : ∀ (r : R) e, ¬F.Adj r (p.τ e)
  nb_third : ∀ (r : R) e, p.τ e ∉ p.nb r

variable {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} {p : HPattern R}

/-- For a packing with the pattern `p`, admissibility is a property of the pattern. -/
theorem admissible_iff_valid (hP : P ∈ host F d) (hp : HasPattern F P p) :
    Admissible F P R ↔ Valid F d p := by
  obtain ⟨h1, h2, h3⟩ := mem_host.1 hP
  have hfree : ∀ (r : R) (v : Outside R), (freeLeave F P).Adj r v ↔ v ∈ p.nb r := fun r v => by
    rw [hp.free]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩
  constructor
  · intro H
    refine ⟨fun r => by rw [← hp.card_nb, h3], fun r s h => H.forb_out r r.2 s h s.2,
      fun r s hrs v => H.forb_forb r r.2 s s.2 (fun h => hrs (Subtype.ext h)) v, fun r s hrs v h => ?_,
      fun r s v h => ?_, fun r e => ?_, fun r e => ?_⟩
    · rw [← hfree] at h ⊢
      exact H.free_free r r.2 s s.2 (fun h => hrs (Subtype.ext h)) v h
    · rw [← hfree]; exact H.forb_free r r.2 s s.2 v h
    · obtain ⟨s, t, hs, ht, hst, rfl⟩ := exists_mk e
      exact H.forb_third r r.2 s hs t ht hst _ (by rw [← patternBlock_mk]; exact hp.real _)
    · obtain ⟨s, t, hs, ht, hst, rfl⟩ := exists_mk e
      rw [← hfree]
      exact H.free_third r r.2 s hs t ht hst _ (by rw [← patternBlock_mk]; exact hp.real _)
  · intro H
    have hout : ∀ r ∈ R, ∀ v, F.Adj r v → v ∉ R := fun r hr v h hv => H.forb_out ⟨r, hr⟩ ⟨v, hv⟩ h
    refine ⟨fun r hr s hs hrs => ?_, hout,
      fun r hr v h => ((hp.free ⟨r, hr⟩ v).1 h).1, fun r hr s hs hrs v h => ?_, fun r hr s hs hrs v h h' => ?_,
      fun r hr s hs v h h' => ?_, fun r hr s hs t ht hst v hv => ?_, fun r hr s hs t ht hst v hv => ?_,
      fun r hr s hs r' hr' s' hs' hrs hrs' v hv hv' => ?_⟩
    · exact ⟨p.τ (mkPair hr hs hrs), (p.τ _).2, by rw [← patternBlock_mk]; exact hp.real _⟩
    · exact H.forb_forb ⟨r, hr⟩ ⟨s, hs⟩ (fun h => hrs (congrArg Subtype.val h)) ⟨v, hout r hr v h⟩ h
    · obtain ⟨hv, h1⟩ := (hp.free ⟨r, hr⟩ v).1 h
      obtain ⟨hv', h2⟩ := (hp.free ⟨s, hs⟩ v).1 h'
      exact H.nb_nb ⟨r, hr⟩ ⟨s, hs⟩ (fun h => hrs (congrArg Subtype.val h)) _ h1 h2
    · obtain ⟨hv, h2⟩ := (hp.free ⟨s, hs⟩ v).1 h'
      exact H.forb_nb ⟨r, hr⟩ ⟨s, hs⟩ ⟨v, hv⟩ h h2
    · rw [hp.third_eq h1 hs ht hst hv]; exact H.forb_third ⟨r, hr⟩ _
    · rw [hp.third_eq h1 hs ht hst hv]
      intro h
      exact H.nb_third ⟨r, hr⟩ _ ((hfree ⟨r, hr⟩ _).1 h)
    · have e1 := hp.third_eq h1 hr hs hrs hv
      have e2 := hp.third_eq h1 hr' hs' hrs' hv'
      have e3 := p.τ.injective (Subtype.ext (e1.symm.trans e2))
      exact congrArg Subtype.val e3

/-- Every admissible pair has exactly one pattern. -/
theorem existsUnique_pattern (hP : P ∈ host F d) (H : Admissible F P R) :
    ∃! p : HPattern R, HasPattern F P p := by
  classical
  obtain ⟨h1, h2, h3⟩ := mem_host.1 hP
  have ht : ∀ e : R.powersetCard 2, ∃ t : Outside R, insert (t : V) (e : Finset V) ∈ P := by
    intro e
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := exists_mk e
    obtain ⟨t, ht, hb⟩ := H.third r hr s hs hrs
    refine ⟨⟨t, ht⟩, ?_⟩
    convert hb using 1
    ext x; simp only [mkPair, mem_insert, mem_singleton]; tauto
  choose t ht using ht
  have hinj : Function.Injective t := by
    intro e e' h
    have hb := ht e
    have hb' := ht e'
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := exists_mk e
    obtain ⟨r', s', hr', hs', hrs', rfl⟩ := exists_mk e'
    rw [← h] at hb'
    refine Subtype.ext (H.third_third r hr s hs r' hr' s' hs' hrs hrs' (t (mkPair hr hs hrs)) ?_ ?_)
    · convert hb using 1
      ext x; simp only [mkPair, mem_insert, mem_singleton]; tauto
    · convert hb' using 1
      ext x; simp only [mkPair, mem_insert, mem_singleton]; tauto
  let p : HPattern R := ⟨⟨t, hinj⟩, fun r => univ.filter fun v => (freeLeave F P).Adj r v⟩
  have hp : HasPattern F P p := by
    refine ⟨ht, fun r v => ⟨fun h => ⟨H.free_out r r.2 v h, by simpa [p] using h⟩, ?_⟩⟩
    rintro ⟨hv, h⟩
    simpa [p] using h
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have e1 : p'.τ = p.τ := by
    ext e
    obtain ⟨r, s, hr, hs, hrs, rfl⟩ := exists_mk e
    have hb := hp.real (mkPair hr hs hrs)
    rw [patternBlock_mk] at hb
    exact (hp'.third_eq h1 hr hs hrs hb).symm
  have e2 : p'.nb = p.nb := by
    funext r
    ext v
    have a1 := hp'.free r v
    have a2 := hp.free r v
    constructor
    · intro h; exact (a2.1 (a1.2 ⟨v.2, h⟩)).2
    · intro h; exact (a1.1 (a2.2 ⟨v.2, h⟩)).2
  cases p'; cases hp0 : p
  rw [hp0] at e1 e2
  simp only at e1 e2
  rw [e1, e2]

end Patterns

/-! ### Coloured data -/

section Data

variable {R : Finset V} {F : SimpleGraph V} {d : V → ℕ} {p : HPattern R} {g : R → Fin 3}
  {A : SimpleGraph (Outside R)} {T : Fin 3 → SimpleGraph (Outside R)}
  {Q : Finset (Finset (Outside R))} {M : R → SimpleGraph (Outside R)}

/-- **Putting coloured data together** gives a packing in `Ω(F, d)` with the pattern `p`. -/
theorem mem_of_isData (hv : Valid F d p) (H : IsData F d p g A T Q M) :
    assemble p.τ Q M ∈ host F d ∧ HasPattern F (assemble p.τ Q M) p ∧
      ∀ u v : Outside R, A.Adj u v ↔ (freeLeave F (assemble p.τ Q M)).Adj u v := by
  classical
  set P := assemble p.τ Q M with hP
  have hreal : Realizes p.τ P := assemble_realizes _ _ _
  have hMT : ∀ r u v, (M r).Adj u v → (T (g r)).Adj u v := fun r u v h =>
    (H.col_union _ u v).2 ⟨r, rfl, h⟩
  have hMdisj : ∀ r r' u v, (M r).Adj u v → (M r').Adj u v → r = r' := by
    intro r r' u v h h'
    by_cases hg : g r = g r'
    · exact H.col_disj r r' u v hg h h'
    · exact absurd (hMT r' u v h') (H.disj_TT _ _ u v hg (hMT r u v h))
  -- the blocks through a pair with one point in `R`
  have mixed : ∀ (r : R) (v : Outside R) b, b ∈ P → (r : V) ∈ b → (v : V) ∈ b →
      (∃ e, (r : V) ∈ e.1 ∧ p.τ e = v ∧ patternBlock p.τ e = b) ∨
        ∃ w, (M r).Adj v w ∧ ({(r : V), (v : V), (w : V)} : Finset V) = b := by
    intro r v b hb hr hv'
    rcases mem_assemble.1 hb with ⟨q, -, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · exact absurd hr (reserve_notMem_map r q)
    · exact Or.inl ⟨e, (mem_patternBlock_reserve r.2).1 hr, (mem_patternBlock_outside.1 hv').symm, rfl⟩
    · rw [reserve_mem_link] at hr
      rw [outside_mem_link] at hv'
      subst hr
      rcases hv' with rfl | rfl
      · exact Or.inr ⟨w', hadj, rfl⟩
      · exact Or.inr ⟨v', hadj.symm, link_comm _ _ _⟩
  -- the blocks through a pair outside `R`
  have outer : ∀ (u v : Outside R) b, u ≠ v → b ∈ P → (u : V) ∈ b → (v : V) ∈ b →
      (∃ q ∈ Q, u ∈ q ∧ v ∈ q ∧ q.map (inc R) = b) ∨
        ∃ r, (M r).Adj u v ∧ ({(r : V), (u : V), (v : V)} : Finset V) = b := by
    intro u v b huv hb hu hv'
    rcases mem_assemble.1 hb with ⟨q, hq, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v', w', hadj, rfl⟩
    · exact Or.inl ⟨q, hq, outside_mem_map.1 hu, outside_mem_map.1 hv', rfl⟩
    · rw [mem_patternBlock_outside] at hu hv'
      exact absurd (hu.trans hv'.symm) huv
    · rw [outside_mem_link] at hu hv'
      rcases hu with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inr ⟨r', hadj, rfl⟩
      · exact Or.inr ⟨r', hadj.symm, link_comm _ _ _⟩
      · exact absurd rfl huv
  -- the blocks through a pair in `R`
  have inner : ∀ {r s : V} (hr : r ∈ R) (hs : s ∈ R) (hrs : r ≠ s) b, b ∈ P → r ∈ b → s ∈ b →
      b = patternBlock p.τ (mkPair hr hs hrs) := by
    intro r s hr hs hrs b hb hrb hsb
    rcases mem_assemble.1 hb with ⟨q, -, rfl⟩ | ⟨e, rfl⟩ | ⟨r', v, w, -, rfl⟩
    · exact absurd hrb (reserve_notMem_map ⟨r, hr⟩ q)
    · rw [mem_patternBlock_reserve hr] at hrb
      rw [mem_patternBlock_reserve hs] at hsb
      rw [eq_mkPair hr hs hrs hrb hsb]
    · have e1 := (reserve_mem_link (r := ⟨r, hr⟩) (s := r') (v := v) (w := w)).1 hrb
      have e2 := (reserve_mem_link (r := ⟨s, hs⟩) (s := r') (v := v) (w := w)).1 hsb
      exact absurd (Subtype.ext_iff.1 (e1.trans e2.symm)) hrs
  have mixed_unique : ∀ (r : R) (v : Outside R) b b', b ∈ P → b' ∈ P → (r : V) ∈ b → (v : V) ∈ b →
      (r : V) ∈ b' → (v : V) ∈ b' → b = b' := by
    intro r v b b' hb hb' hr hv1 hr' hv1'
    rcases mixed r v b hb hr hv1 with ⟨e, he, hev, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      rcases mixed r v b' hb' hr' hv1' with ⟨e', he', hev', rfl⟩ | ⟨w', hw', rfl⟩
    · rw [p.τ.injective (hev.trans hev'.symm)]
    · exact absurd ⟨e, he, hev⟩ (H.col_supp r v w' hw').2.2
    · exact absurd ⟨e', he', hev'⟩ (H.col_supp r v w hw).2.2
    · rw [(H.col_perfect r v (H.col_supp r v w hw)).unique hw hw']
  have hpack : IsPacking P := by
    refine ⟨fun b hb => ?_, fun x y hxy b hb b' hb' hx hy hx' hy' => ?_⟩
    · rcases mem_assemble.1 hb with ⟨q, hq, rfl⟩ | ⟨e, rfl⟩ | ⟨r, v, w, hadj, rfl⟩
      · rw [card_map, H.packing.1 q hq]
      · exact card_patternBlock p.τ e
      · exact card_triple (reserve_ne r v) (reserve_ne r w) fun h => hadj.ne (Subtype.ext h)
    · by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
      · rw [inner hxR hyR hxy b hb hx hy, inner hxR hyR hxy b' hb' hx' hy']
      · exact mixed_unique ⟨x, hxR⟩ ⟨y, hyR⟩ b b' hb hb' hx hy hx' hy'
      · exact mixed_unique ⟨y, hyR⟩ ⟨x, hxR⟩ b b' hb hb' hy hx hy' hx'
      · have hne : (⟨x, hxR⟩ : Outside R) ≠ ⟨y, hyR⟩ := fun h => hxy (congrArg Subtype.val h)
        rcases outer ⟨x, hxR⟩ ⟨y, hyR⟩ b hne hb hx hy with ⟨q, hq, h1, h2, rfl⟩ | ⟨r, hr, rfl⟩ <;>
          rcases outer ⟨x, hxR⟩ ⟨y, hyR⟩ b' hne hb' hx' hy' with ⟨q', hq', h1', h2', rfl⟩ | ⟨r', hr', rfl⟩
        · rw [H.packing.eq_of_mem hq hq' hne h1 h2 h1' h2']
        · exact absurd (Or.inr (Or.inr ⟨_, hMT r' _ _ hr'⟩)) ((H.covers _ _ hne).1 ⟨q, hq, h1, h2⟩)
        · exact absurd (Or.inr (Or.inr ⟨_, hMT r _ _ hr⟩)) ((H.covers _ _ hne).1 ⟨q', hq', h1', h2'⟩)
        · rw [hMdisj r r' _ _ hr hr']
  -- no forbidden pair is covered
  have mixF : ∀ (r : R) (v : Outside R), F.Adj r v → ∀ b ∈ P, ¬((r : V) ∈ b ∧ (v : V) ∈ b) := by
    rintro r v hF b hb ⟨h1, h2⟩
    rcases mixed r v b hb h1 h2 with ⟨e, -, hev, -⟩ | ⟨w, hw, -⟩
    · exact hv.forb_third r e (by rw [hev]; exact hF)
    · exact (H.col_supp r v w hw).1 hF
  have hF : F ≤ leaveGraph P := by
    intro x y hxy
    refine leaveGraph_adj.2 ⟨hxy.ne, fun b hb h => ?_⟩
    by_cases hxR : x ∈ R <;> by_cases hyR : y ∈ R
    · exact hv.forb_out ⟨x, hxR⟩ ⟨y, hyR⟩ hxy
    · exact mixF ⟨x, hxR⟩ ⟨y, hyR⟩ hxy b hb h
    · exact mixF ⟨y, hyR⟩ ⟨x, hxR⟩ hxy.symm b hb h.symm
    · have hne : (⟨x, hxR⟩ : Outside R) ≠ ⟨y, hyR⟩ := fun h => hxy.ne (congrArg Subtype.val h)
      rcases outer ⟨x, hxR⟩ ⟨y, hyR⟩ b hne hb h.1 h.2 with ⟨q, hq, h1, h2, -⟩ | ⟨r, hr, -⟩
      · exact (H.covers _ _ hne).1 ⟨q, hq, h1, h2⟩ (Or.inl hxy)
      · exact H.avoid_T _ _ _ (hMT r _ _ hr) hxy
  -- the free leave
  have hfree : ∀ (r : R) (v : V), (freeLeave F P).Adj r v ↔
      ∃ hv : v ∉ R, (⟨v, hv⟩ : Outside R) ∈ p.nb r := by
    intro r v
    constructor
    · intro h
      have hvR : v ∉ R := fun hvR => by
        have hrs : (r : V) ≠ v := h.ne
        refine h.1.2 _ (hreal (mkPair r.2 hvR hrs)) ?_
        rw [patternBlock_mk]; simp
      refine ⟨hvR, ?_⟩
      by_contra hn
      by_cases hm : (⟨v, hvR⟩ : Outside R) ∈ palette p.τ r
      · obtain ⟨w, hw, -⟩ := H.col_perfect r ⟨v, hvR⟩ ⟨h.2, hn, hm⟩
        exact h.1.2 _ (mem_assemble.2 (Or.inr (Or.inr ⟨r, ⟨v, hvR⟩, w, hw, rfl⟩))) ⟨by simp, by simp⟩
      · simp only [palette, Set.mem_compl_iff, not_not] at hm
        obtain ⟨e, hre, hev⟩ := hm
        exact h.1.2 _ (hreal e) ⟨(mem_patternBlock_reserve r.2).2 hre,
          (mem_patternBlock_outside (v := ⟨v, hvR⟩)).2 hev.symm⟩
    · rintro ⟨hvR, hn⟩
      refine ⟨leaveGraph_adj.2 ⟨reserve_ne r ⟨v, hvR⟩, fun b hb h => ?_⟩, fun h => ?_⟩
      · rcases mixed r ⟨v, hvR⟩ b hb h.1 h.2 with ⟨e, -, hev, -⟩ | ⟨w, hw, -⟩
        · exact hv.nb_third r e (by rw [hev]; exact hn)
        · exact (H.col_supp r _ w hw).2.1 hn
      · exact hv.forb_nb r r ⟨v, hvR⟩ h hn
  have hA : ∀ u v : Outside R, A.Adj u v ↔ (freeLeave F P).Adj u v := by
    intro u v
    constructor
    · intro h
      refine ⟨leaveGraph_adj.2 ⟨fun h' => h.ne (Subtype.ext h'), fun b hb hh => ?_⟩, H.avoid_A u v h⟩
      rcases outer u v b h.ne hb hh.1 hh.2 with ⟨q, hq, h1, h2, -⟩ | ⟨r, hr, -⟩
      · exact (H.covers u v h.ne).1 ⟨q, hq, h1, h2⟩ (Or.inr (Or.inl h))
      · exact H.disj_AT _ u v h (hMT r u v hr)
    · intro h
      have hne : u ≠ v := fun h' => h.ne (congrArg Subtype.val h')
      by_contra hn
      by_cases hT : ∃ i, (T i).Adj u v
      · obtain ⟨i, hi⟩ := hT
        obtain ⟨r, -, hr⟩ := (H.col_union i u v).1 hi
        exact h.1.2 _ (mem_assemble.2 (Or.inr (Or.inr ⟨r, u, v, hr, rfl⟩))) ⟨by simp, by simp⟩
      · obtain ⟨q, hq, h1, h2⟩ := (H.covers u v hne).2 (by
          rintro (h' | h' | h')
          exacts [h.2 h', hn h', hT h'])
        exact h.1.2 _ (mem_assemble.2 (Or.inl ⟨q, hq, rfl⟩))
          ⟨outside_mem_map.2 h1, outside_mem_map.2 h2⟩
  have hpat : HasPattern F P p := ⟨hreal, hfree⟩
  refine ⟨mem_host.2 ⟨hpack, hF, fun x => ?_⟩, hpat, hA⟩
  by_cases hx : x ∈ R
  · have h1 := hpat.card_nb ⟨x, hx⟩
    have h2 := hv.card_nb ⟨x, hx⟩
    simp only at h1 h2
    rw [h1, h2]
  · rw [show freeDeg F P x = freeDeg F P ((⟨x, hx⟩ : Outside R) : V) from rfl,
      freeDeg_split hfree hA ⟨x, hx⟩]
    exact H.deg_A ⟨x, hx⟩

/-- **The deletion bijection** for a reserve `R` with a valid pattern `p`. -/
noncomputable def deletionEquiv (hv : Valid F d p) (g : R → Fin 3) :
    {P // P ∈ host F d ∧ HasPattern F P p} ≃ HostData F d p g where
  toFun P := ⟨(restr R (freeLeave F P.1), groupGraph g (linkGraph R P.1), insidePart R P.1,
    linkGraph R P.1), isData_of_mem g P.2.1 P.2.2⟩
  invFun x := ⟨assemble p.τ x.1.2.2.1 x.1.2.2.2, (mem_of_isData hv x.2).1, (mem_of_isData hv x.2).2.1⟩
  left_inv P := Subtype.ext (assemble_parts (mem_host.1 P.2.1).1 P.2.2.real)
  right_inv x := by
    obtain ⟨⟨A, T, Q, M⟩, H⟩ := x
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · ext u v; exact ((mem_of_isData hv H).2.2 u v).symm
    · simp only [linkGraph_assemble]; exact H.T_eq.symm
    · exact insidePart_assemble
    · exact linkGraph_assemble

end Data

section Sequences

variable {k : ℕ}

/-- **Lemma 7.3.** Let `ρ` be a sequence of `3 k` distinct points, divided into three groups, and let `R` be the set of
its points. Every admissible pair `(P, ρ)`, `P ∈ Ω(F, d)`, has exactly one pattern, and this pattern is valid. For a
fixed valid pattern `p` the admissible pairs with the pattern `p` correspond bijectively to the data (i), (ii), (iii):
pairwise disjoint graphs `A', T_1, T_2, T_3` on `V' = V \\ R` that avoid `F_*`, where `A'` has the degrees
`d'_u = d_u - |{r : u ∈ A_r}|` and `T_i` is in its palette class, a packing on `V'` that covers exactly the other pairs,
and colourings of the `T_i` by perfect matchings of the supports `U_r`. The forbidden graph `F` is arbitrary. -/
theorem bijection (F : SimpleGraph V) (d : V → ℕ) (ρ : Seq3 k V) :
    (∀ P ∈ Omega F d, Admissible F P (pts ρ) →
      (∃! p : HPattern (pts ρ), HasPattern F P p) ∧ ∀ p : HPattern (pts ρ), HasPattern F P p → Valid F d p) ∧
    ∀ p : HPattern (pts ρ), Valid F d p →
      ∃ e : {P // P ∈ Omega F d ∧ Admissible F P (pts ρ) ∧ HasPattern F P p} ≃ HostData F d p (grp ρ),
        (∀ P, (e P).1 = (restr (pts ρ) (freeLeave F P.1), groupGraph (grp ρ) (linkGraph (pts ρ) P.1),
          insidePart (pts ρ) P.1, linkGraph (pts ρ) P.1)) ∧
        ∀ x, (e.symm x).1 = assemble p.τ x.1.2.2.1 x.1.2.2.2 := by
  refine ⟨fun P hP H => ⟨existsUnique_pattern hP H, fun p hp => (admissible_iff_valid hP hp).1 H⟩,
    fun p hv => ?_⟩
  let e₀ : {P // P ∈ Omega F d ∧ Admissible F P (pts ρ) ∧ HasPattern F P p} ≃
      {P // P ∈ host F d ∧ HasPattern F P p} :=
    Equiv.subtypeEquivRight fun P => ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (admissible_iff_valid h.1 h.2).2 hv, h.2⟩⟩
  exact ⟨e₀.trans (deletionEquiv hv (grp ρ)), fun P => rfl, fun x => rfl⟩

end Sequences

end TdHost.AllTests

end
