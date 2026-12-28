module

public import TdHost.Reserve.Sampling

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve.Return
open Finset StsV4
open scoped Classical


open Three.TwoReserves (Blocks Big Nice hit old_big enlarge_big covered nice_of_good good_of_nice
  big_block big_pair big_iff link_no_big)
variable {n k : ℕ} {F : SimpleGraph (Fin n)} {S R : Finset (Fin n)}
  {B C : Blocks n} {x y z : Fin n}

def holes (F : SimpleGraph (Fin n)) (B : Blocks n) (x : Fin n) := Host.nbh (freeLeave F B) x

@[simp] lemma mem_holes : y ∈ holes F B x ↔ (freeLeave F B).Adj x y := Host.mem_nbh

/-- Only the free leave participates in the balance condition. -/
structure Stage (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) (B : Blocks n) : Prop where
  pack : IsPacking B
  nice : Nice R B
  special : ∀ b ∈ B, ∀ s ∈ S, s ∈ b → Big R b
  full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (freeLeave F B).Adj u v
  balance : ∀ v ∉ S, (holes F B v).card = 2*(holes F B v ∩ S).card
  avoid : F ≤ leaveGraph B
  sep : ∀ r ∈ R, ∀ s ∈ R, ∀ v, F.Adj r v → F.Adj s v → r = s
  far : ∀ r ∈ R, ∀ v ∉ R, hit R B v → ¬F.Adj r v

lemma Stage.placed (h : Stage F S R B) : Placed F B ∅ R := ⟨h.nice,h.sep,h.far,by simp⟩

lemma Stage.bound (h : Stage F S R B) (v : Fin n) (hv : v ∉ S) :
    (holes F B v).card ≤ 2*S.card := by
  rw [h.balance v hv]
  exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)

lemma Stage.at_root (h : Stage F S R B) (hs : S ⊆ R) (hx : x ∉ R)
    (safe : x ∉ marked F B ∅ R) :
    S ⊆ holes F B x ∧ (holes F B x \ S).card = S.card := by
  have sub : S ⊆ holes F B x := by
    intro s a
    rw [mem_holes]
    exact ⟨⟨fun e => hx (e.symm ▸ hs a),fun b hb g =>
      safe (mem_filter.mpr ⟨mem_univ _,hx,.inr (.inl ⟨b,hb,h.special b hb s a g.2,g.1⟩)⟩)⟩,
      fun t => safe (mem_filter.mpr ⟨mem_univ _,hx,.inr (.inr ⟨s,hs a,t.symm⟩)⟩)⟩
  have e := h.balance x (fun z => hx (hs z))
  rw [inter_eq_right.mpr sub] at e
  exact ⟨sub,by rw [card_sdiff_of_subset sub,e]; omega⟩

abbrev Label (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (B : Blocks n) (x : Fin n) :=
  ↥S ≃ ↥(holes F B x \ S : Finset _)

def star (l : Label F S B x) : Blocks n :=
  univ.image fun s : S => ({x,s.val,(l s).val} : Finset _)

def drop (S : Finset (Fin n)) (C : Blocks n) (x : Fin n) :=
  C.filter fun b => x ∉ b ∨ Disjoint b S

lemma label_hole (l : Label F S B x) (s : S) :
    (freeLeave F B).Adj x (l s).val ∧ (l s).val ∉ S :=
  ⟨mem_holes.mp (mem_sdiff.mp (l s).property).1,(mem_sdiff.mp (l s).property).2⟩

lemma label_ne (l : Label F S B x) (s t : S) : s.val ≠ (l t).val :=
  fun e => (label_hole l t).2 (e ▸ s.property)

lemma mem_star {b} {l : Label F S B x} :
    b ∈ star l ↔ ∃ s : S, b = {x,s.val,(l s).val} := by
  simp [star,eq_comm]

lemma star_drop (l : Label F S B x) (h : ∀ b ∈ B, x ∈ b → Disjoint b S) :
    drop S (B ∪ star l) x = B := by
  ext b
  rw [drop,mem_filter,mem_union,mem_star]
  constructor
  · rintro ⟨a|⟨s,rfl⟩,g⟩
    · exact a
    exact False.elim (disjoint_left.mp (g.resolve_left (not_not.mpr (mem_insert_self ..)))
      (show s.val ∈ ({x,s.val,(l s).val} : Finset _) by simp) s.property)
  · exact fun hb => ⟨.inl hb,or_iff_not_imp_left.mpr fun g => h _ hb (not_not.mp g)⟩


lemma mono_hole (h : B ⊆ C) (e : (freeLeave F C).Adj x y) : (freeLeave F B).Adj x y :=
  ⟨Three.TwoReserves.mono_hole h e.1,e.2⟩

lemma cover_pair {b} (h : b ∈ C) (a : x ∈ b) (d : y ∈ b) : ¬ (freeLeave F C).Adj x y :=
  fun e => e.1.2 _ h ⟨a,d⟩

lemma star_edge (l : Label F S B x) (s : S) :
    ({x,s.val,(l s).val} : Finset _) ∈ B ∪ star l :=
  mem_union_right _ (mem_star.mpr ⟨s,rfl⟩)

lemma label_mem (l : Label F S B x) (s : S) (hx : x ∉ S) (t : S) :
    t.val ∈ ({x,s.val,(l s).val} : Finset _) ↔ t = s := by
  simp only [mem_insert,mem_singleton,label_ne,or_false,
    show t.val ≠ x from fun e => hx (e ▸ t.property),false_or,Subtype.ext_iff]

lemma star_full (l : Label F S B x) (v : Fin n) : ¬ (freeLeave F (B ∪ star l)).Adj x v := by
  intro e
  have a := mem_holes.mpr (mono_hole subset_union_left e)
  by_cases hv : v ∈ S
  · exact cover_pair (star_edge l ⟨v,hv⟩) (by simp) (by simp) e
  obtain ⟨s,hs⟩ := l.surjective ⟨v,mem_sdiff.mpr ⟨a,hv⟩⟩
  exact cover_pair (star_edge l s) (by simp) (by rw [hs]; simp) e

def Legal (l : Label F S B x) : Prop :=
  ∀ s, (freeLeave F B).Adj x s.val ∧ (freeLeave F B).Adj s.val (l s).val

lemma star_pack (p : IsPacking B) (l : Label F S B x) (ok : Legal l) :
    IsPacking (B ∪ star l) := by
  have away (s : S) (b) (hb : b ∈ B) (a c : Fin n) (ne : a ≠ c)
      (ha : a ∈ b) (hc : c ∈ b) (u : a ∈ ({x,s.val,(l s).val} : Finset _))
      (v : c ∈ ({x,s.val,(l s).val} : Finset _)) : False := by
    have e := (ok s).1.1.2 b hb
    have f := (ok s).2.1.2 b hb
    have g := (label_hole l s).1.1.2 b hb
    simp only [mem_insert,mem_singleton] at u v
    rcases u with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl <;> tauto
  refine ⟨?_,?_⟩
  · intro b hb
    rcases mem_union.mp hb with h|h
    · exact p.1 _ h
    obtain ⟨s,rfl⟩ := mem_star.mp h
    exact card_triple (ok s).1.ne (label_hole l s).1.ne (label_ne l s s)
  intro a c ne b hb b' hb' ha hc ha' hc'
  rcases mem_union.mp hb with h|h <;> rcases mem_union.mp hb' with g|g
  · exact p.eq_of_mem h g ne ha hc ha' hc'
  · obtain ⟨s,rfl⟩ := mem_star.mp g
    exact (away s _ h _ _ ne ha hc ha' hc').elim
  · obtain ⟨s,rfl⟩ := mem_star.mp h
    exact (away s _ g _ _ ne ha' hc' ha hc).elim
  · obtain ⟨s,rfl⟩ := mem_star.mp h
    obtain ⟨t,rfl⟩ := mem_star.mp g
    have same (u) (hu : u ≠ x) (hs : u ∈ ({x,s.val,(l s).val} : Finset _))
        (ht : u ∈ ({x,t.val,(l t).val} : Finset _)) : s = t := by
      simp only [mem_insert,mem_singleton,hu,false_or] at hs ht
      rcases hs with h|h <;> rcases ht with g|g
      · exact Subtype.ext (h.symm.trans g)
      · exact (label_ne l s t (h.symm.trans g)).elim
      · exact (label_ne l t s (g.symm.trans h)).elim
      · exact l.injective (Subtype.ext (h.symm.trans g))
    have st : s = t := by
      by_cases e : a = x
      · exact same c (fun h => ne (e.trans h.symm)) hc hc'
      exact same a e ha ha'
    rw [st]

lemma star_balance (l : Label F S B x) (hx : x ∉ S) (ok : Legal l) (v : Fin n)
    (hv : v ∉ S) (vx : v ≠ x) :
    (holes F B v).card = 2*(holes F B v ∩ S).card ↔
    (holes F (B ∪ star l) v).card = 2*(holes F (B ∪ star l) v ∩ S).card := by
  let T := holes F (B ∪ star l) v
  have ht : T ⊆ holes F B v := fun _ h => mem_holes.mpr (mono_hole subset_union_left (mem_holes.mp h))
  have add (y) (hy : y ∈ holes F B v)
      (e : ∀ s, (l s).val = v → y ≠ x ∧ y ≠ s.val) : y ∈ T := by
    have a := mem_holes.mp hy
    apply mem_holes.mpr
    refine ⟨⟨a.1.1,fun b hb g => ?_⟩,a.2⟩
    rcases mem_union.mp hb with h|h
    · exact a.1.2 b h g
    obtain ⟨s,rfl⟩ := mem_star.mp h
    have vs : v ≠ s.val := fun h => hv (h.symm ▸ s.property)
    have eq := g.1
    simp only [mem_insert,mem_singleton,vx,vs,false_or] at eq
    obtain ⟨r,t⟩ := e s eq.symm
    have a' : y ≠ (l s).val := fun h => a.ne (eq.trans h.symm)
    simpa [r,t,a'] using g.2
  by_cases h : ∃ s, (l s).val = v
  · obtain ⟨s,hs⟩ := h
    have a : x ∉ T := fun e => star_full l _ (mem_holes.mp e).symm
    have b : s.val ∉ T := fun e => cover_pair (star_edge l s) (by rw [← hs]; simp)
      (by simp) (mem_holes.mp e)
    have eq : holes F B v = insert x (insert s.val T) := by
      apply Subset.antisymm
      · intro y hy
        by_cases ax : y = x
        · simp [ax]
        by_cases ay : y = s.val
        · simp [ay]
        refine mem_insert_of_mem (mem_insert_of_mem (add y hy fun t e => ⟨ax,?_⟩))
        rwa [l.injective (Subtype.ext (e.trans hs.symm))]
      · apply insert_subset
        · rw [mem_holes,← hs]
          exact (label_hole l s).1.symm
        apply insert_subset _ ht
        rw [mem_holes,← hs]
        exact (ok s).2.symm
    have e : holes F B v ∩ S = insert s.val (T ∩ S) := by
      rw [eq]
      ext u
      simp only [mem_inter,mem_insert]
      by_cases a : u = x
      · subst u
        simp [hx,(ok s).1.ne]
      by_cases c : u = s.val
      · subst u; simp [s.property]
      simp [a,c]
    rw [e,eq,card_insert_of_notMem (by simp [a,(ok s).1.ne]),card_insert_of_notMem b,
      card_insert_of_notMem (by simp [b])]
    change _ ↔ T.card = 2*(T ∩ S).card
    omega
  · have e : holes F B v = T := Subset.antisymm (fun y hy =>
      add y hy (fun s hs => (h ⟨s,hs⟩).elim)) ht
    rw [e]



lemma star_avoid (h : F ≤ leaveGraph B) (l : Label F S B x) (ok : Legal l) :
    F ≤ leaveGraph (B ∪ star l) := by
  intro u v a
  refine ⟨a.ne,fun b hb e => ?_⟩
  rcases mem_union.mp hb with hb | hb
  · exact (h a).2 _ hb e
  obtain ⟨s,rfl⟩ := mem_star.mp hb
  obtain ⟨u',v'⟩ := e
  have t := (ok s).1.2
  have w := (ok s).2.2
  have y := (label_hole l s).1.2
  simp only [mem_insert,mem_singleton] at u' v'
  rcases u' with rfl|rfl|rfl <;> rcases v' with rfl|rfl|rfl <;>
    first | exact a.ne rfl | exact t a | exact w a | exact y a |
      exact t a.symm | exact w a.symm | exact y a.symm

#print axioms star_balance

end TdHost.Reserve.Return
end
end
