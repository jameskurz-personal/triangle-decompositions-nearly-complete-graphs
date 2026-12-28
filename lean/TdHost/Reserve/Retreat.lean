module

public import TdHost.Reserve.Extend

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
lemma removed_hole (aF : F ≤ leaveGraph C) (p : IsPacking C) (h : B ⊆ C) {b} (hb : b ∈ C) (e : b ∉ B)
    (ne : x ≠ y) (a : x ∈ b) (c : y ∈ b) : (freeLeave F B).Adj x y :=
  ⟨⟨ne,fun _ ht g => e ((p.eq_of_mem (h ht) hb ne g.1 g.2 a c) ▸ ht)⟩,fun w => (aF w).2 b hb ⟨a,c⟩⟩

lemma undo (h : Stage F S (insert x R) C) (hs : S ⊆ R) (hx : x ∉ R) :
    ∃ l : Label F S (drop S C x) x, Legal l ∧ C = drop S C x ∪ star l := by
  let B := drop S C x
  have xs : x ∉ S := fun e => hx (hs e)
  have sub : B ⊆ C := filter_subset ..
  have ex (s : S) : ∃ z : ↥(holes F B x \ S : Finset _),
      ({x,s.val,z.val} : Finset _) ∈ C ∧ (freeLeave F B).Adj x s.val ∧
      (freeLeave F B).Adj s.val z.val := by
    have ne : x ≠ s.val := fun e => xs (e.symm ▸ s.property)
    obtain ⟨z,zx,zs,b⟩ := covered h.pack ne (h.nice.cover _ (mem_insert_self ..) _ (mem_insert_of_mem (hs s.property)))
    have out : z ∉ insert x R := by
      intro a
      exact h.nice.thin _ b (insert_subset (mem_insert_self ..)
        (insert_subset (mem_insert_of_mem (hs s.property)) (singleton_subset_iff.mpr a)))
    have bz : ({x,s.val,z} : Finset _) ∉ B := by
      intro a
      have d := (mem_filter.mp a).2.resolve_left (not_not.mpr (mem_insert_self ..))
      exact disjoint_left.mp d (show s.val ∈ ({x,s.val,z} : Finset _) by simp) s.property
    have e {a c : Fin n} := removed_hole (x := a) (y := c) h.avoid h.pack sub b bz
    exact ⟨⟨z,mem_sdiff.mpr ⟨mem_holes.mpr (e zx.symm (by simp) (by simp)),
      fun a => out (mem_insert_of_mem (hs a))⟩⟩,b,e ne (by simp) (by simp),
      e zs.symm (by simp) (by simp)⟩
  choose f hf using ex
  have root {b} (c : b ∈ C) (a : x ∈ b) (d : ¬ Disjoint b S) :
      ∃ s : S, b = {x,s.val,(f s).val} := by
    obtain ⟨s,bm,sm⟩ := not_disjoint_iff.mp d
    exact ⟨⟨s,sm⟩,h.pack.eq_of_mem c (hf ⟨s,sm⟩).1 (show x ≠ s from fun e => xs (e.symm ▸ sm))
      a bm (by simp) (by simp)⟩
  have inj : Function.Injective f := by
    intro s t e
    have eq := h.pack.eq_of_mem (hf s).1 (hf t).1 (mem_holes.mp
      (mem_sdiff.mp (f s).property).1).ne (by simp) (by simp) (by simp) (by rw [e]; simp)
    have a : s.val ∈ ({x,t.val,(f t).val} : Finset _) := by rw [← eq]; simp
    exact Subtype.ext ((mem_insert.mp ((mem_insert.mp a).resolve_left
      (fun g => xs (g ▸ s.property)))).resolve_right fun g =>
        (mem_sdiff.mp (f t).property).2 ((mem_singleton.mp g) ▸ s.property))
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨a,d⟩ := mem_sdiff.mp z.property
    have e := mem_holes.mp a
    obtain ⟨v,_,_,hb⟩ := covered h.pack e.ne (fun a => h.full x (mem_insert_self ..) xs _ ⟨a,e.2⟩)
    have u : ¬Disjoint ({x,z.val,v} : Finset _) S :=
      fun y => e.1.2 _ (mem_filter.mpr ⟨hb,Or.inr y⟩) ⟨by simp,by simp⟩
    obtain ⟨s,g⟩ := root hb (by simp) u
    have a' : z.val ∈ ({x,s.val,(f s).val} : Finset _) := by rw [← g]; simp
    exact ⟨s,Subtype.ext (mem_singleton.mp ((mem_insert.mp ((mem_insert.mp a').resolve_left
      e.ne.symm)).resolve_left (fun u => d (u.symm ▸ s.property)))).symm⟩
  let l : Label F S B x := Equiv.ofBijective f ⟨inj,sur⟩
  refine ⟨l,fun s => (hf s).2,Subset.antisymm ?_ (union_subset sub ?_)⟩
  · intro b hb
    rw [mem_union,mem_star]
    by_cases a : x ∉ b ∨ Disjoint b S
    · exact Or.inl (mem_filter.mpr ⟨hb,a⟩)
    push Not at a
    exact .inr (root hb a.1 a.2)
  · intro b hb
    obtain ⟨s,rfl⟩ := mem_star.mp hb
    exact (hf s).1

lemma retreat (h : Stage F S (insert x R) C) (hs : S ⊆ R) (hx : x ∉ R) :
    Stage F S R (drop S C x) := by
  let B := drop S C x
  have sub : B ⊆ C := filter_subset ..
  have xs : x ∉ S := fun e => hx (hs e)
  obtain ⟨l,ok,eq⟩ := undo h hs hx
  have keep (u v) (hu : u ∈ R) (uv : (leaveGraph B).Adj u v)
      (e : ¬ (leaveGraph C).Adj u v) : u ∈ S ∧ v ∉ R := by
    obtain ⟨z,_,_,hb⟩ := covered h.pack uv.ne e
    have b := hb
    rw [eq,mem_union] at b
    obtain ⟨s,g⟩ := mem_star.mp (b.resolve_left (fun a => uv.2 _ a ⟨by simp,by simp⟩))
    have out : (l s).val ∉ insert x R := by
      intro a
      rw [g] at hb
      exact h.nice.thin _ hb (insert_subset (mem_insert_self ..)
        (insert_subset (mem_insert_of_mem (hs s.property)) (singleton_subset_iff.mpr a)))
    have m : u ∈ ({x,s.val,(l s).val} : Finset _) := by rw [← g]; simp
    have us : u = s.val := (mem_insert.mp ((mem_insert.mp m).resolve_left
      (fun w => hx (w ▸ hu)))).resolve_right fun w =>
        out (mem_insert_of_mem ((mem_singleton.mp w) ▸ hu))
    have a : v ∈ ({x,s.val,(l s).val} : Finset _) := by rw [← g]; simp

    refine ⟨us.symm ▸ s.property,fun vv => ?_⟩
    have vl := mem_singleton.mp ((mem_insert.mp ((mem_insert.mp a).resolve_left
      (fun w => hx (w ▸ vv)))).resolve_left (fun w => uv.ne (us.trans w.symm)))
    exact out (mem_insert_of_mem (vl ▸ vv))
  have no (b) (hb : b ∈ B) (g : Big R b) : x ∉ b := by
    obtain ⟨u,ub,ur,v,vb,vr,ne⟩ := g
    intro a
    have t := (card_triple (show x ≠ u from fun e => hx (e.symm ▸ ur))
      (show x ≠ v from fun e => hx (e.symm ▸ vr)) ne)
    have e : ({x,u,v} : Finset _) = b := eq_of_subset_of_card_le
      (insert_subset a (insert_subset ub (singleton_subset_iff.mpr vb)))
      (by rw [t,h.pack.1 _ (sub hb)])
    apply h.nice.thin b (sub hb)
    rw [← e]
    exact insert_subset (mem_insert_self ..) (insert_subset (mem_insert_of_mem ur)
      (singleton_subset_iff.mpr (mem_insert_of_mem vr)))
  refine ⟨⟨fun _ hb => h.pack.1 _ (sub hb),fun u v ne b hb t ht =>
    h.pack.2 u v ne b (sub hb) t (sub ht)⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro u hu v hv e
    exact (keep u v hu e (h.nice.cover _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))).2 hv
  · exact fun b hb a => h.nice.thin _ (sub hb) (a.trans (subset_insert ..))
  · intro z hz b hb c hc gb gc zb zc
    exact h.nice.uniq z (by simp [hz,show z ≠ x from fun e => no b hb gb (e ▸ zb)])
      b (sub hb) c (sub hc) (enlarge_big gb) (enlarge_big gc) zb zc
  · intro b hb s a u
    exact old_big (h.special _ (sub hb) _ a u) ((mem_filter.mp hb).2.resolve_right
      fun g => disjoint_left.mp g u a)
  · exact fun u hu a v e => a (keep _ _ hu e.1 (fun t => h.full _ (mem_insert_of_mem hu) a v ⟨t,e.2⟩)).1
  · intro v hv
    by_cases vx : v = x
    · subst v
      have a : S ⊆ holes F B x := fun s hs' => mem_holes.mpr (ok ⟨s,hs'⟩).1
      have e := Fintype.card_congr l
      rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset a] at e
      rw [inter_eq_right.mpr a]
      change S.card = (holes F B x).card - S.card at e
      have := card_le_card a
      change (holes F B x).card = _
      omega
    apply (star_balance l xs ok v hv vx).mpr
    rw [← eq]
    exact h.balance v hv



  · exact fun _ _ g => Three.TwoReserves.mono_hole sub (h.avoid g)
  · exact fun _ a _ b => h.sep _ (mem_insert_of_mem a) _ (mem_insert_of_mem b)
  · rintro r hr v hv ⟨b,hb,gb,vb⟩
    exact h.far _ (mem_insert_of_mem hr) _
      (by simp [hv,show v ≠ x from fun e => no b hb gb (e ▸ vb)])
      ⟨b,sub hb,enlarge_big gb,vb⟩

def stages (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) := univ.filter (Stage F S R)

@[simp] lemma mem_stages : B ∈ stages F S R ↔ Stage F S R B := by simp [stages]

def fibre (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) (x : Fin n) (B : Blocks n) :=
  (stages F S (insert x R)).filter fun C => drop S C x = B

lemma fibre_small (hs : S ⊆ R) (hx : x ∉ R) (B : Blocks n) :
    (fibre F S R x B).card ≤ S.card.factorial := by
  by_cases u : (fibre F S R x B).Nonempty
  · obtain ⟨C,hc⟩ := u
    obtain ⟨a,rfl⟩ := mem_filter.mp hc
    obtain ⟨l,_⟩ := undo (mem_stages.mp a) hs hx
    let t := drop S C x
    let f (p : Equiv.Perm ↥S) := t ∪ star (p.trans l)
    have sub : fibre F S R x t ⊆ univ.image f := by
      intro D hd
      obtain ⟨b,e⟩ := mem_filter.mp hd
      have g : ∃ m : Label F S t x, D = t ∪ star m := by
        rw [← e]
        obtain ⟨m,_,em⟩ := undo (mem_stages.mp b) hs hx
        exact ⟨m,em⟩
      obtain ⟨m,em⟩ := g
      exact mem_image.mpr ⟨m.trans l.symm,mem_univ _,by
        have q : (m.trans l.symm).trans l = m := by ext; simp
        simp [f,em,q]⟩
    apply (card_le_card sub).trans
    simpa [Fintype.card_perm] using (card_image_le (s := univ) (f := f))
  · simp [not_nonempty_iff_eq_empty.mp u]

lemma fibre_exact (hs : S ⊆ R) (h : Stage F S R B) (g : Safe F S R B x) :
    S.card.factorial ≤ (fibre F S R x B).card := by
  have a := h.at_root hs g.outside g.free
  let l : Label F S B x := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,a.2])
  let f (p : Equiv.Perm ↥S) := B ∪ star (p.trans l)
  have ok (p) : f p ∈ fibre F S R x B := by
    refine mem_filter.mpr ⟨mem_stages.mpr (extend_stage h hs g _),star_drop _ ?_⟩
    intro b hb xb
    exact disjoint_left.mpr fun s sb sm => g.fresh ⟨_,hb,h.special b hb s sm sb,xb⟩
  suffices (univ : Finset (Equiv.Perm ↥S)).card ≤ (fibre F S R x B).card by
    simpa [Fintype.card_perm] using this
  apply card_le_card_of_injOn f (fun p _ => ok p)
  intro p _ q _ eq
  have hx : x ∉ S := fun e => g.outside (hs e)
  ext s : 1
  apply l.injective
  apply Subtype.ext
  have u := (mem_stages.mp (mem_filter.mp (ok q)).1).pack
  have bp := star_edge (p.trans l) s
  change _ ∈ f p at bp
  rw [eq] at bp
  have e := u.eq_of_mem bp (star_edge (q.trans l) s)
    (show x ≠ s.val from fun e => hx (e.symm ▸ s.property)) (by simp) (by simp) (by simp) (by simp)
  have mem : (l (p s)).val ∈ ({x,s.val,(l (q s)).val} : Finset _) := by
    change ((p.trans l) s).val ∈ ({x,s.val,((q.trans l) s).val} : Finset _)
    rw [← e]; simp
  exact mem_singleton.mp ((mem_insert.mp ((mem_insert.mp mem).resolve_left
    (label_hole l (p s)).1.ne.symm)).resolve_left (label_ne l s (p s)).symm)

lemma fibre_sum (hs : S ⊆ R) (hx : x ∉ R) :
    (stages F S (insert x R)).card = ∑ B ∈ stages F S R, (fibre F S R x B).card :=
  card_eq_sum_card_fiberwise (f := fun C => drop S C x)
    (fun _ h => mem_stages.mpr (retreat (mem_stages.mp h) hs hx))

/-- The sum over the next root avoids any symmetry assumption on F. -/
theorem count_next (hs : S ⊆ R) (hm : maxForbDeg F ≤ k) (hr : R.card ≤ 3*k) (hk : 1 ≤ k) :
    let count := ∑ x ∈ Rᶜ, (stages F S (insert x R)).card
    (stages F S R).card * ((n-330*k^3)*S.card.factorial) ≤ count ∧
      count ≤ (stages F S R).card * ((n-R.card)*S.card.factorial) := by
  dsimp only
  rw [sum_congr rfl (fun x hx => fibre_sum (F := F) hs (mem_compl.mp hx)),sum_comm]
  constructor
  · rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro B hB
    have h := mem_stages.mp hB
    have w := many_safe h hs hm hr hk
    have sub : univ.filter (Safe F S R B) ⊆ Rᶜ :=
      fun _ g => mem_compl.mpr (mem_filter.mp g).2.out
    calc
      _ ≤ (univ.filter (Safe F S R B)).card*S.card.factorial :=
        Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr w)
      _ = ∑ _x ∈ univ.filter (Safe F S R B), S.card.factorial := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (Safe F S R B), (fibre F S R x B).card :=
        sum_le_sum fun x hx => fibre_exact hs h (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset sub
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro B _
  exact (sum_le_sum (s := Rᶜ) (fun x hx => fibre_small (F := F) hs (mem_compl.mp hx) B)).trans_eq
    (by rw [sum_const,card_compl,Fintype.card_fin,smul_eq_mul])

#print axioms retreat
#print axioms count_next

end TdHost.Reserve.Return
end
end
