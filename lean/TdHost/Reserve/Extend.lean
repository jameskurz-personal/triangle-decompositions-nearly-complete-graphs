module

public import TdHost.Reserve.Stage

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

structure Safe (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) (B : Blocks n) (x : Fin n) : Prop
    extends Fresh F B ∅ R x where
  avoid : ∀ v ∈ marked F B ∅ R, ¬ (freeLeave F B).Adj x v

lemma Safe.outside (g : Safe F S R B x) : x ∉ R := g.out
lemma Safe.fresh (g : Safe F S R B x) : ¬hit R B x :=
  fun e => g.free (mem_filter.mpr ⟨mem_univ _,g.out,.inr (.inl e)⟩)
lemma Safe.old (g : Safe F S R B x) (r) (hr : r ∈ R) : ¬ F.Adj r x :=
  fun e => g.free (mem_filter.mpr ⟨mem_univ _,g.out,.inr (.inr ⟨r,hr,e⟩)⟩)

lemma out_label (h : Stage F S R B) (l : Label F S B x) (s : S) :
    (l s).val ∉ insert x R := by
  obtain ⟨a,b⟩ := label_hole l s
  exact fun e => (mem_insert.mp e).elim a.ne.symm fun hz => h.full _ hz b _ a.symm

lemma legal_of_safe (h : Stage F S R B) (hs : S ⊆ R) (g : Safe F S R B x) (l : Label F S B x) :
    Legal l := by
  intro s
  have e := (h.at_root hs g.outside g.free).1 s.property
  have hz := (label_hole l s).1
  have z : (l s).val ∉ R := fun a => out_label h l s (mem_insert_of_mem a)
  refine ⟨mem_holes.mp e,⟨label_ne l s s,fun b hb u => ?_⟩,fun f => ?_⟩
  · exact g.avoid _ (mem_filter.mpr ⟨mem_univ _,z,.inr (.inl
      ⟨b,hb,h.special b hb _ s.property u.1,u.2⟩)⟩) hz
  exact g.avoid _ (mem_filter.mpr ⟨mem_univ _,z,.inr (.inr ⟨_,hs s.property,f⟩)⟩) hz

lemma new_nice (h : Stage F S R B) (hs : S ⊆ R) (g : Safe F S R B x) (l : Label F S B x) :
    Nice (insert x R) (B ∪ star l) := by
  have p := star_pack h.pack l (legal_of_safe h hs g l)
  have old (b) (hb : b ∈ B ∪ star l) (hx : x ∉ b) : b ∈ B := by
    rcases mem_union.mp hb with a|a
    · exact a
    obtain ⟨s,rfl⟩ := mem_star.mp a
    exact (hx (mem_insert_self ..)).elim
  have fresh (z) (hz : z ∉ insert x R) (b) (hb : b ∈ B ∪ star l) (gb : Big (insert x R) b)
      (zb : z ∈ b) (xb : x ∈ b) : ¬ hit R B z := by
    intro a
    have zr : z ∉ R := fun e => hz (mem_insert_of_mem e)
    rcases mem_union.mp hb with o|o
    · obtain ⟨u,ub,ur,v,vb,vr,ne⟩ := gb
      have e := g.third z (mem_filter.mpr ⟨mem_univ _,zr,.inr (.inl a)⟩) _ o xb zb
      exact ne (((mem_insert.mp ur).resolve_right (fun w => e _ w ub)).trans
        ((mem_insert.mp vr).resolve_right (fun w => e _ w vb)).symm)
    obtain ⟨s,rfl⟩ := mem_star.mp o
    have e := (mem_insert.mp zb).resolve_left (fun w => hz (w.symm ▸ mem_insert_self ..))
    have eq := mem_singleton.mp ((mem_insert.mp e).resolve_left (fun w => zr (w.symm ▸ hs s.property)))
    exact g.avoid z (mem_filter.mpr ⟨mem_univ _,zr,.inr (.inl a)⟩) (eq.symm ▸ (label_hole l s).1)
  refine ⟨?_,?_,?_⟩
  · intro u hu v hv e
    rcases mem_insert.mp hu with rfl|a
    · exact star_full l _ ⟨e,fun z => g.old _ ((mem_insert.mp hv).resolve_left e.ne.symm) z.symm⟩
    rcases mem_insert.mp hv with rfl|b
    · exact star_full l _ ⟨e.symm,fun z => g.old _ a z.symm⟩
    exact h.nice.cover u a v b (Three.TwoReserves.mono_hole subset_union_left e)
  · intro b hb sub
    by_cases e : x ∈ b
    · rcases mem_union.mp hb with a|a
      · obtain ⟨u,ub,ux⟩ := exists_mem_ne (by rw [h.pack.1 b a]; norm_num : 1 < b.card) x
        obtain ⟨v,vx,vu,eq⟩ := exists_third (h.pack.1 b a) ux.symm e ub
        have vb : v ∈ b := by rw [eq]; simp
        exact g.fresh ⟨b,a,⟨u,ub,(mem_insert.mp (sub ub)).resolve_left ux,
          v,vb,(mem_insert.mp (sub vb)).resolve_left vx,vu.symm⟩,e⟩
      obtain ⟨s,rfl⟩ := mem_star.mp a
      exact out_label h l s (sub (by simp))
    exact h.nice.thin _ (old b hb e) fun _ w => (mem_insert.mp (sub w)).resolve_left
      fun eq => e (eq ▸ w)
  · intro z hz b hb c hc gb gc zb zc
    have zx : x ≠ z := by rintro rfl; exact hz (mem_insert_self ..)
    by_cases xb : x ∈ b <;> by_cases xc : x ∈ c
    · exact p.eq_of_mem hb hc zx xb zb xc zc
    · exact (fresh _ hz _ hb gb zb xb ⟨c,old c hc xc,old_big gc xc,zc⟩).elim
    · exact (fresh _ hz _ hc gc zc xc ⟨b,old b hb xb,old_big gb xb,zb⟩).elim
    exact h.nice.uniq z (fun w => hz (mem_insert_of_mem w)) _ (old b hb xb) _
      (old c hc xc) (old_big gb xb) (old_big gc xc) zb zc

theorem extend_stage (h : Stage F S R B) (hs : S ⊆ R) (g : Safe F S R B x) (l : Label F S B x) :
    Stage F S (insert x R) (B ∪ star l) := by
  have ok := legal_of_safe h hs g l
  have hx : x ∉ S := fun e => g.outside (hs e)
  refine ⟨star_pack h.pack l ok,new_nice h hs g l,?_,?_,?_,star_avoid h.avoid l ok,?_,?_⟩
  · intro b hb s a e
    rcases mem_union.mp hb with h'|h'
    · exact enlarge_big (h.special _ h' s a e)
    obtain ⟨t,rfl⟩ := mem_star.mp h'
    exact ⟨x,by simp,mem_insert_self ..,t.val,by simp,mem_insert_of_mem (hs t.property),(ok t).1.ne⟩
  · intro r hr a v
    rcases mem_insert.mp hr with rfl|e
    · exact star_full l _
    exact fun w => h.full r e a v (mono_hole subset_union_left w)
  · intro v hv
    by_cases e : v = x
    · subst v
      have emp : holes F (B ∪ star l) x = ∅ := eq_empty_iff_forall_notMem.mpr
        fun y hy => star_full l _ (mem_holes.mp hy)
      simp [emp]
    exact (star_balance l hx ok v hv e).mp (h.balance v hv)


  · have dis (r) (hr : r ∈ R) (v) (a : F.Adj r v) : ¬F.Adj x v :=
      g.near v (mem_filter.mpr ⟨mem_univ _,fun hv => h.nice.cover _ hr _ hv (h.avoid a),
        .inr (.inr ⟨r,hr,a⟩)⟩)
    intro r hr t ht v a b
    rcases mem_insert.mp hr with rfl|u <;> rcases mem_insert.mp ht with rfl|w
    · rfl
    · exact (dis _ w _ b a).elim
    · exact (dis _ u _ a b).elim
    exact h.sep _ u _ w _ a b
  intro r hr v hv hitv adj
  have vr : v ∉ R := fun w => hv (mem_insert_of_mem w)
  obtain ⟨b,hb,gb,vb⟩ := hitv
  rcases mem_insert.mp hr with e|u
  · subst r
    have xb : x ∉ b := fun xb => (star_avoid h.avoid l ok adj).2 _ hb ⟨xb,vb⟩
    have bm : b ∈ B := (mem_union.mp hb).resolve_right fun a => by
      obtain ⟨s,rfl⟩ := mem_star.mp a
      exact xb (mem_insert_self ..)
    exact g.near _ (mem_filter.mpr ⟨mem_univ _,vr,.inr (.inl ⟨b,bm,old_big gb xb,vb⟩)⟩) adj
  have m : v ∈ marked F B ∅ R := mem_filter.mpr ⟨mem_univ _,vr,.inr (.inr ⟨r,u,adj⟩)⟩
  rcases mem_union.mp hb with a|a
  · by_cases xb : x ∈ b
    · obtain ⟨i,ib,ir,j,jb,jr,ne⟩ := gb
      have t := g.third _ m b a xb vb
      exact ne (((mem_insert.mp ir).resolve_right (fun d => t _ d ib)).trans
        ((mem_insert.mp jr).resolve_right (fun d => t _ d jb)).symm)
    exact h.far _ u v vr ⟨b,a,old_big gb xb,vb⟩ adj
  obtain ⟨s,rfl⟩ := mem_star.mp a
  have e := mem_singleton.mp ((mem_insert.mp ((mem_insert.mp vb).resolve_left
    (fun a => hv (a.symm ▸ mem_insert_self ..)))).resolve_left (fun a => vr (a.symm ▸ hs s.property)))
  exact g.avoid v m (e.symm ▸ (label_hole l s).1)

lemma many_safe (h : Stage F S R B) (hs : S ⊆ R) (hm : maxForbDeg F ≤ k)
    (hr : R.card ≤ 3*k) (hk : 1 ≤ k) :
    n ≤ (univ.filter (Safe F S R B)).card + 330*k^3 := by
  let M := marked F B ∅ R
  have t := many_fresh h.pack h.placed (by omega : maxForbDeg F ≤ 2*k) (by simp) hr hk
  have a := marked_bound h.pack h.placed (by omega : maxForbDeg F ≤ 2*k) (by simp) hr
  have b := Colour.Disjoint.unions (U := M) (f := holes F B) (m := 2*S.card)
    (fun v hv => h.bound v (fun g => (mem_filter.mp hv).2.1 (hs g)))
  have sub : univ.filter (Fresh F B ∅ R) ⊆ univ.filter (Safe F S R B) ∪ M.biUnion (holes F B) := by
    intro x hx
    by_cases e : x ∈ M.biUnion (holes F B)
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,
      fun v hv g => e (mem_biUnion.mpr ⟨v,hv,mem_holes.mpr g.symm⟩)⟩)
  have u := (card_le_card sub).trans (card_union_le ..)
  have w : (M.biUnion (holes F B)).card ≤ 162*k^3 := by
    apply b.trans
    calc
      _ ≤ 27*k^2 * (2*(3*k)) := Nat.mul_le_mul a (Nat.mul_le_mul_left _ ((card_le_card hs).trans hr))
      _ = _ := by ring
  omega

#print axioms extend_stage
#print axioms many_safe

end TdHost.Reserve.Return
end
end
