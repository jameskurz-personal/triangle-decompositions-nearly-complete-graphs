module

public import TdHost.Reserve.Retreat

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

open Three.Exchangeable (G)
variable {τ : ReservePattern R} {P : Finset (Finset (Outside R))} {M : R → G R} {T : G R}

structure Links (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (τ : ReservePattern R)
    (P : Finset (Finset (Outside R))) (M : R → G R) : Prop where
  pack : IsPacking P
  avail : ∀ r v w, (M r).Adj v w → (leaveGraph P).Adj v w
  separate : ∀ r t v w, (M r).Adj v w → (M t).Adj v w → r = t
  support : ∀ r v w, (M r).Adj v w → r.val ∉ S ∧ v ∈ palette τ r ∧ ¬F.Adj r v
  perfect : ∀ r : R, r.val ∉ S → ∀ v, v ∈ palette τ r → ¬F.Adj r v → ∃! w, (M r).Adj v w

def residual (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) (B : Blocks n) : G R :=
  (freeLeave F B).comap (inc R)

def missing (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (τ : ReservePattern R) (v : Outside R) :=
  univ.filter fun r : R => r.val ∈ S ∧ v ∈ palette τ r ∧ ¬F.Adj r v

def Rest (F : SimpleGraph (Fin n)) (P : Finset (Finset (Outside R))) (M : R → G R) (T : G R) :=
  (induced F R ≤ leaveGraph P) ∧ (∀ r v w, (M r).Adj v w → ¬F.Adj v w) ∧
  ∀ v w, T.Adj v w ↔ ((leaveGraph P).Adj v w ∧ ¬F.Adj v w) ∧ ¬∃ r, (M r).Adj v w

lemma rest (p : IsPacking B) (a : Realizes τ B) (e : F ≤ leaveGraph B) :
    Rest F (insidePart R B) (linkGraph R B) (residual F R B) := by
  have r := Three.TwoReserves.rest p a
  refine ⟨fun v w g => ((r v w).mp (e g)).1,
    fun i v w t g => (e g).2 _ t.2 ⟨by simp,by simp⟩,fun v w => ?_⟩
  change (Three.TwoReserves.residual R B).Adj v w ∧ ¬F.Adj v w ↔ _
  rw [r]
  tauto

lemma stage_links (h : Stage F S R B) (a : Realizes τ B) :
    Links F S τ (insidePart R B) (linkGraph R B) := by
  have p := h.pack
  refine ⟨insidePart_isPacking p,?_,?_,?_,?_⟩
  · rintro r v w ⟨ne,hb⟩
    refine ⟨ne,fun b hp e => reserve_notMem_map r b ?_⟩
    rw [p.eq_of_mem (mem_insidePart.mp hp) hb (fun g => ne (Subtype.ext g))
      (outside_mem_map.mpr e.1) (outside_mem_map.mpr e.2) (by simp) (by simp)]
    exact mem_insert_self ..
  · intro r t v w e f
    have g := p.eq_of_mem e.2 f.2 (fun g => e.1 (Subtype.ext g)) (by simp) (by simp)
      (by simp) (by simp)
    rw [← reserve_mem_link (v := v) (w := w),← g]
    exact mem_insert_self ..
  · intro r v w e
    refine ⟨fun g => link_no_big r v w (h.special _ e.2 _ g (by simp)),?_,fun g => (h.avoid g).2 _ e.2 ⟨by simp,by simp⟩⟩
    rintro ⟨q,rq,eq⟩
    have b := p.eq_of_mem e.2 (a q) (reserve_ne r v) (by simp) (by simp)
      ((mem_patternBlock_reserve r.property).mpr rq) (mem_patternBlock_outside.mpr eq.symm)
    have wm : w.val ∈ patternBlock τ q := by rw [← b]; simp
    exact e.1 (eq.symm.trans (mem_patternBlock_outside.mp wm).symm)
  · intro r hr v hv nf
    obtain ⟨z,_,_,hz⟩ := covered p (reserve_ne r v) (fun t => h.full _ r.property hr _ ⟨t,nf⟩)
    have key : ∃ w, (linkGraph R B r).Adj v w := by
      have rv : r.val ∈ ({r.val,v.val,z} : Finset _) := by simp
      have vv : v.val ∈ ({r.val,v.val,z} : Finset _) := by simp
      generalize ({r.val,v.val,z} : Finset _) = b at hz rv vv
      rcases block_cases p a hz with ⟨b,_,rfl⟩|⟨e,rfl⟩|⟨t,i,j,g,rfl⟩
      · exact (reserve_notMem_map r b rv).elim
      · exact (hv ⟨e,(mem_patternBlock_reserve r.property).mp rv,
          (mem_patternBlock_outside.mp vv).symm⟩).elim
      rw [reserve_mem_link] at rv
      subst t
      rcases outside_mem_link.mp vv with rfl|rfl
      · exact ⟨_,g⟩
      · exact ⟨_,g.symm⟩
    obtain ⟨w,e⟩ := key
    refine ⟨w,e,fun y ey => ?_⟩
    have eq := p.eq_of_mem ey.2 e.2 (reserve_ne r v) (by simp) (by simp) (by simp) (by simp)
    have ym : y.val ∈ ({r.val,v.val,w.val} : Finset _) := by rw [← eq]; simp
    exact (outside_mem_link.mp ym).resolve_left ey.1.symm

lemma built_pack (h : Links F S τ P M) : IsPacking (assemble τ P M) := by
  have outside (v w : Outside R) (ne : v ≠ w) (b) (hb : b ∈ assemble τ P M)
      (a : v.val ∈ b) (d : w.val ∈ b) :
      (∃ q ∈ P, v ∈ q ∧ w ∈ q ∧ b = q.map (inc R)) ∨
      ∃ r, (M r).Adj v w ∧ b = {r.val,v.val,w.val} := by
    rcases mem_assemble.mp hb with ⟨q,hq,rfl⟩|⟨e,rfl⟩|⟨r,i,j,t,rfl⟩
    · exact .inl ⟨_,hq,outside_mem_map.mp a,outside_mem_map.mp d,rfl⟩
    · exact (ne ((mem_patternBlock_outside.mp a).trans (mem_patternBlock_outside.mp d).symm)).elim
    right
    rcases outside_mem_link.mp a with rfl|rfl <;> rcases outside_mem_link.mp d with rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨r,t,rfl⟩
    · exact ⟨r,t.symm,link_comm ..⟩
    · exact (ne rfl).elim
  have mixed (r : R) (v : Outside R) (b) (hb : b ∈ assemble τ P M)
      (a : r.val ∈ b) (d : v.val ∈ b) :
      (∃ e, r.val ∈ e.val ∧ τ e = v ∧ b = patternBlock τ e) ∨
      ∃ w, (M r).Adj v w ∧ b = {r.val,v.val,w.val} := by
    rcases mem_assemble.mp hb with ⟨q,_,rfl⟩|⟨e,rfl⟩|⟨t,i,j,g,rfl⟩
    · exact (reserve_notMem_map r q a).elim
    · exact .inl ⟨_,(mem_patternBlock_reserve r.property).mp a,
        (mem_patternBlock_outside.mp d).symm,rfl⟩
    rw [reserve_mem_link] at a
    subst t
    rcases outside_mem_link.mp d with rfl|rfl
    · exact .inr ⟨_,g,rfl⟩
    · exact .inr ⟨_,g.symm,link_comm ..⟩
  have unique (r : R) (v : Outside R) (b) (hb : b ∈ assemble τ P M)
      (c) (hc : c ∈ assemble τ P M) (a : r.val ∈ b) (d : v.val ∈ b)
      (f : r.val ∈ c) (g : v.val ∈ c) : b = c := by
    rcases mixed r v b hb a d with ⟨e,er,ev,rfl⟩|⟨i,hi,rfl⟩ <;>
      rcases mixed r v c hc f g with ⟨q,qr,qv,rfl⟩|⟨j,hj,rfl⟩
    · rw [τ.injective (ev.trans qv.symm)]
    · exact ((h.support _ _ _ hj).2.1 ⟨_,er,ev⟩).elim
    · exact ((h.support _ _ _ hi).2.1 ⟨_,qr,qv⟩).elim
    · obtain ⟨a,d,f⟩ := h.support _ _ _ hi
      rw [(h.perfect r a v d f).unique hi hj]
  constructor
  · intro b hb
    rcases mem_assemble.mp hb with ⟨q,hq,rfl⟩|⟨e,rfl⟩|⟨r,v,w,t,rfl⟩
    · rw [card_map,h.pack.1 q hq]
    · exact card_patternBlock τ e
    exact card_triple (reserve_ne r v) (reserve_ne r w) fun e => t.ne (Subtype.ext e)
  intro u v ne b hb c hc a d f g
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · exact (assemble_pair_reserve hu hv ne).unique ⟨hb,a,d⟩ ⟨hc,f,g⟩
  · exact unique ⟨_,hu⟩ ⟨_,hv⟩ _ hb _ hc a d f g
  · exact unique ⟨_,hv⟩ ⟨_,hu⟩ _ hb _ hc d a g f
  · let i : Outside R := ⟨u,hu⟩
    let j : Outside R := ⟨v,hv⟩
    have e : i ≠ j := fun w => ne (congrArg Subtype.val w)
    rcases outside i j e _ hb a d with ⟨q,hq,iq,jq,rfl⟩|⟨r,hr,rfl⟩ <;>
      rcases outside i j e _ hc f g with ⟨t,ht,it,jt,rfl⟩|⟨s,hs,rfl⟩
    · rw [h.pack.eq_of_mem hq ht e iq jq it jt]
    · exact ((h.avail _ _ _ hs).2 q hq ⟨iq,jq⟩).elim
    · exact ((h.avail _ _ _ hr).2 t ht ⟨it,jt⟩).elim
    · rw [h.separate _ _ _ _ hr hs]


lemma missing_eq (hs : S ⊆ R) (a : Realizes τ B) (p : IsPacking B)
    (l : Links F S τ (insidePart R B) (linkGraph R B)) (v : Outside R) :
    (holes F B v.val ∩ S).card = (missing F S τ v).card := by
  have e : (missing F S τ v).map (Function.Embedding.subtype _) = holes F B v.val ∩ S := by
    ext x
    rw [mem_map,mem_inter,mem_holes]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨_,rs,g,nf⟩ := mem_filter.mp hr
      refine ⟨⟨⟨(reserve_ne r v).symm,fun b hb h => ?_⟩,fun e => nf e.symm⟩,rs⟩
      rcases block_cases p a hb with ⟨b,_,rfl⟩|⟨q,rfl⟩|⟨t,i,j,u,rfl⟩
      · exact reserve_notMem_map r b h.2
      · exact g ⟨q,(mem_patternBlock_reserve r.property).mp h.2,(mem_patternBlock_outside.mp h.1).symm⟩
      · have eq : r = t := reserve_mem_link.mp h.2
        subst t
        exact (l.support _ _ _ u).1 rs
    · rintro ⟨h,hx⟩
      refine ⟨⟨x,hs hx⟩,mem_filter.mpr ⟨mem_univ _,hx,?_,fun e => h.2 e.symm⟩,rfl⟩
      rintro ⟨q,rq,eq⟩
      exact h.1.2 _ (a q) ⟨mem_patternBlock_outside.mpr eq.symm,(mem_patternBlock_reserve (hs hx)).mpr rq⟩
  rw [← e,card_map]

lemma balance_iff (hs : S ⊆ R) (a : Realizes τ B) (p : IsPacking B)
    (l : Links F S τ (insidePart R B) (linkGraph R B))
    (full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (freeLeave F B).Adj u v) (v : Outside R) :
    (holes F B v.val).card = 2*(holes F B v.val ∩ S).card ↔
      Nat.card ((residual F R B).neighborSet v) = (missing F S τ v).card := by
  have e : ((residual F R B).neighborFinset v).map (inc R) = holes F B v.val \ S := by
    ext x
    rw [mem_map,mem_sdiff,mem_holes]
    constructor
    · rintro ⟨w,hw,rfl⟩
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨hw,fun g => w.property (hs g)⟩
    · rintro ⟨g,hx⟩
      have out : x ∉ R := fun h => full _ h hx _ g.symm
      exact ⟨⟨x,out⟩,by rw [SimpleGraph.mem_neighborFinset]; exact g,rfl⟩
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree,← card_map (inc R),e,
    ← missing_eq hs a p l v]
  have := card_sdiff_add_card_inter (holes F B v.val) S
  omega


lemma residual_degree (hs : S ⊆ R) (h : Stage F S R B) (a : Realizes τ B) (v : Outside R) :
    Nat.card ((residual F R B).neighborSet v) = (missing F S τ v).card :=
  (balance_iff hs a h.pack (stage_links h a) h.full v).mp
    (h.balance _ (fun g => v.property (hs g)))

lemma built_avoid (hc : Clean F τ) (h : Links F S τ P M) (r : Rest F P M T) :
    F ≤ leaveGraph (assemble τ P M) := by
  intro u v g
  refine ⟨g.ne,fun b hb e => ?_⟩
  rcases mem_assemble.mp hb with ⟨q,hq,rfl⟩|⟨q,rfl⟩|⟨t,i,j,d,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp e.1
    obtain ⟨j,hj,rfl⟩ := mem_map.mp e.2
    exact (r.1 (show (induced F R).Adj i j from g)).2 _ hq ⟨hi,hj⟩
  · rcases mem_patternBlock.mp e.1 with a|a <;> rcases mem_patternBlock.mp e.2 with b|b
    · exact g.ne (a.trans b.symm)
    · subst u; exact hc.avoid ⟨_,pair_subset q b⟩ q g.symm
    · subst v; exact hc.avoid ⟨_,pair_subset q a⟩ q g
    exact hc.independent ⟨_,pair_subset q a⟩ ⟨_,pair_subset q b⟩ g
  obtain ⟨u',v'⟩ := e
  have a := (h.support _ _ _ d).2.2
  have b := (h.support _ _ _ d.symm).2.2
  have c := r.2.1 _ _ _ d
  simp only [mem_insert,mem_singleton] at u' v'
  rcases u' with rfl|rfl|rfl <;> rcases v' with rfl|rfl|rfl <;>
    first | exact g.ne rfl | exact a g | exact b g | exact c g |
      exact a g.symm | exact b g.symm | exact c g.symm

lemma built_stage (hc : Clean F τ) (hs : S ⊆ R) (h : Links F S τ P M) (r : Rest F P M T)
    (d : ∀ v, Nat.card (T.neighborSet v) = (missing F S τ v).card) :
    Stage F S R (assemble τ P M) := by
  let B := assemble τ P M
  have a : Realizes τ B := assemble_realizes τ P M 
  have p := built_pack h
  have full : ∀ u ∈ R, u ∉ S → ∀ v, ¬ (freeLeave F B).Adj u v := by
    intro u hu e v g
    by_cases hv : v ∈ R
    · exact (nice_of_good p ⟨τ,a⟩).cover _ hu _ hv g.1
    let t : R := ⟨u,hu⟩
    let w : Outside R := ⟨v,hv⟩
    have hw : w ∈ palette τ t := by
      rintro ⟨q,m,b⟩
      exact g.1.2 _ (a q) ⟨(mem_patternBlock_reserve hu).mpr m,mem_patternBlock_outside.mpr b.symm⟩
    obtain ⟨z,hz,_⟩ := h.perfect t e w hw g.2
    exact g.1.2 _ (mem_assemble.mpr (.inr (.inr ⟨t,w,z,hz,rfl⟩))) ⟨by simp [t],by simp [w]⟩
  have l : Links F S τ (insidePart R B) (linkGraph R B) := by
    unfold B
    rwa [insidePart_assemble,linkGraph_assemble]
  have eq : residual F R B = T := by
    have g := rest p a (built_avoid hc h r)
    rw [insidePart_assemble,linkGraph_assemble] at g
    ext v w
    exact (g.2.2 v w).trans (r.2.2 v w).symm
  refine ⟨p,nice_of_good p ⟨_,a⟩,?_,full,?_,built_avoid hc h r,?_,?_⟩
  · intro b hb s e g
    rcases mem_assemble.mp hb with ⟨b,_,rfl⟩|⟨q,rfl⟩|⟨t,i,j,u,rfl⟩
    · exact (reserve_notMem_map ⟨s,hs e⟩ b g).elim
    · exact big_iff _
    have st : (⟨s,hs e⟩ : R) = t := reserve_mem_link.mp g
    subst t
    exact ((h.support _ _ _ u).1 e).elim
  · intro v hv
    by_cases e : v ∈ R
    · have emp : holes F B v = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ m => full _ e hv _ (mem_holes.mp m)
      change (holes F B v).card = 2*(holes F B v ∩ S).card
      simp [emp]
    apply (balance_iff hs a p l full ⟨v,e⟩).mpr
    rw [eq]
    exact d _


  · exact fun r hr t ht v u w => congrArg Subtype.val (hc.separate ⟨r,hr⟩ ⟨t,ht⟩ v u w)
  rintro r hr v hv ⟨b,hb,gb,vb⟩
  obtain ⟨q,rfl⟩ := big_block p a hb gb
  have e := (mem_patternBlock_outside (v := ⟨v,hv⟩)).mp vb
  exact fun g => hc.avoid ⟨r,hr⟩ q (by rw [← e]; exact g)

#print axioms built_stage

end TdHost.Reserve.Return
end
end
