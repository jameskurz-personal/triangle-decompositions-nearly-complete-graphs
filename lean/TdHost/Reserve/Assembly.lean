module

public import TdHost.Reserve.Average
public import StsV4.Three.TwoReserves

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Three.TwoReserves (covered)
open Three.Exchangeable (G Split groupGraph)
variable {n k : ℕ} {R : Finset (Fin n)} {F : SimpleGraph (Fin n)}
  {τ : ReservePattern R} {B : Finset (Finset (Fin n))}
  {P : Finset (Finset (Outside R))} {M : R → G R}

structure Links (F : SimpleGraph (Fin n)) (τ : ReservePattern R)
    (P : Finset (Finset (Outside R))) (M : R → G R) : Prop where
  pack : IsPacking P
  avail : ∀ r v w, (M r).Adj v w → (leaveGraph P).Adj v w
  separate : ∀ r t v w, (M r).Adj v w → (M t).Adj v w → r = t
  support : ∀ r v w, (M r).Adj v w → ¬F.Adj r v ∧ v ∈ palette τ r
  perfect : ∀ r : R, ∀ v : Outside R, ¬F.Adj r v → v ∈ palette τ r → ∃! w, (M r).Adj v w
  disjoint : ∀ r v w, (M r).Adj v w → ¬F.Adj v w
  union : ∀ v w, (leaveGraph P).Adj v w ↔ F.Adj v w ∨ ∃ r, (M r).Adj v w

lemma links_of_realized (p : IsPacking B) (eq : leaveGraph B = F) (a : Realizes τ B) :
    Links F τ (insidePart R B) (linkGraph R B) := by
  have out := Three.TwoReserves.rest p a
  refine ⟨insidePart_isPacking p,?_,?_,?_,?_,?_,?_⟩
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
    refine ⟨fun g => (show (leaveGraph B).Adj r.val v.val by rwa [eq]).2 _ e.2 ⟨by simp,by simp⟩,?_⟩
    rintro ⟨q,rq,eq⟩
    have b := p.eq_of_mem e.2 (a q) (reserve_ne r v) (by simp) (by simp)
      ((mem_patternBlock_reserve r.property).mpr rq) (mem_patternBlock_outside.mpr eq.symm)
    have wm : w.val ∈ patternBlock τ q := by rw [← b]; simp
    exact e.1 (eq.symm.trans (mem_patternBlock_outside.mp wm).symm)
  · intro r v hr hv
    obtain ⟨z,_,_,hz⟩ := covered p (reserve_ne r v) (by rwa [eq])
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


  · intro r v w t
    rw [← eq]
    exact fun g => g.2 _ t.2 ⟨by simp,by simp⟩
  · intro v w
    rw [← eq]
    change _ ↔ (Three.TwoReserves.residual R B).Adj v w ∨ _
    rw [out]
    constructor
    · intro u
      by_cases g : ∃ r, (linkGraph R B r).Adj v w
      · exact .inr g
      exact .inl ⟨u,g⟩
    rintro (u | ⟨r,ne,hb⟩)
    · exact u.1
    refine ⟨ne,fun b hp e => reserve_notMem_map r b ?_⟩
    rw [p.eq_of_mem (mem_insidePart.mp hp) hb (fun g => ne (Subtype.ext g))
      (outside_mem_map.mpr e.1) (outside_mem_map.mpr e.2) (by simp) (by simp)]
    exact mem_insert_self ..

lemma built_pack (h : Links F τ P M) : IsPacking (assemble τ P M) := by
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
    · exact ((h.support _ _ _ hj).2 ⟨_,er,ev⟩).elim
    · exact ((h.support _ _ _ hi).2 ⟨_,qr,qv⟩).elim
    · obtain ⟨a,d⟩ := h.support _ _ _ hi
      rw [(h.perfect r v a d).unique hi hj]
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



theorem built_leave (hc : Clean F τ) (h : Links F τ P M) :
    leaveGraph (assemble τ P M) = F := by
  have mixed (r : R) (v : Outside R) :
      (leaveGraph (assemble τ P M)).Adj r.val v.val ↔ F.Adj r v := by
    constructor
    · intro e
      by_contra nf
      by_cases a : v ∈ palette τ r
      · obtain ⟨w,t,_⟩ := h.perfect r v nf a
        exact e.2 _ (mem_assemble.mpr (.inr (.inr ⟨r,v,w,t,rfl⟩))) ⟨by simp,by simp⟩
      have g : v ∈ missed τ r := not_not.mp a
      obtain ⟨q,rq,vq⟩ := g
      exact e.2 _ (assemble_realizes τ P M q) ⟨(mem_patternBlock_reserve r.property).mpr rq,
        mem_patternBlock_outside.mpr vq.symm⟩
    · intro e
      refine ⟨e.ne,?_⟩
      rintro b hb ⟨a,d⟩
      rcases mem_assemble.mp hb with ⟨q,_,rfl⟩|⟨q,rfl⟩|⟨t,i,j,g,rfl⟩
      · exact reserve_notMem_map r _ a
      · have := mem_patternBlock_outside.mp d
        subst v
        exact hc.avoid r q e
      rw [reserve_mem_link] at a
      subst t
      rcases outside_mem_link.mp d with rfl | rfl
      · exact (h.support _ _ _ g).1 e
      exact (h.support _ _ _ g.symm).1 e
  have out := Three.TwoReserves.rest (built_pack h) (assemble_realizes τ P M)
  rw [insidePart_assemble,linkGraph_assemble] at out
  ext u v
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · refine ⟨fun e => ?_,fun g => (hc.independent ⟨u,hu⟩ ⟨v,hv⟩ g).elim⟩
    obtain ⟨b,⟨hb,p⟩,_⟩ := assemble_pair_reserve (τ := τ) (P := P) (M := M) hu hv e.1
    exact (e.2 b hb p).elim
  · exact mixed ⟨u,hu⟩ ⟨v,hv⟩
  · rw [SimpleGraph.adj_comm,F.adj_comm]
    exact mixed ⟨v,hv⟩ ⟨u,hu⟩
  · have g := out ⟨u,hu⟩ ⟨v,hv⟩
    rw [h.union] at g
    refine g.trans ⟨fun a => a.1.resolve_right a.2,fun a => ⟨.inl a,?_⟩⟩
    rintro ⟨r,t⟩
    exact h.disjoint _ _ _ t a

abbrev Full (F : SimpleGraph (Fin n)) (τ : ReservePattern R) :=
  {x : Finset (Finset (Outside R)) × (R → G R) // Links F τ x.1 x.2}

abbrev Realized (F : SimpleGraph (Fin n)) (τ : ReservePattern R) :=
  {B : Finset (Finset (Fin n)) // PalomarTdHost.IsTriangleDecomp Fᶜ B ∧ Realizes τ B}

lemma decomp_leave : PalomarTdHost.IsTriangleDecomp Fᶜ B ↔ IsPacking B ∧ leaveGraph B = F := by
  rw [isTriangleDecomp_iff]
  refine and_congr_right fun _ => ⟨fun ⟨a,b⟩ => ?_,fun e => ?_⟩
  · ext u v
    constructor
    · intro t
      by_contra g
      have w : (freeLeave F B).Adj u v := ⟨t,g⟩
      rw [b] at w
      exact w
    exact fun t => ⟨t.ne,fun b hb e => a b hb u e.1 v e.2 t⟩
  · rw [← e]
    exact ⟨fun b hb u hu v hv g => g.2 b hb ⟨hu,hv⟩,by
      ext; simp [freeLeave,Local.freeLeave]⟩

def splitRealized (hc : Clean F τ) : Realized F τ ≃ Full F τ where
  toFun x := ⟨(insidePart R x.val,linkGraph R x.val),
    links_of_realized (decomp_leave.mp x.property.1).1 (decomp_leave.mp x.property.1).2 x.property.2⟩
  invFun x := ⟨assemble τ x.val.1 x.val.2,decomp_leave.mpr
    ⟨built_pack x.property,built_leave hc x.property⟩,assemble_realizes _ _ _⟩
  left_inv x := Subtype.ext (assemble_parts (decomp_leave.mp x.property.1).1 x.property.2)
  right_inv _ := Subtype.ext (Prod.ext insidePart_assemble linkGraph_assemble)

#print axioms built_leave
#print axioms splitRealized

end TdHost.Reserve
end
end
