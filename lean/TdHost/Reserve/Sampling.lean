module

public import TdHost.Reserve.Grouping

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Three.TwoReserves (Blocks Big Nice hit old_big good_of_nice big_block)
variable {n k : ℕ} {R Z : Finset (Fin n)} {F : SimpleGraph (Fin n)} {B : Blocks n}
  {x : Fin n}

/-- Z is a protected set. In the second sampling it includes the old
reserve's exceptional points. -/
structure Placed (F : SimpleGraph (Fin n)) (B : Blocks n) (Z R : Finset (Fin n)) : Prop where
  nice : Nice R B
  sep : ∀ r ∈ R, ∀ s ∈ R, ∀ v, F.Adj r v → F.Adj s v → r = s
  far : ∀ r ∈ R, ∀ v ∉ R, hit R B v → ¬F.Adj r v
  clear : ∀ v ∈ Z, v ∉ R ∧ ¬hit R B v ∧ ∀ r ∈ R, ¬F.Adj r v

lemma Placed.clean (h : Placed F B Z R) (e : leaveGraph B = F)
    {τ : ReservePattern R} (a : Realizes τ B) : Clean F τ := by
  refine ⟨fun r s => by rw [← e]; exact h.nice.cover _ r.property _ s.property,
    fun r s v p q => Subtype.ext (h.sep _ r.property _ s.property _ p q),?_⟩
  intro r q
  exact h.far _ r.property _ (τ q).property
    ⟨_,a q,Three.TwoReserves.big_iff q,mem_insert_self ..⟩

def marked (F : SimpleGraph (Fin n)) (B : Blocks n) (Z R : Finset (Fin n)) :=
  univ.filter fun v => v ∉ R ∧ (v ∈ Z ∨ hit R B v ∨ ∃ r ∈ R, F.Adj r v)

structure Fresh (F : SimpleGraph (Fin n)) (B : Blocks n) (Z R : Finset (Fin n))
    (x : Fin n) : Prop where
  out : x ∉ R
  free : x ∉ marked F B Z R
  near : ∀ v ∈ marked F B Z R, ¬ F.Adj x v
  third : ∀ v ∈ marked F B Z R, ∀ b ∈ B, x ∈ b → v ∈ b → ∀ r ∈ R, r ∉ b

lemma extend (p : IsPacking B) (eq : leaveGraph B = F)
    (h : Placed F B Z R) (g : Fresh F B Z R x) : Placed F B Z (insert x R) := by
  have old (r) (hr : r ∈ R) : ¬F.Adj r x := fun a =>
    g.free (mem_filter.mpr ⟨mem_univ _,g.out,.inr (.inr ⟨r,hr,a⟩)⟩)
  have fresh (v) (hv : v ∈ marked F B Z R) (b) (hb : b ∈ B)
      (gb : Big (insert x R) b) (vb : v ∈ b) (xb : x ∈ b) : False := by
    obtain ⟨u,ub,ur,w,wb,wr,ne⟩ := gb
    have e := g.third v hv _ hb xb vb
    exact ne (((mem_insert.mp ur).resolve_right (fun a => e _ a ub)).trans
      ((mem_insert.mp wr).resolve_right (fun a => e _ a wb)).symm)
  have nh : ¬hit R B x := fun a =>
    g.free (mem_filter.mpr ⟨mem_univ _,g.out,.inr (.inl a)⟩)
  have avoid (v) (_hv : v ∉ insert x R) (hv' : hit (insert x R) B v)
      (hm : v ∈ marked F B Z R) : hit R B v := by
    obtain ⟨b,hb,gb,vb⟩ := hv'
    exact ⟨b,hb,old_big gb (fresh v hm b hb gb vb),vb⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro u hu v hv
    rw [eq]
    rcases mem_insert.mp hu with rfl|a <;> rcases mem_insert.mp hv with rfl|b
    · exact F.loopless.irrefl _
    · exact fun e => old _ b e.symm
    · exact old _ a
    rw [← eq]
    exact h.nice.cover _ a _ b
  · intro b hb sub
    by_cases e : x ∈ b
    · obtain ⟨u,ub,ux⟩ := exists_mem_ne (by rw [p.1 b hb]; norm_num : 1 < b.card) x
      obtain ⟨v,vx,vu,a⟩ := exists_third (p.1 b hb) ux.symm e ub
      have vb : v ∈ b := by rw [a]; simp
      exact nh ⟨b,hb,⟨u,ub,(mem_insert.mp (sub ub)).resolve_left ux,
        v,vb,(mem_insert.mp (sub vb)).resolve_left vx,vu.symm⟩,e⟩
    exact h.nice.thin _ hb fun _ w => (mem_insert.mp (sub w)).resolve_left fun a => e (a ▸ w)
  · intro z hz b hb c hc gb gc zb zc
    have zx : x ≠ z := by rintro rfl; exact hz (mem_insert_self ..)
    have zr : z ∉ R := fun w => hz (mem_insert_of_mem w)
    have m (a : hit R B z) : z ∈ marked F B Z R :=
      mem_filter.mpr ⟨mem_univ _,zr,.inr (.inl a)⟩
    by_cases xb : x ∈ b <;> by_cases xc : x ∈ c
    · exact p.eq_of_mem hb hc zx xb zb xc zc
    · exact (fresh _ (m ⟨c,hc,old_big gc xc,zc⟩) _ hb gb zb xb).elim
    · exact (fresh _ (m ⟨b,hb,old_big gb xb,zb⟩) _ hc gc zc xc).elim
    exact h.nice.uniq z zr _ hb _ hc (old_big gb xb) (old_big gc xc) zb zc
  · have dis (r) (hr : r ∈ R) (v) (a : F.Adj r v) : ¬F.Adj x v :=
      g.near v (mem_filter.mpr ⟨mem_univ _,fun hv => h.nice.cover _ hr _ hv (by rwa [eq]),
        .inr (.inr ⟨r,hr,a⟩)⟩)
    intro r hr s hs v a b
    rcases mem_insert.mp hr with rfl|u <;> rcases mem_insert.mp hs with rfl|w
    · rfl
    · exact (dis _ w _ b a).elim
    · exact (dis _ u _ a b).elim
    exact h.sep _ u _ w _ a b
  · intro r hr v hv a b
    have vr : v ∉ R := fun w => hv (mem_insert_of_mem w)
    rcases mem_insert.mp hr with rfl|u
    · obtain ⟨c,hc,gc,vc⟩ := a
      have xc : r ∉ c := fun xc => (show (leaveGraph B).Adj r v by rwa [eq]).2 c hc ⟨xc,vc⟩
      exact g.near _ (mem_filter.mpr ⟨mem_univ _,vr,.inr (.inl ⟨c,hc,old_big gc xc,vc⟩)⟩) b
    exact h.far _ u v vr (avoid v hv a (mem_filter.mpr ⟨mem_univ _,vr,.inr (.inr ⟨r,u,b⟩)⟩)) b
  intro v hv
  obtain ⟨a,b,c⟩ := h.clear v hv
  have m : v ∈ marked F B Z R := mem_filter.mpr ⟨mem_univ _,a,.inl hv⟩
  have e : v ∉ insert x R := fun f => g.free (((mem_insert.mp f).resolve_right a) ▸ m)
  exact ⟨e,fun u => b (avoid v e u m),fun r hr => (mem_insert.mp hr).elim
    (fun w => w.symm ▸ g.near v m) (c _)⟩

lemma marked_bound (p : IsPacking B) (h : Placed F B Z R)
    (hm : maxForbDeg F ≤ 2*k) (hz : Z.card ≤ 12*k^2) (hr : R.card ≤ 3*k) :
    (marked F B Z R).card ≤ 27*k^2 := by
  obtain ⟨τ,a⟩ := good_of_nice p h.nice
  have sub : marked F B Z R ⊆ Z ∪ ((univ.map τ).map (inc R)) ∪ R.biUnion (Host.nbh F) := by
    intro v hv
    obtain ⟨_,vr,b | ⟨c,hc,gc,vc⟩ | ⟨r,u,w⟩⟩ := mem_filter.mp hv
    · exact mem_union_left _ (mem_union_left _ b)
    · obtain ⟨e,rfl⟩ := big_block p a hc gc
      have t := (mem_patternBlock_outside (v := ⟨v,vr⟩)).mp vc
      exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨τ e,
        mem_map.mpr ⟨e,mem_univ _,rfl⟩,congrArg Subtype.val t.symm⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,u,Host.mem_nbh.mpr w⟩)
  have b := Colour.Disjoint.unions (U := R) (f := Host.nbh F) (m := 2*k)
    (fun r _ => maxForbDeg_le_iff.mp hm r)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply (Nat.add_le_add (card_union_le ..) b).trans
  rw [card_map,card_map,card_univ,Fintype.card_coe,card_powersetCard]
  calc
    _ ≤ 12*k^2 + (3*k)^2 + 3*k*(2*k) := by
      have := Nat.choose_le_pow R.card 2
      gcongr
      exact this.trans (by gcongr)
    _ = _ := by ring

lemma many_fresh (p : IsPacking B) (h : Placed F B Z R)
    (hm : maxForbDeg F ≤ 2*k) (hz : Z.card ≤ 12*k^2) (hr : R.card ≤ 3*k) (hk : 1 ≤ k) :
    n ≤ (univ.filter (Fresh F B Z R)).card + 165*k^3 := by
  let T (v : Outside R) (r : R) :=
    univ.filter fun x => x ≠ v.val ∧ x ≠ r.val ∧ ∃ b ∈ B, x ∈ b ∧ v.val ∈ b ∧ r.val ∈ b
  have small (v : Outside R) (r : R) : (T v r).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨_,xv,xr,b,hb,xb,vb,rb⟩ := mem_filter.mp hx
    obtain ⟨_,yv,yr,c,hc,yc,vc,rc⟩ := mem_filter.mp hy
    have eq := p.eq_of_mem hb hc (reserve_ne r v) rb vb rc vc
    subst c
    have e : ({r.val,v.val,x} : Finset _) = b :=
      eq_of_subset_of_card_le (insert_subset rb (insert_subset vb (singleton_subset_iff.mpr xb)))
        (by rw [p.1 b hb,card_triple (reserve_ne r v) xr.symm xv.symm])
    rw [← e] at yc
    exact (mem_singleton.mp ((mem_insert.mp ((mem_insert.mp yc).resolve_left yr)).resolve_left yv)).symm

  let D (v : Outside R) := {v.val} ∪ Host.nbh F v.val ∪ univ.biUnion (T v)
  have bd (v) : (D v).card ≤ 1+2*k+R.card := by
    have a := Colour.Disjoint.unions (U := univ) (f := T v) (m := 1) (fun r _ => small _ r)
    rw [card_univ,Fintype.card_coe,mul_one] at a
    exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (by simp) (maxForbDeg_le_iff.mp hm _))) a)
  let A := (marked F B Z R).attach
  let f := fun v : marked F B Z R => D ⟨v.val,(mem_filter.mp v.property).2.1⟩
  have u := Colour.Disjoint.unions (U := A) (f := f) (m := 1+2*k+R.card) (fun _ _ => bd _)
  dsimp [A] at u
  rw [card_attach] at u
  have sub : univ ⊆ (univ.filter (Fresh F B Z R)) ∪ (R ∪ A.biUnion f) := by
    intro x _
    by_cases b : x ∈ R ∪ A.biUnion f
    · exact mem_union_right _ b
    have xr : x ∉ R := fun a => b (mem_union_left _ a)
    have out (v) (hv : v ∈ marked F B Z R) : x ∉ f ⟨v,hv⟩ :=
      fun a => b (mem_union_right _ (mem_biUnion.mpr ⟨⟨v,hv⟩,mem_attach ..,a⟩))
    have ne (v) (hv : v ∈ marked F B Z R) : x ≠ v :=
      fun eq => out v hv (mem_union_left _ (mem_union_left _ (mem_singleton.mpr eq)))
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,xr,fun a => ne x a rfl,?_,?_⟩)
    · exact fun v hv a => out v hv (mem_union_left _ (mem_union_right _ (Host.mem_nbh.mpr a.symm)))
    intro v hv c hc xc vc r hr rc
    exact out v hv (mem_union_right _ (mem_biUnion.mpr ⟨⟨r,hr⟩,mem_univ _,
      mem_filter.mpr ⟨mem_univ _,ne v hv,fun w => xr (w.symm ▸ hr),c,hc,xc,vc,rc⟩⟩))
  have b := (card_le_card sub).trans (card_union_le ..)
  rw [card_univ,Fintype.card_fin] at b
  apply b.trans
  apply Nat.add_le_add_left
  apply (card_union_le ..).trans
  apply (Nat.add_le_add hr u).trans
  have a := marked_bound p h hm hz hr
  calc
    _ ≤ 3*k^3 + 27*k^2*(6*k) := by
      have j : k ≤ k^3 := Nat.le_self_pow (by decide) _
      gcongr
      omega
    _ = _ := by ring

#print axioms extend
#print axioms many_fresh

end TdHost.Reserve
end
end
