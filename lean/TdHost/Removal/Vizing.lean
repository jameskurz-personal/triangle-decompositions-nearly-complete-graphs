module

public import TdHost.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal.Fan
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open SimpleGraph
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] {H : SimpleGraph V}

structure Proper (H : SimpleGraph V) (p : V → V → B) : Prop where
  sym : ∀ {x y}, H.Adj x y → p x y = p y x
  inj : ∀ {x y z}, H.Adj x y → H.Adj x z → p x y = p x z → y = z

def Missing (H : SimpleGraph V) (p : V → V → B) (x : V) (b : B) :=
  ∀ y, H.Adj x y → p x y ≠ b

variable {p : V → V → B}
def chain (hp : Proper H p) (a b : B) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (p x y = a ∨ p x y = b)
  symm := by constructor; rintro x y ⟨h,e⟩; exact ⟨h.symm, by rw [← hp.sym h]; exact e⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A connected two-colour component has room for at most two ends. -/
lemma ends (hp : Proper H p) (a b : B) (C : (chain hp a b).ConnectedComponent) :
    (univ.filter fun x : C => Missing H p x b).card ≤ 2 := by
  let G := C.toSimpleGraph
  have hc := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hc
  have h : ∀ x : C, forbDeg G x + (if Missing H p x b then 1 else 0) ≤ 2 := by
    intro x
    let U := StsV4.Host.nbh G x
    have hin : Set.InjOn (fun y : C => p x y) U := by
      intro y hy z hz e
      exact Subtype.ext (hp.inj (show (chain hp a b).Adj x y from (StsV4.Host.mem_nbh (A := G) (u := x)).mp hy).1
        (show (chain hp a b).Adj x z from (StsV4.Host.mem_nbh (A := G) (u := x)).mp hz).1 e)
    let T := U.image fun y : C => p x y
    have ht : T.card = forbDeg G x := (card_image_of_injOn hin).trans (StsV4.Host.card_nbh_forb G x)
    rw [← ht]
    have sub : ∀ c ∈ T, c = a ∨ c = b := by
      intro c he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      exact (show (chain hp a b).Adj x y from (StsV4.Host.mem_nbh (A := G) (u := x)).mp hy).2
    split
    next hm =>
      have hs : T ⊆ {a} := by
        intro c he
        obtain ⟨y,hy,rfl⟩ := mem_image.mp he
        exact mem_singleton.mpr ((sub _ he).resolve_right (hm _
          (show (chain hp a b).Adj x y from (StsV4.Host.mem_nbh (A := G) (u := x)).mp hy).1))
      simpa using card_le_card hs
    next =>
      have hs : T ⊆ {a,b} := fun c he => by simpa using sub c he
      simpa using (card_le_card hs).trans (card_le_two)
  have hs := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_forbDeg,sum_boole,sum_const,card_univ,smul_eq_mul] at hs
  change Fintype.card C ≤ G.edgeFinset.card + 1 at hc
  norm_cast at hs
  omega

def flip (hp : Proper H p) (a b : B) (x u : V) : Equiv.Perm B :=
  if (chain hp a b).Reachable x u then Equiv.swap a b else 1

lemma flip_proper (hp : Proper H p) (a b : B) (x : V) :
    Proper H (fun u v => flip hp a b x u (p u v)) where
  inj _ _ e := hp.inj (by assumption) (by assumption) ((flip hp a b x _).injective e)
  sym := by
    intro u v huv
    rw [← hp.sym huv]
    by_cases h : p u v = a ∨ p u v = b
    · have e := (show (chain hp a b).Adj u v from ⟨huv,h⟩).reachable
      have he : (chain hp a b).Reachable x u ↔ (chain hp a b).Reachable x v :=
        ⟨fun t => t.trans e, fun t => t.trans e.symm⟩
      simp only [flip,he]
    · push Not at h
      simp [flip,apply_ite (fun f : Equiv.Perm B => f (p u v)),Equiv.swap_apply_of_ne_of_ne h.1 h.2]


lemma third (hp : Proper H p) {a b : B} {x y z : V}
    (hx : Missing H p x b) (hy : Missing H p y b) (hz : Missing H p z b)
    (hxy : (chain hp a b).Reachable x y) (hxz : (chain hp a b).Reachable x z)
    (hn : x ≠ y) (hm : x ≠ z) : y = z := by
  let C := (chain hp a b).connectedComponentMk x
  let u : C := ⟨x,rfl⟩
  let v : C := ⟨y,ConnectedComponent.eq.mpr hxy.symm⟩
  let w : C := ⟨z,ConnectedComponent.eq.mpr hxz.symm⟩
  by_contra hne
  have Hs : ({u,v,w} : Finset C) ⊆ univ.filter fun t : C => Missing H p t b := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,hx⟩
    · exact mem_filter.mpr ⟨mem_univ _,hy⟩
    · exact mem_filter.mpr ⟨mem_univ _,hz⟩
  have h := (card_le_card Hs).trans (ends hp a b C)
  have h1 : u ≠ v := fun e => hn (congrArg Subtype.val e)
  have h2 : u ≠ w := fun e => hm (congrArg Subtype.val e)
  have h3 : v ≠ w := fun e => hne (congrArg Subtype.val e)
  simp [h1,h2,h3] at h

structure Match (H : SimpleGraph V) (p : V → V → B) (W : Finset V) (g : V → B) : Prop where
  inj : Set.InjOn g W
  free : ∀ v ∈ W, Missing H p v (g v)

lemma Match.add {W : Finset V} {g : V → B} {x : V} {b : B}
    (m : Match H p (W.erase x) g) (h : Missing H p x b)
    (he : ∀ y ∈ W.erase x, g y ≠ b) : Match H p W (Function.update g x b) := by
  have i := m.inj
  have f := m.free
  constructor
  · intro u hu v hv e
    change u ∈ W at hu
    change v ∈ W at hv
    simp only [Function.update_apply] at e
    split at e <;> split at e <;> grind [Set.InjOn]
  · intro u hu
    rw [Function.update_apply]
    split
    next e => exact e.symm ▸ h
    next e => exact f u (mem_erase.mpr ⟨e,hu⟩)


lemma spare (hp : Proper H p) {W : Finset V} {x : V} {g : V → B} {a b : B}
    (m : Match H p (W.erase x) g) (ha : ∀ v ∈ W.erase x, g v ≠ a)
    (hb : Missing H p x b)
    (no : ¬ ∃ q : V → V → B, Proper H q ∧ ∃ f, Match H q W f) :
    ∃ y ∈ W.erase x, g y = b ∧ (chain hp a b).Reachable x y := by
  by_contra! bad
  let q := fun u v => flip hp a b x u (p u v)
  have h : Missing H q x a := by
    intro y hy
    have e : flip hp a b x x b = a := by simp [flip,Reachable.rfl]
    exact fun he => hb y hy ((flip hp a b x x).injective (he.trans e.symm))
  have m' : Match H q (W.erase x) g := by
    refine ⟨m.inj,fun v hv y hy he => m.free v hv y hy ((flip hp a b x v).injective (he.trans ?_))⟩
    unfold flip
    split
    next hr => rw [Equiv.swap_apply_of_ne_of_ne (ha v hv) (fun e => bad v hv e hr)]
    next => rfl
  exact no ⟨q,flip_proper hp a b x,_,m'.add h ha⟩

/-- Rotate the unassigned spoke. The location of each colour stays in
its original two-colour component, even after several rotations. -/
theorem augment (hp : Proper H p) {W : Finset V} {r : V} {f : V → B}
    (hr : r ∈ W) (m : Match H p (W.erase r) f)
    (hs : W.card ≤ Fintype.card B)
    (hd : ∀ x ∈ W, forbDeg H x + 2 ≤ Fintype.card B) :
    ∃ q : V → V → B, Proper H q ∧ ∃ g, Match H q W g := by
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (s := (W.erase r).image f)
    (t := univ) (card_image_le.trans_lt (by rw [card_univ]; exact (card_erase_lt_of_mem hr).trans_le hs))
  let S := W.filter fun x => ∃ g, Match H p (W.erase x) g ∧
    ∀ y ∈ W.erase x, ∃ z ∈ W.erase r, f z = g y ∧ (chain hp a (g y)).Reachable y z
  have h0 : r ∈ S := mem_filter.mpr ⟨hr,f,m,fun y hy => ⟨y,hy,rfl,Reachable.rfl⟩⟩
  by_contra no
  have step : ∀ x ∈ S, ∃ z ∈ S.erase r, x ≠ z ∧ Missing H p x (f z) ∧
      (chain hp a (f z)).Reachable x z := by
    intro x hx
    obtain ⟨hw,g,mg,hg⟩ := mem_filter.mp hx
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
      (s := insert (f x) ((StsV4.Host.nbh H x).image (p x))) (t := univ) (by
        have h1 := card_insert_le (f x) ((StsV4.Host.nbh H x).image (p x))
        have h2 : ((StsV4.Host.nbh H x).image (p x)).card ≤ (StsV4.Host.nbh H x).card := card_image_le
        have h3 := hd x hw
        rw [card_univ]
        change (StsV4.Host.nbh H x).card + 2 ≤ _ at h3
        omega)
    have hm : Missing H p x b := fun y hy e => hb (mem_insert_of_mem
      (mem_image.mpr ⟨y,StsV4.Host.mem_nbh.mpr hy,e⟩))
    have hu : ∀ y ∈ W.erase x, g y ≠ a := by
      intro y hy e
      obtain ⟨z,hz,hf,_⟩ := hg y hy
      exact ha (mem_image.mpr ⟨z,hz,hf.trans e⟩)
    obtain ⟨y,hy,rfl,hrx⟩ := spare hp mg hu hm no
    obtain ⟨z,hz,hf,hz'⟩ := hg y hy
    have hxz : x ≠ z := fun e => hb (mem_insert.mpr (.inl (hf.symm.trans (congrArg f e.symm))))
    have ey := third hp hm (mg.free y hy) (by rw [← hf]; exact m.free z hz)
      hrx (hrx.trans hz') (mem_erase.mp hy).1.symm hxz
    subst z
    refine ⟨y,mem_erase.mpr ⟨(mem_erase.mp hz).1,mem_filter.mpr ⟨(mem_erase.mp hy).2,
      Function.update g x (g y),?_,?_⟩⟩,hxz,by rw [hf]; exact hm,by rw [hf]; exact hrx⟩
    · refine Match.add ?_ hm ?_
      · exact ⟨mg.inj.mono (by grind),fun v hv => mg.free v (by grind)⟩
      · intro v hv e
        exact (mem_erase.mp (mem_erase.mp hv).2).1 (mg.inj (by grind) hy e)
    · intro v hv
      rw [Function.update_apply]
      split
      next e => subst v; exact ⟨y,hz,hf,hrx⟩
      next => exact hg v (by grind)
  choose! t ht using step
  have hi : Set.InjOn t S := by
    intro u hu v hv e
    obtain ⟨hz,hu',h1,h2⟩ := ht u hu
    obtain ⟨_,hv',h3,h4⟩ := ht v hv
    rw [← e] at hv' h3 h4
    exact third hp (m.free _ (mem_erase.mpr ⟨(mem_erase.mp hz).1,
      (mem_filter.mp (mem_erase.mp hz).2).1⟩)) h1 h3 h2.symm h4.symm hu'.symm hv'.symm
  have le : S.image t ⊆ S.erase r := image_subset_iff.mpr fun x hx => (ht x hx).1
  exact (card_erase_lt_of_mem h0).not_ge ((card_image_of_injOn hi).symm.le.trans (card_le_card le))


lemma assign [Nonempty B] (hp : Proper H p) (W : Finset V)
    (hs : W.card ≤ Fintype.card B)
    (hd : ∀ x ∈ W, forbDeg H x + 2 ≤ Fintype.card B) :
    ∃ q : V → V → B, Proper H q ∧ ∃ g, Match H q W g := by
  induction W using Finset.induction_on with
  | empty => exact ⟨p,hp,fun _ => Classical.arbitrary B,by constructor <;> simp⟩
  | @insert x W hx ih =>
    obtain ⟨q,hq,g,hg⟩ := ih ((card_le_card (subset_insert x W)).trans hs)
      (fun v hv => hd v (mem_insert_of_mem hv))
    exact augment hq (mem_insert_self _ _) (f := g) (by rwa [erase_insert hx]) hs hd

open StsV4.Host (nbh mem_nbh)
theorem vizing (G : SimpleGraph V) (D : ℕ) (hd : maxForbDeg G ≤ D) :
    ∃ p : V → V → Fin (D+1), Proper G p := by
  by_cases h : ∃ x y, G.Adj x y
  · obtain ⟨x,y,hxy⟩ := h
    let J := G.deleteIncidenceSet x
    have le : ∀ u, nbh J u ⊆ nbh G u := fun u v hv =>
      mem_nbh.mpr (G.deleteIncidenceSet_le x (mem_nbh.mp hv))
    have bound : ∀ u, (nbh G u).card ≤ D := fun u => (forbDeg_le_max G u).trans hd
    have sub : J.edgeFinset ⊂ G.edgeFinset := by
      refine ⟨edgeFinset_mono (G.deleteIncidenceSet_le x),fun h' => ?_⟩
      have e : J.Adj x y := by simpa using h' (show s(x,y) ∈ G.edgeFinset by simpa)
      exact (deleteIncidenceSet_adj.mp e).2.1 rfl
    have dec : J.edgeFinset.card < G.edgeFinset.card := card_lt_card sub
    obtain ⟨p,hp⟩ := vizing J D (maxForbDeg_le_iff.mpr fun u => (card_le_card (le u)).trans (bound u))
    have deg : ∀ u ∈ nbh G x, forbDeg J u + 2 ≤ Fintype.card (Fin (D+1)) := by
      intro u hu
      have lt : nbh J u ⊂ nbh G u := ⟨le u,fun e =>
        (deleteIncidenceSet_adj.mp (mem_nbh.mp (e (mem_nbh.mpr (mem_nbh.mp hu).symm)))).2.2 rfl⟩
      rw [Fintype.card_fin]
      exact Nat.succ_le_succ ((card_lt_card lt).trans_le (bound u))
    obtain ⟨q,hq,f,hf⟩ := assign hp (nbh G x) (by rw [Fintype.card_fin]; exact (bound x).trans (Nat.le_succ _)) deg
    refine ⟨fun u v => if u = x then f v else if v = x then f u else q u v,?_,?_⟩
    · intro u v huv
      by_cases e : u = x
      · subst u; simp [huv.ne.symm]
      by_cases e' : v = x
      · subst v; simp [e]
      simp only [ite_eq_right e,ite_eq_right e']
      exact hq.sym (deleteIncidenceSet_adj.mpr ⟨huv,e,e'⟩)
    · intro u v w huv huw he
      by_cases e : u = x
      · subst u; simp only [ite_true] at he
        exact hf.inj (mem_nbh.mpr huv) (mem_nbh.mpr huw) he
      simp only [ite_eq_right e] at he
      split at he <;> split at he
      · subst v w; rfl
      · subst v
        exact False.elim (hf.free u (mem_nbh.mpr huv.symm) w
          (deleteIncidenceSet_adj.mpr ⟨huw,e,by assumption⟩) he.symm)
      · subst w
        exact False.elim (hf.free u (mem_nbh.mpr huw.symm) v
          (deleteIncidenceSet_adj.mpr ⟨huv,e,by assumption⟩) he)
      · exact hq.inj (deleteIncidenceSet_adj.mpr ⟨huv,e,by assumption⟩)
          (deleteIncidenceSet_adj.mpr ⟨huw,e,by assumption⟩) he
  · exact ⟨fun _ _ => 0,fun _ => rfl,fun {u v w} huv => False.elim (h ⟨u,v,huv⟩)⟩
termination_by G.edgeFinset.card
decreasing_by convert dec using 1; congr!

end TdHost.Removal.Fan
end
end
