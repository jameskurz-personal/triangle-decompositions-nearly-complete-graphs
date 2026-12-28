module

public import TdHost.Removal.Exact
public import TdHost.Removal.Vizing

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open StsV4.Host (one one_adj bump nbh mem_nbh)
open StsV4.Local (meanDeg degSum)
open LocalLaw (edges common pairCoeff freeProb)
variable {N k : ℕ} {G F : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N}

variable {b : Fin N → ℕ} {l : List (Step N)} {C : ℝ}

structure Stage (F : SimpleGraph (Fin N)) (d : Fin N → ℕ) (G : SimpleGraph (Fin N))
    (b : Fin N → ℕ) : Prop where
  sub : G ≤ F
  eq : delta G b = delta F d

lemma Stage.bounds (h : Stage F d G b) (v : Fin N) :
    d v ≤ b v ∧ b v ≤ d v + maxForbDeg F := by
  have e := congrFun h.eq v
  unfold delta at e
  have le : forbDeg G v ≤ forbDeg F v := card_le_card (show nbh G v ⊆ nbh F v from
    fun _ hx => mem_nbh.mpr (h.sub (mem_nbh.mp hx)))
  have := forbDeg_le_max F v
  omega

lemma Stage.max (h : Stage F d G b) : maxForbDeg G ≤ maxForbDeg F :=
  maxForbDeg_le_iff.mpr fun v => le_trans (card_le_card (show nbh G v ⊆ nbh F v from
    fun _ hx => mem_nbh.mpr (h.sub (mem_nbh.mp hx)))) (forbDeg_le_max F v)

lemma Run.all (r : Run G b l) (h : Stage F d G b) :
    ∀ s ∈ l, Stage F d s.G s.d := by
  induction r with
  | nil => simp
  | cons ne fresh _ ih =>
    have ht := Stage.mk (le_sup_left.trans h.sub) ((preserve ne fresh).symm.trans h.eq)
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact ht
    exact ih ht s hs

def Spread (F : SimpleGraph (Fin N)) (C : ℝ) :=
  ∀ u v, (forbDeg F u:ℝ) - forbDeg F v ≤ C

def Balanced (d b : Fin N → ℕ) (C : ℝ) :=
  ∀ u v, (b u:ℝ) - d u - ((b v:ℝ) - d v) ≤ C + 2

variable {p : Fin N → Fin N → Fin (maxForbDeg F + 1)}

/-- The two inequalities permit a partially processed colour class. -/
lemma balance (hp : Fan.Proper F p) (hs : Spread F C) (h : Stage F d G b)
    (q : ℕ) (hq : q ≤ maxForbDeg F)
    (lo : ∀ u v, G.Adj u v → q ≤ (p u v).val)
    (hi : ∀ u v, F.Adj u v → ¬G.Adj u v → (p u v).val ≤ q) :
    Balanced d b C := by
  have inj : ∀ u, Set.InjOn (fun v => (p u v).val) (nbh F u) := by
    intro u v hv w hw e
    exact hp.inj (mem_nbh.mp hv) (mem_nbh.mp hw) (Fin.ext e)
  have sub : ∀ u, nbh G u ⊆ nbh F u := fun _ _ hx => mem_nbh.mpr (h.sub (mem_nbh.mp hx))
  intro u v
  have top : forbDeg F u - forbDeg G u ≤ q+1 := by
    change (nbh F u).card - (nbh G u).card ≤ _
    have inj' : Set.InjOn (fun v => (p u v).val) ↑(nbh F u \ nbh G u : Finset (Fin N)) :=
      (inj u).mono (fun _ he => (mem_sdiff.mp he).1)
    rw [← card_sdiff_of_subset (sub u),← card_image_of_injOn inj']
    apply le_trans _ (card_range (q+1)).le
    apply card_le_card
    apply image_subset_iff.mpr
    intro w hw
    simp only [mem_sdiff,mem_nbh] at hw
    exact mem_range.mpr (Nat.lt_succ_of_le (hi u w hw.1 hw.2))
  have bot : forbDeg G v ≤ maxForbDeg F + 1 - q := by
    change (nbh G v).card ≤ _
    have inj' : Set.InjOn (fun w => (p v w).val) (nbh G v) := (inj v).mono (fun _ hx => sub v hx)
    rw [← card_image_of_injOn inj']
    apply le_trans _ (Nat.card_Ico q (maxForbDeg F+1)).le
    apply card_le_card
    exact image_subset_iff.mpr fun w hw => mem_Ico.mpr ⟨lo v w (mem_nbh.mp hw),(p v w).isLt⟩
  have hu := congrFun h.eq u
  have hv := congrFun h.eq v
  unfold delta at hu hv
  have h1 : (b u:ℝ) ≤ d u + q + 1 := by exact_mod_cast (by omega : b u ≤ d u + q + 1)
  have h2 : (d v:ℝ) + forbDeg F v + q ≤ b v + maxForbDeg F + (1:ℝ) := by
    exact_mod_cast (by omega : d v + forbDeg F v + q ≤ b v + maxForbDeg F + 1)
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup univ ⟨v,mem_univ _⟩ (forbDeg F)
  have h3 : (maxForbDeg F:ℝ) - forbDeg F v ≤ C := by rw [maxForbDeg,hw]; exact hs w v
  linarith

theorem ordered {G : SimpleGraph (Fin N)} {b : Fin N → ℕ} (hp : Fan.Proper F p) (hs : Spread F C) (h : Stage F d G b)
    (ord : ∀ u v, F.Adj u v → ¬G.Adj u v → ∀ x y, G.Adj x y → p u v ≤ p x y) :
    ∃ l, Run G b l ∧ ∀ s ∈ l, Balanced d s.d C := by
  let E := univ.filter fun x : Fin N × Fin N => G.Adj x.1 x.2
  by_cases he : E.Nonempty
  · obtain ⟨⟨x,y⟩,hxy,hm⟩ := exists_min_image E (fun z => p z.1 z.2) he
    have xy : G.Adj x y := (mem_filter.mp hxy).2
    let J := G.deleteEdges {s(x,y)}
    have iff : ∀ u v, J.Adj u v ↔ G.Adj u v ∧ s(u,v) ≠ s(x,y) := by
      intro u v; simp [J,SimpleGraph.deleteEdges_adj]
    have no : ¬J.Adj x y := fun he => ((iff x y).mp he).2 rfl
    have eq : G = J ⊔ one x y := by
      ext u v
      rw [SimpleGraph.sup_adj,one_adj xy.ne,iff]
      exact ⟨fun huv => or_iff_not_imp_right.mpr fun ne => ⟨huv,ne⟩,
        fun t => t.elim And.left fun e => (StsV4.Host.adj_iff_of_pair G e).mpr xy⟩
    have hj : Stage F d J (bump b x y) :=
      ⟨fun u v huv => h.sub ((iff u v).mp huv).1,
        by rw [← preserve xy.ne no,← eq,h.eq]⟩
    have lo : ∀ u v, J.Adj u v → p x y ≤ p u v :=
      fun u v huv => hm (u,v) (mem_filter.mpr ⟨mem_univ _,((iff u v).mp huv).1⟩)
    have hi : ∀ u v, F.Adj u v → ¬J.Adj u v → p u v ≤ p x y := by
      intro u v huv hh
      by_cases z : G.Adj u v
      · have e : s(u,v) = s(x,y) := by by_contra hn; exact hh ((iff u v).mpr ⟨z,hn⟩)
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact le_rfl
        · exact (hp.sym huv).le
      exact ord u v huv z x y xy
    have dec : M J < M G := by rw [eq,count_add xy.ne no]; omega
    obtain ⟨l,r,hl⟩ := ordered hp hs hj (fun u v a z i j e => (hi u v a z).trans (lo i j e))
    refine ⟨⟨J,bump b x y,x,y⟩ :: l,by rw [eq]; exact Run.cons xy.ne no r,?_⟩
    intro s ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact balance hp hs hj (p x y).val (Nat.le_of_lt_succ (p x y).isLt) lo hi
    exact hl s ht
  · have e : G = ⊥ := by
      ext x y
      exact iff_false_intro fun hxy => he ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
    subst G; exact ⟨[],.nil b,by simp⟩
termination_by M G
decreasing_by exact dec

theorem balanced_order (hs : Spread F C) (d : Fin N → ℕ) :
    ∃ l, Run F d l ∧ ∀ s ∈ l, Balanced d s.d C := by
  obtain ⟨p,hp⟩ := Fan.vizing F _ le_rfl
  exact ordered hp hs ⟨le_rfl,rfl⟩ (fun _ _ h hn => False.elim (hn h))

end TdHost.Removal
end
end
