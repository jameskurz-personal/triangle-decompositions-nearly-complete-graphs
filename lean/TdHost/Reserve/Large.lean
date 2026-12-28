module

public import TdHost.Reserve.At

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

open Three.Exchangeable (Split G groupGraph)
open Three.TwoReserves (last last_sub in_last last_card)
open Colour.Palette (IsColouring Colouring)

variable (s : Split R k) (t : ReservePattern R) (hc : Clean F t)

lemma matching_inj {a b : PairPaint F s t} (e : a.1.val.2 = b.1.val.2)
    (g : matching s t a = matching s t b) : a = b := by
  have eq (i) : raw s t a i = raw s t b i := by
    funext j
    rw [← at_pair,← at_pair,g]
  have f₀ : a.2.1.val = b.2.1.val := eq 0
  have f₁ : a.2.2.val = b.2.2.val := eq 1
  have edge (i) (hi : i ≠ (2 : Fin 3)) : a.1.val.1.val i = b.1.val.1.val i := by
    ext v w
    rw [(valid_raw s t a i hi).1,(valid_raw s t b i hi).1,eq i]
  have E : a.1 = b.1 := by
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_)) e)
    by_cases h : i = 2
    · subst i
      have q : project first a.1 = project first b.1 := by
        apply Subtype.ext
        funext i
        cases i
        · exact edge 0 (by decide)
        exact edge 1 (by decide)
      rw [← Reserve.rest first,← Reserve.rest first,q,e]
    exact edge _ h
  rcases a with ⟨u,y⟩
  rcases b with ⟨v,z⟩
  change u = v at E
  subst v
  exact congrArg (Sigma.mk u) (Prod.ext (Subtype.ext f₀) (Subtype.ext f₁))

lemma large_inj : Function.Injective (large_map s t hc) := by
  intro a b e
  have p := congrArg (fun u : At F (last s) t => insidePart R u.val) e
  have m := congrArg (fun u : At F (last s) t => linkGraph R u.val) e
  simp only [large_map,insidePart_assemble,linkGraph_assemble] at p m
  exact matching_inj s t p m

lemma large_sur : Function.Surjective (large_map s t hc) := by
  rintro ⟨B,h,a⟩
  have l := stage_links h a
  have r := rest h.pack a h.avoid
  have d := residual_degree (last_sub s) h a
  let M := linkGraph R B
  let P := insidePart R B
  have val (i : Fin 3) (hi : i ≠ 2) :
      IsColouring (groups F t s i) (groupGraph s M i) (fun j => M (s (i,j))) := by
    refine ⟨fun _ _ => Iff.rfl,fun _ _ _ _ u v => congrArg Prod.snd
      (s.injective (l.separate _ _ _ _ u v)),fun _ _ _ g => mem_filter.mpr
        ⟨mem_univ _,(l.support _ _ _ g).2⟩,?_⟩
    intro j v hv
    exact l.perfect _ (mt (in_last ..).mp hi) _ (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2
  let T : Fin 3 → G R := fun i => if i = 2 then residual F R B else groupGraph s M i
  have em (v w) (g : ∃ u, (M u).Adj v w) :
      (T 0).Adj v w ∨ (T 1).Adj v w := by
    obtain ⟨u,b⟩ := g
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective u
    have hi := (l.support _ _ _ b).1
    rw [in_last] at hi
    fin_cases i
    · exact .inl ⟨j,b⟩
    · exact .inr ⟨j,b⟩
    · exact (hi rfl).elim
  have part : Gap.IsTuple (induced F R) (degrees (groups F t s)) T := by
    refine ⟨?_,?_,?_⟩
    · intro i v
      by_cases hi : i = 2
      · subst i
        have b := d v
        rw [card_nbh,missing_last] at b
        exact b
      rw [show T i = groupGraph s M i by simp [T,hi]]
      exact degree_of_colouring (val i hi) v
    · intro i j ne v w u g
      by_cases hi : i = 2 <;> by_cases hj : j = 2
      · exact ne (hi.trans hj.symm)
      · subst i
        rw [show T j = groupGraph s M j by simp [T,hj]] at g
        obtain ⟨b,c⟩ := g
        exact ((r.2.2 v w).mp u).2 ⟨_,c⟩
      · subst j
        rw [show T i = groupGraph s M i by simp [T,hi]] at u
        obtain ⟨b,c⟩ := u
        exact ((r.2.2 v w).mp g).2 ⟨_,c⟩
      · rw [show T i = groupGraph s M i by simp [T,hi]] at u
        rw [show T j = groupGraph s M j by simp [T,hj]] at g
        obtain ⟨b,c⟩ := u
        obtain ⟨z,e⟩ := g
        exact ne (congrArg Prod.fst (s.injective (l.separate _ _ _ _ c e)))
    intro i v w g
    by_cases hi : i = 2
    · subst i; exact ((r.2.2 v w).mp g).1.2
    rw [show T i = groupGraph s M i by simp [T,hi]] at g
    obtain ⟨j,c⟩ := g
    exact r.2.1 _ _ _ c
  have eqP : leaveGraph P = Gap.uni (induced F R) T := by
    ext v w
    constructor
    · intro u
      by_cases nf : F.Adj v w
      · exact .inl nf
      by_cases e : ∃ z, (M z).Adj v w
      · exact .inr ((em _ _ e).elim (fun g => ⟨0,g⟩) (fun g => ⟨1,g⟩))
      exact .inr ⟨2,(r.2.2 v w).mpr ⟨⟨u,nf⟩,e⟩⟩
    rintro (f | ⟨i,g⟩)
    · exact r.1 f
    by_cases hi : i = 2
    · subst i; exact ((r.2.2 v w).mp g).1.1
    rw [show T i = groupGraph s M i by simp [T,hi]] at g
    obtain ⟨j,c⟩ := g
    exact l.avail _ _ _ c
  let q : PairPaint F s t :=
    ⟨⟨(⟨T,part⟩,P),l.pack,eqP⟩,⟨_,val 0 (by decide)⟩,⟨_,val 1 (by decide)⟩⟩
  have eq : matching s t q = M := by
    funext z
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective z
    rw [at_pair]
    fin_cases i
    · rfl
    · rfl
    · ext v w
      change False ↔ (M (s (2,j))).Adj v w
      exact ⟨False.elim,fun u => (l.support _ _ _ u).1 ((in_last ..).mpr rfl)⟩
  refine ⟨q,Subtype.ext ?_⟩
  change assemble t (insidePart R B) (matching s t q) = B
  rw [eq]
  exact assemble_parts h.pack a

include hc in
theorem large_count : (Fintype.card (At F (last s) t):ℝ) =
    two (induced F R) (groups F t s) := by
  rw [← Nat.card_eq_fintype_card,← Nat.card_congr
    (Equiv.ofBijective (large_map s t hc) ⟨large_inj s t hc,large_sur s t hc⟩),Nat.card_sigma,two_eq]
  simp only [Nat.card_prod,Nat.cast_sum,Nat.cast_mul,Colour.Palette.col]

#print axioms large_count

end TdHost.Reserve.Return
end
end
