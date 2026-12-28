module

public import TdHost.Evaluation.Parameters

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Reserve Host
variable {V : Type} [Fintype V] {n k : ℕ} {F : SimpleGraph (Fin n)} {R : Finset (Fin n)}

def triangles (G : SimpleGraph V) :=
  (univ.powersetCard 3).filter fun T : Finset V => ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

lemma triangle_mem {G : SimpleGraph V} {T : Finset V} : T ∈ triangles G ↔
    T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by simp [triangles]

def through (F : SimpleGraph (Fin n)) (v : Fin n) :=
  (triangles F).filter fun T => v ∈ T

lemma through_le (hm : maxForbDeg F ≤ k) (v : Fin n) : (through F v).card ≤ k^2 := by
  calc
    _ ≤ ((nbh F v).powersetCard 2).card := by
      apply card_le_card_of_injOn (fun T => T.erase v)
      · intro T h
        obtain ⟨t,a⟩ := mem_filter.mp h
        obtain ⟨b,c⟩ := triangle_mem.mp t
        exact mem_powersetCard.mpr ⟨fun w hw => mem_nbh.mpr (c _ a _ (mem_erase.mp hw).2
          (mem_erase.mp hw).1.symm),by rw [card_erase_of_mem a,b]⟩
      intro A a B b e
      exact (insert_erase (mem_filter.mp a).2).symm.trans
        ((congrArg (insert v) e).trans (insert_erase (mem_filter.mp b).2))
    _ ≤ _ := by
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (maxForbDeg_le_iff.mp hm v) _)

lemma triangle_total (hm : maxForbDeg F ≤ k) : t3 F ≤ n*k^2 := by
  have h : triangles F ⊆ univ.biUnion (through F) := by
    intro T h
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(triangle_mem.mp h).1];decide : 0 < T.card)
    exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨h,hv⟩⟩
  exact (card_le_card h).trans ((Colour.Disjoint.unions (fun v _ => through_le hm v)).trans
    (by rw [card_univ,Fintype.card_fin]))

lemma triangle_loss (hm : maxForbDeg F ≤ k) (hr : R.card = k) :
    t3 (induced F R) ≤ t3 F ∧ t3 F ≤ t3 (induced F R) + k*k^2 := by
  let e := inc R
  let U := (triangles (induced F R)).image (fun T => T.map e)
  have eq : U.card = t3 (induced F R) := card_image_of_injective _ (Finset.map_injective e)
  rw [← eq]
  constructor
  · apply card_le_card (t := triangles F)
    intro T h
    obtain ⟨A,a,rfl⟩ := mem_image.mp h
    obtain ⟨b,c⟩ := triangle_mem.mp a
    refine triangle_mem.mpr ⟨by rwa [card_map],?_⟩
    intro x hx y hy ne
    obtain ⟨x,px,rfl⟩ := mem_map.mp hx
    obtain ⟨y,py,rfl⟩ := mem_map.mp hy
    exact c _ px _ py (fun h => ne (congrArg e h))
  have sub : triangles F ⊆ U ∪ R.biUnion (through F) := by
    intro T h
    by_cases a : ∃ v ∈ R, v ∈ T
    · obtain ⟨v,p,q⟩ := a
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,p,mem_filter.mpr ⟨h,q⟩⟩)
    let A := univ.filter fun x : Outside R => x.val ∈ T
    have eq' : A.map e = T := by
      ext x
      constructor
      · intro b
        obtain ⟨y,p,rfl⟩ := mem_map.mp b
        exact (mem_filter.mp p).2
      intro b
      exact mem_map.mpr ⟨⟨x,fun p => a ⟨x,p,b⟩⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
    obtain ⟨b,c⟩ := triangle_mem.mp h
    exact mem_union_left _ (mem_image.mpr ⟨A,triangle_mem.mpr
      ⟨by rwa [← card_map e,eq'],fun x p y q ne => c _ (mem_filter.mp p).2 _ (mem_filter.mp q).2
        (fun g => ne (Subtype.ext g))⟩,eq'⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((Colour.Disjoint.unions (fun v _ => through_le hm v)).trans (by rw [hr])) _))

#print axioms triangle_loss

end TdHost.Evaluation
end
end
