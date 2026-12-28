module

public import TdHost.Reserve.Iteration
public import TdHost.Reserve.Means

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

open Three.TwoReserves (last last_card)
open Real
abbrev Enum (n r : ℕ) := Σ R : Finset (Fin n), Fin r ≃ R
variable {r : ℕ}

def seq (u : Enum n r) : Fin r → Fin n := fun i => (u.2 i).val

lemma seq_image (u : Enum n r) : univ.image (seq u) = u.1 := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (u.2 i).property
  intro h
  obtain ⟨i,e⟩ := u.2.surjective ⟨x,h⟩
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val e⟩

def enumEquiv (n r : ℕ) : Enum n r ≃ {f : Fin r → Fin n // Function.Injective f} := by
  refine Equiv.ofBijective (fun u => ⟨seq u,fun _ _ h => u.2.injective (Subtype.ext h)⟩) ⟨?_,?_⟩
  · intro x y e
    have eq : seq x = seq y := congrArg Subtype.val e
    have h := (seq_image x).symm.trans ((congrArg (fun f => univ.image f) eq).trans (seq_image y))
    obtain ⟨R,a⟩ := x
    obtain ⟨S,b⟩ := y
    change R = S at h
    subst S
    have : a = b := Equiv.ext fun i => Subtype.ext (congrFun eq i)
    subst b
    rfl
  rintro ⟨f,fi⟩
  let u : Fin r ≃ ↥(univ.image f) := Equiv.ofBijective
    (fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ e => fi (congrArg Subtype.val e),by
      intro v
      obtain ⟨i,_,e⟩ := mem_image.mp v.property
      exact ⟨i,Subtype.ext e⟩⟩
  exact ⟨⟨_,u⟩,rfl⟩

lemma enum_sum (g : (Fin r → Fin n) → ℝ) :
    ∑ u : Enum n r, g (seq u) = ∑ f, if Function.Injective f then g f else 0 := by
  change (∑ u, g ((enumEquiv n r u).val)) = _
  rw [Equiv.sum_comp (enumEquiv n r) (fun x => g x.val),← sum_filter]
  exact (sum_subtype _ (by simp) g).symm

lemma regroup (g : Pattern F r → ℝ) :
    ∑ p, g p = ∑ u : Enum n r, ∑ t : {t : ReservePattern u.1 // Clean F t},
      g ⟨u.1,u.2,t⟩ := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

def perm (k : ℕ) : (Fin 3 × Fin k) ≃ Fin (3*k) :=
  Fintype.equivOfCardEq (by simp)

def idx (k : ℕ) : Fin k ⊕ Fin (2*k) ≃ Fin (3*k) := by
  let a : Fin k ↪ Fin (3*k) :=
    ⟨fun j => perm k (2,j),fun _ _ e => (Prod.mk.inj ((perm k).injective e)).2⟩
  let b : Fin (2*k) ≃ Outside (univ.map a) :=
    Fintype.equivOfCardEq (by rw [card_outside,card_map,card_univ,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin]; omega)
  refine Equiv.ofBijective (Sum.elim a (fun j => (b j).val)) ⟨?_,?_⟩
  · rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (a.injective e)
    · exact ((b y).property (mem_map.mpr ⟨x,mem_univ _,e⟩)).elim
    · exact ((b x).property (mem_map.mpr ⟨y,mem_univ _,e.symm⟩)).elim
    exact congrArg Sum.inr (b.injective (Subtype.ext e))
  intro v
  by_cases h : v ∈ univ.map a
  · obtain ⟨i,_,e⟩ := mem_map.mp h
    exact ⟨.inl i,e⟩
  obtain ⟨j,e⟩ := b.surjective ⟨v,h⟩
  exact ⟨.inr j,congrArg Subtype.val e⟩

def combine (p : (Fin k → Fin n) × (Fin (2*k) → Fin n)) (i : Fin (3*k)) :=
  Sum.elim p.1 p.2 ((idx k).symm i)

def shuffle (n k : ℕ) : ((Fin k → Fin n) × (Fin (2*k) → Fin n)) ≃ (Fin (3*k) → Fin n) where
  toFun := combine
  invFun f := (fun i => f (idx k (.inl i)),fun j => f (idx k (.inr j)))
  left_inv p := by ext i <;> simp [combine]
  right_inv f := by
    funext i
    obtain ⟨j,rfl⟩ := (idx k).surjective i
    cases j <;> simp [combine]

def lastSet (f : Fin (3*k) → Fin n) := univ.image fun j => f (perm k (2,j))

lemma last_combine (u : Fin k → Fin n) (v : Fin (2*k) → Fin n) :
    lastSet (combine (u,v)) = univ.image u := by
  unfold lastSet
  apply image_congr
  intro i _
  change Sum.elim u v ((idx k).symm (idx k (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma combine_image (u : Fin k → Fin n) (v : Fin (2*k) → Fin n) :
    univ.image (combine (u,v)) = univ.image u ∪ univ.image v := by
  ext x
  simp only [mem_image,mem_union,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := (idx k).surjective i
    cases j with
    | inl j => exact .inl ⟨j,by simp [combine]⟩
    | inr j => exact .inr ⟨j,by simp [combine]⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨idx k (.inl i),by simp [combine]⟩
  exact ⟨idx k (.inr i),by simp [combine]⟩

lemma combine_inj (u : Fin k → Fin n) (v : Fin (2*k) → Fin n) :
    Function.Injective (combine (u,v)) ↔
      Function.Injective u ∧ Function.Injective v ∧ ∀ i, v i ∉ univ.image u := by
  have a (i) : combine (u,v) (idx k (.inl i)) = u i := by simp [combine]
  have b (i) : combine (u,v) (idx k (.inr i)) = v i := by simp [combine]
  constructor
  · intro h
    refine ⟨fun i j e => Sum.inl.inj ((idx k).injective (h (by rwa [a,a]))),
      fun i j e => Sum.inr.inj ((idx k).injective (h (by rwa [b,b]))),fun i e => ?_⟩
    obtain ⟨j,_,e⟩ := mem_image.mp e
    exact Sum.inl_ne_inr ((idx k).injective (h ((a j).trans (e.trans (b i).symm))))
  rintro ⟨p,q,r⟩ i j e
  obtain ⟨i,rfl⟩ := (idx k).surjective i
  obtain ⟨j,rfl⟩ := (idx k).surjective j
  cases i <;> cases j <;> simp only [a,b] at e
  · rw [p e]
  · exact (r _ (mem_image.mpr ⟨_,mem_univ _,e⟩)).elim
  · exact (r _ (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)).elim
  rw [q e]

theorem reindex (F : SimpleGraph (Fin n)) (k : ℕ) (w : Finset (Fin n) → ℝ) :
    (∑ u : Enum n (3*k), w (lastSet (seq u)) *
      (stages F (lastSet (seq u)) u.1).card) =
    ∑ u : Enum n k, w u.1 * iter F u.1 u.1 (2*k) := by
  have a := enum_sum (fun f : Fin (3*k) → Fin n =>
    w (lastSet f)*(stages F (lastSet f) (univ.image f)).card)
  have b := enum_sum (fun f : Fin k → Fin n =>
    w (univ.image f)*iter F (univ.image f) (univ.image f) (2*k))
  simp only [seq_image] at a b
  rw [a,b,← (shuffle n k).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  simp only [shuffle,Equiv.coe_fn_mk,combine_inj,last_combine,combine_image]
  by_cases hu : Function.Injective u
  · simp only [hu,true_and,ite_true,iter,loop,Nat.cast_sum,mul_sum,Nat.cast_ite,Nat.cast_zero,mul_ite,mul_zero]
  simp [hu]

#print axioms reindex

end TdHost.Reserve.Return
end
end
