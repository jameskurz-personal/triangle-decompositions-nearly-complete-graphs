module

public import TdHost.Reserve.Assembly

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Three.Exchangeable (G Split groupGraph)
open Colour.Palette (IsColouring Colouring)
variable {n k : ℕ} {R : Finset (Fin n)} {F : SimpleGraph (Fin n)}
  {τ : ReservePattern R}

lemma degree_of_colouring {V : Type} [Fintype V] {P : V → Finset (Fin k)}
    {T : SimpleGraph V} {M : Fin k → SimpleGraph V} (h : IsColouring P T M)
    (v : V) : Gap.deg T v = (P v).card := by
  change forbDeg T v = _
  rw [forbDeg_eq_degree,← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hex (j : Fin k) (hj : j ∈ P v) :=
    (h.2.2.2 j v hj).exists
  refine card_bij (fun j hj => (hex j hj).choose) ?_ ?_ ?_
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset,h.1]
    exact ⟨j,(hex j hj).choose_spec⟩
  · intro j hj l hl e
    exact h.2.1 j l v _ (hex j hj).choose_spec (e.symm ▸ (hex l hl).choose_spec)
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset,h.1] at hz
    obtain ⟨j,hj⟩ := hz
    have a := h.2.2.1 j v z hj
    exact ⟨j,a,(h.2.2.2 j v a).unique
      (hex j (a)).choose_spec hj⟩

variable (s : Split R k)

abbrev Decorated (F : SimpleGraph (Fin n)) (s : Split R k) (τ : ReservePattern R) :=
  Σ x : Joint (induced F R) (degrees (groups F τ s)),
    ∀ i, Colouring (groups F τ s i) (x.val.1.val i)

def splitFull (a : Full F τ) : Decorated F s τ := by
  let M := a.val.2
  have h := a.property
  have hg (i) : IsColouring (groups F τ s i) (groupGraph s M i) (fun j => M (s (i,j))) := by
    refine ⟨fun _ _ => Iff.rfl,fun _ _ _ _ b d => congrArg Prod.snd (s.injective
      (h.separate _ _ _ _ b d)),?_,?_⟩
    · intro j v w e
      exact mem_filter.mpr ⟨mem_univ _,(h.support _ _ _ e).2,(h.support _ _ _ e).1⟩
    intro j v hv
    exact h.perfect _ _ (mem_filter.mp hv).2.2 (mem_filter.mp hv).2.1
  have ht : Gap.IsTuple (induced F R) (degrees (groups F τ s)) (groupGraph s M) := by
    refine ⟨fun i => degree_of_colouring (hg i),?_,?_⟩
    · rintro i l ne v z ⟨j,hj⟩ ⟨t,ht⟩
      exact ne (congrArg Prod.fst (s.injective (h.separate _ _ _ _ hj ht)))
    rintro i v w ⟨j,e⟩
    exact h.disjoint _ _ _ e
  refine ⟨⟨(⟨_,ht⟩,a.val.1),h.pack,?_⟩,fun i => ⟨_,hg i⟩⟩
  ext v z
  rw [h.union]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    exact ⟨i,j,hr⟩
  rintro ⟨i,j,hj⟩
  exact ⟨_,hj⟩

def joinM (a : Decorated F s τ) (r : R) := (a.2 (s.symm r).1).val (s.symm r).2

lemma join_apply (a : Decorated F s τ) (i : Fin 3) (j : Fin k) :
    joinM s a (s (i,j)) = (a.2 i).val j := by unfold joinM; rw [s.symm_apply_apply]

def joinFull (a : Decorated F s τ) : Full F τ := by
  refine ⟨(a.1.val.2,joinM s a),?_⟩
  change Links F τ a.1.val.2 (joinM s a)
  refine ⟨a.1.property.1,?_,?_,?_,?_,?_,?_⟩
  · intro r v w g
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [join_apply] at g
    rw [a.1.property.2]
    exact .inr ⟨i,((a.2 i).property.1 v w).mpr ⟨j,g⟩⟩
  · intro r t v z
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨l,m⟩,rfl⟩ := s.surjective t
    rw [join_apply,join_apply]
    intro b d
    have e : i = l := by
      by_contra ne
      exact a.1.val.1.property.2.1 i l ne v z (((a.2 i).property.1 v z).mpr ⟨j,b⟩)
        (((a.2 l).property.1 v z).mpr ⟨m,d⟩)
    subst l
    rw [(a.2 i).property.2.1 j m v z b d]
  · intro r v w
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [join_apply]
    intro g
    exact (mem_filter.mp ((a.2 i).property.2.2.1 j v w g)).2.symm
  · intro r v nf hv
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [join_apply]
    exact (a.2 i).property.2.2.2 j v (mem_filter.mpr ⟨mem_univ _,hv,nf⟩)
  · intro r v w
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [join_apply]
    exact fun g => a.1.val.1.property.2.2 i v w (((a.2 i).property.1 v w).mpr ⟨j,g⟩)
  intro v z
  rw [a.1.property.2]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,b⟩
    obtain ⟨j,hj⟩ := ((a.2 i).property.1 v z).mp b
    exact ⟨s (i,j),by rwa [join_apply]⟩
  rintro ⟨r,b⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
  rw [join_apply] at b
  exact ⟨i,((a.2 i).property.1 v z).mpr ⟨j,b⟩⟩

lemma decorated_ext {a b : Decorated F s τ} (hp : a.1.val.2 = b.1.val.2)
    (hm : ∀ i, (a.2 i).val = (b.2 i).val) : a = b := by
  have e : a.1 = b.1 := by
    refine Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_)) hp)
    ext v z
    rw [(a.2 i).property.1,(b.2 i).property.1,hm i]
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  change x = y at e
  subst y
  exact congrArg (Sigma.mk x) (funext fun i => Subtype.ext (hm i))

def grouping : Full F τ ≃ Decorated F s τ where
  toFun := splitFull s
  invFun := joinFull s
  left_inv a := by
    refine Subtype.ext (Prod.ext rfl ?_)
    funext r
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    exact join_apply s (splitFull s a) i j
  right_inv a := by
    refine decorated_ext s rfl ?_
    intro i
    funext j
    exact join_apply s a i j

/-- Exact multiplicity for each clean pattern. No permutation factor is present. -/
theorem step1_pattern (hc : Clean F τ) :
    (Nat.card (Realized F τ):ℝ) = coloured (induced F R) (groups F τ s) := by
  rw [Nat.card_congr ((splitRealized hc).trans (grouping s)),Nat.card_sigma]
  simp only [Nat.card_pi,Nat.cast_sum,Nat.cast_mul,Fin.prod_univ_three,coloured,
    Colour.Palette.col,mul_assoc]

#print axioms step1_pattern

end TdHost.Reserve
end
end
