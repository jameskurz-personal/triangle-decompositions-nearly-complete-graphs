module

public import TdHost.Reserve.Links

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

abbrev At (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) (τ : ReservePattern R) :=
  {B : Blocks n // Stage F S R B ∧ Realizes τ B}

lemma stage_clean (h : Stage F S R B) {τ : ReservePattern R} (a : Realizes τ B) : Clean F τ := by
  refine ⟨fun r s e => h.nice.cover _ r.property _ s.property (h.avoid e),
    fun r s v p q => Subtype.ext (h.sep _ r.property _ s.property v p q),?_⟩
  exact fun r q => h.far _ r.property _ (τ q).property ⟨_,a q,big_iff _,mem_insert_self ..⟩

lemma stage_count (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) :
    (stages F S R).card = ∑ τ : {t : ReservePattern R // Clean F t}, Fintype.card (At F S τ.val) := by
  rw [← Fintype.card_sigma,← Fintype.card_coe]
  let f : (Σ τ : {t : ReservePattern R // Clean F t}, At F S τ.val) → ↥(stages F S R) :=
    fun a => ⟨a.2.val,mem_stages.mpr a.2.property.1⟩
  symm
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨τ,⟨B,h,a⟩⟩ ⟨σ,⟨C,g,b⟩⟩ e
    have eq : B = C := congrArg Subtype.val e
    subst C
    have : τ = σ := Subtype.ext (Realizes.unique h.pack a b)
    subst σ
    rfl
  · rintro ⟨B,h⟩
    have g := mem_stages.mp h
    obtain ⟨τ,a⟩ := good_of_nice g.pack g.nice
    exact ⟨⟨⟨τ,stage_clean g a⟩,⟨B,g,a⟩⟩,rfl⟩

lemma missing_all (F : SimpleGraph (Fin n)) (τ : ReservePattern S) (u : Fin k ≃ S) (v : Outside S) :
    (missing F S τ v).card = (K F τ u.toEmbedding v).card := by
  have e : (K F τ u.toEmbedding v).map u.toEmbedding = missing F S τ v := by
    ext r
    obtain ⟨i,rfl⟩ := u.surjective r
    simp [K,missing]
  rw [← e,card_map]

lemma card_nbh {V : Type} [Fintype V] (T : SimpleGraph V) (v : V) :
    Nat.card (T.neighborSet v) = forbDeg T v := by
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,forbDeg_eq_degree]

variable {τ : ReservePattern S}

def small_map (hc : Clean F τ) (u : Fin k ≃ S)
    (P : ↥(Omega (induced F S) (fun v => (K F τ u.toEmbedding v).card))) : At F S τ := by
  obtain ⟨a,b,c⟩ := Local.mem_host.mp P.property
  have l : Links F S τ P.val (fun _ => ⊥) :=
    ⟨a,fun _ _ _ e => False.elim e,fun _ _ _ _ e => False.elim e,
      fun _ _ _ e => False.elim e,fun r e => (e r.property).elim⟩
  have r : Rest F P.val (fun _ => ⊥) (freeLeave (induced F S) P.val) :=
    ⟨b,fun _ _ _ e => False.elim e,fun v w => by simp [freeLeave,Local.freeLeave,induced]⟩
  have d (v) : Nat.card ((freeLeave (induced F S) P.val).neighborSet v) = (missing F S τ v).card := by
    rw [missing_all F τ u,card_nbh]
    exact c v
  exact ⟨_,built_stage hc (Subset.refl S) l r d,assemble_realizes _ _ _⟩

theorem small_count (hc : Clean F τ) (u : Fin k ≃ S) :
    Fintype.card (At F S τ) = (Omega (induced F S) (fun v => (K F τ u.toEmbedding v).card)).card := by
  rw [← Fintype.card_coe]
  symm
  apply Fintype.card_congr (Equiv.ofBijective (small_map hc u) ?_)
  constructor
  · intro P Q e
    have a := congrArg (fun x : At F S τ => insidePart S x.val) e
    change insidePart S (assemble τ P.val _) = insidePart S (assemble τ Q.val _) at a
    rw [insidePart_assemble,insidePart_assemble] at a
    exact Subtype.ext a
  · rintro ⟨B,h,a⟩
    have l := stage_links h a
    have e : linkGraph S B = fun _ => ⊥ := by
      funext r
      ext v w
      exact ⟨fun g => ((l.support _ _ _ g).1 r.property).elim,fun g => False.elim g⟩
    have r := rest h.pack a h.avoid
    have eq : freeLeave (induced F S) (insidePart S B) = residual F S B := by
      ext v w
      rw [r.2.2,e]
      simp [freeLeave,Local.freeLeave,induced]
    have d (v) := residual_degree (Subset.refl S) h a v
    have mem : insidePart S B ∈ Omega (induced F S) (fun v => (K F τ u.toEmbedding v).card) := by
      refine Local.mem_host.mpr ⟨l.pack,r.1,fun v => ?_⟩
      change forbDeg (freeLeave _ _) v = _
      rw [eq,← card_nbh,d,missing_all F τ u]
    refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
    have t := assemble_parts h.pack a
    rw [e] at t
    exact t

section Large

variable (s : Split R k) (t : ReservePattern R)

lemma missing_last (F : SimpleGraph (Fin n)) (v : Outside R) :
    (missing F (last s) t v).card = (groups F t s 2 v).card := by
  symm
  refine card_bij (fun j _ => s (2,j)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(in_last s 2 j).mpr rfl,(mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ e => congrArg Prod.snd (s.injective e)
  · intro r hr
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    obtain ⟨_,a,b⟩ := mem_filter.mp hr
    rw [in_last] at a
    subst i
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

abbrev PairPaint (F : SimpleGraph (Fin n)) (s : Split R k) (t : ReservePattern R) :=
  Σ a : Joint (induced F R) (degrees (groups F t s)),
    Colouring (groups F t s 0) (a.val.1.val 0) × Colouring (groups F t s 1) (a.val.1.val 1)

def raw (a : PairPaint F s t) (i : Fin 3) : Fin k → G R :=
  if i = 0 then a.2.1.val else if i = 1 then a.2.2.val else fun _ => ⊥

def matching (a : PairPaint F s t) (r : R) :=
  raw s t a (s.symm r).1 (s.symm r).2

lemma at_pair (a : PairPaint F s t) (i : Fin 3) (j : Fin k) :
    matching s t a (s (i,j)) = raw s t a i j := by
  unfold matching
  rw [s.symm_apply_apply]

lemma valid_raw (a : PairPaint F s t) (i : Fin 3) (hi : i ≠ 2) :
    IsColouring (groups F t s i) (a.1.val.1.val i) (raw s t a i) := by
  fin_cases i
  · exact a.2.1.property
  · exact a.2.2.property
  exact (hi rfl).elim

lemma raw_edge (a : PairPaint F s t) {i j v w}
    (e : (matching s t a (s (i,j))).Adj v w) :
    i ≠ 2 ∧ (a.1.val.1.val i).Adj v w := by
  rw [at_pair] at e
  have hi : i ≠ 2 := by
    rintro rfl
    exact e
  exact ⟨hi,((valid_raw s t a i hi).1 v w).mpr ⟨j,e⟩⟩

lemma pair_links (a : PairPaint F s t) :
    Links F (last s) t a.1.val.2 (matching s t a) := by
  refine ⟨a.1.property.1,?_,?_,?_,?_⟩
  · intro r v w e
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [a.1.property.2]
    exact .inr ⟨i,(raw_edge s t a e).2⟩
  · intro r t v w e d
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨b,c⟩,rfl⟩ := s.surjective t
    obtain ⟨hi,g⟩ := raw_edge s t a e
    have eq : i = b := by
      by_contra ne
      exact a.1.val.1.property.2.1 i b ne v w g (raw_edge s t a d).2
    subst b
    rw [at_pair] at e d
    rw [(valid_raw s t a i hi).2.1 j c v w e d]
  · intro r v w e
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    have hi := (raw_edge s t a e).1
    rw [at_pair] at e
    exact ⟨mt (in_last ..).mp hi,(mem_filter.mp ((valid_raw s t a i hi).2.2.1 j v w e)).2⟩
  · intro r hr
    obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
    rw [in_last] at hr
    rw [at_pair]
    exact fun v hv nf => (valid_raw s t a i hr).2.2.2 j v (mem_filter.mpr ⟨mem_univ _,hv,nf⟩)


def large_map (hc : Clean F t) (a : PairPaint F s t) : At F (last s) t := by
  have r : Rest F a.1.val.2 (matching s t a) (a.1.val.1.val 2) := by
    refine ⟨?_,?_,?_⟩
    · rw [a.1.property.2]; exact fun _ _ g => .inl g
    · intro r v w e
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      exact a.1.val.1.property.2.2 i v w (raw_edge s t a e).2
    intro v w
    rw [a.1.property.2]
    constructor
    · intro g
      refine ⟨⟨.inr ⟨2,g⟩,a.1.val.1.property.2.2 2 v w g⟩,?_⟩
      rintro ⟨r,b⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := s.surjective r
      obtain ⟨hi,e⟩ := raw_edge s t a b
      exact a.1.val.1.property.2.1 i 2 hi _ _ e g
    rintro ⟨⟨g | ⟨i,g⟩,nf⟩,b⟩
    · exact (nf g).elim
    by_cases hi : i = 2
    · rwa [← hi]
    obtain ⟨j,hj⟩ := ((valid_raw s t a i hi).1 v w).mp g
    exact (b ⟨s (i,j),by rwa [at_pair]⟩).elim
  refine ⟨_,built_stage hc (last_sub s) (pair_links s t a) r ?_,assemble_realizes _ _ _⟩
  intro v
  rw [card_nbh,missing_last]
  exact a.1.val.1.property.1 2 v

end Large

#print axioms small_count
#print axioms large_map

end TdHost.Reserve.Return
end
end
