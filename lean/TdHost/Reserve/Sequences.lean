module

public import TdHost.Reserve.Sampling

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Three.TwoReserves (Blocks Big Nice hit)
variable {n k r : ℕ} {R Z : Finset (Fin n)} {F : SimpleGraph (Fin n)} {B : Blocks n}

def draws (F : SimpleGraph (Fin n)) (B : Blocks n) (Z : Finset (Fin n)) (r : ℕ) :=
  univ.filter fun f : Fin r → Fin n => Function.Injective f ∧ Placed F B Z (univ.image f)

lemma draws_zero (p : IsPacking B) : (draws F B Z 0).card = 1 := by
  have a : ∀ x, ¬hit ∅ B x := by simp [hit,Big]
  have h : Placed F B Z ∅ := by
    refine ⟨⟨by simp,?_,by simp [Big]⟩,by simp,by simp,by simp [a]⟩
    intro b hb e
    have := p.1 b hb
    simp [subset_empty.mp e] at this
  have t : draws F B Z 0 = univ := by
    exact eq_univ_of_forall fun f => mem_filter.mpr
      ⟨mem_univ _,Function.injective_of_subsingleton _,by simpa using h⟩
  simp [t]

lemma draws_step (p : IsPacking B) (eq : leaveGraph B = F)
    (hm : maxForbDeg F ≤ 2*k) (hz : Z.card ≤ 12*k^2) (hk : 1 ≤ k)
    (hr : r ≤ 3*k) :
    (draws F B Z r).card * (n-165*k^3) ≤ (draws F B Z (r+1)).card := by
  let A := draws F B Z r
  let U := fun f : Fin r → Fin n => univ.filter (Fresh F B Z (univ.image f))
  let cons : (Σ _f : Fin r → Fin n, Fin n) → Fin (r+1) → Fin n :=
    fun t => Fin.cons t.2 t.1
  have inj : Function.Injective cons := by
    rintro ⟨f,x⟩ ⟨g,y⟩ e
    have a : x = y := by simpa [cons] using congrFun e 0
    have b : f = g := funext fun i => by simpa [cons] using congrFun e i.succ
    subst x g
    rfl
  calc
    _ = ∑ _f ∈ A, (n-165*k^3) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ f ∈ A, (U f).card := by
      apply sum_le_sum
      intro f hf
      obtain ⟨_,_,w⟩ := mem_filter.mp hf
      have h : (univ.image f).card ≤ 3*k := card_image_le.trans (by simpa using hr)
      exact Nat.sub_le_iff_le_add.mpr (many_fresh p w hm hz h hk)
    _ = (A.sigma U).card := (card_sigma ..).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn cons _ inj.injOn
      rintro ⟨f,x⟩ ht
      obtain ⟨hf,hx⟩ := mem_sigma.mp ht
      obtain ⟨_,fi,a⟩ := mem_filter.mp hf
      have g := (mem_filter.mp hx).2
      have e : univ.image (Fin.cons x f : Fin (r+1) → Fin n) = insert x (univ.image f) := by
        ext z
        simp [Fin.exists_fin_succ,eq_comm]
      exact mem_filter.mpr ⟨mem_univ _,Fin.cons_injective_iff.mpr
        ⟨fun ⟨i,hi⟩ => g.out (mem_image.mpr ⟨i,mem_univ _,hi⟩),fi⟩,
        by dsimp [cons]; rw [e]; exact extend p eq a g⟩

lemma draws_lower (p : IsPacking B) (eq : leaveGraph B = F)
    (hm : maxForbDeg F ≤ 2*k) (hz : Z.card ≤ 12*k^2) (hk : 1 ≤ k)
    (hr : r ≤ 3*k) : (n-165*k^3)^r ≤ (draws F B Z r).card := by
  induction r with
  | zero => simp [draws_zero p]
  | succ r ih =>
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (draws_step p eq hm hz hk (by omega))

/-- Uniform numerical form of the sampling loss for both lengths. -/
theorem sampling (p : IsPacking B) (eq : leaveGraph B = F)
    (hm : maxForbDeg F ≤ 2*k) (hz : Z.card ≤ 12*k^2) (hk : 1 ≤ k)
    (hr : r ≤ 3*k) (hn : 165*k^3 ≤ n) :
    (1-495*(k:ℝ)^4/n) * n.descFactorial r ≤ (draws F B Z r).card := by
  have np : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by positivity) hn)
  have a : (165:ℝ)*k^3 ≤ n := by exact_mod_cast hn
  have b : (r:ℝ) ≤ 3*k := by exact_mod_cast hr
  by_cases e : 0 ≤ 1-495*(k:ℝ)^4/n
  · calc
      _ ≤ (1-495*(k:ℝ)^4/n)*(n:ℝ)^r :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow n r) e
      _ ≤ (1+(-(165*(k:ℝ)^3/n)))^r * (n:ℝ)^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply le_trans _ (one_add_mul_le_pow (by rw [le_neg,neg_neg,div_le_iff₀ np]; linarith :
          (-2:ℝ) ≤ -(165*(k:ℝ)^3/n)) r)
        field_simp
        linarith only [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ (k:ℝ)^3)]
      _ = ((n-165*k^3:ℕ):ℝ)^r := by
        rw [← mul_pow,Nat.cast_sub hn]
        push_cast
        congr 1
        field_simp
        ring
      _ ≤ _ := by exact_mod_cast draws_lower p eq hm hz hk hr
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) (by positivity)).trans (by positivity)

abbrev Named (F : SimpleGraph (Fin n)) (B : Blocks n) (r : ℕ) :=
  {x : Pattern F r // Realizes x.2.2.val B}

def names (x : Named F B r) : Fin r ↪ Fin n :=
  x.val.2.1.toEmbedding.trans (Function.Embedding.subtype _)

lemma image_names (x : Named F B r) : univ.image (names x) = x.val.1 := by
  ext v
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (x.val.2.1 i).property
  intro hv
  obtain ⟨i,e⟩ := x.val.2.1.surjective ⟨v,hv⟩
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val e⟩

lemma names_injective (p : IsPacking B) : Function.Injective (names (F := F) (B := B) (r := r)) := by
  intro x y e
  have u := (image_names x).symm.trans ((congrArg (fun f : Fin r ↪ Fin n => univ.image f) e).trans
    (image_names y))
  obtain ⟨⟨R,s,τ⟩,a⟩ := x
  obtain ⟨⟨S,t,σ⟩,b⟩ := y
  change R = S at u
  subst S
  have st : s = t := Equiv.ext fun i => Subtype.ext (DFunLike.congr_fun e i)
  have ts : τ = σ := Subtype.ext (Realizes.unique p a b)
  subst t σ
  rfl

theorem named_bounds (p : IsPacking B) (eq : leaveGraph B = F)
    (hm : maxForbDeg F ≤ 2*k) (hk : 1 ≤ k) (hr : r ≤ 3*k) (hn : 165*k^3 ≤ n) :
    (1-495*(k:ℝ)^4/n) * n.descFactorial r ≤ Nat.card (Named F B r) ∧
      Nat.card (Named F B r) ≤ n.descFactorial r := by
  have a : ∀ f ∈ draws F B ∅ r, ∃ x : Named F B r, ⇑(names x) = f := by
    intro f hf
    obtain ⟨_,fi,h⟩ := mem_filter.mp hf
    obtain ⟨τ,b⟩ := Three.TwoReserves.good_of_nice p h.nice
    let s : Fin r ≃ ↥(univ.image f) := Equiv.ofBijective
      (fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩)
      ⟨fun _ _ e => fi (congrArg Subtype.val e),by
        intro v
        obtain ⟨i,_,e⟩ := mem_image.mp v.property
        exact ⟨i,Subtype.ext e⟩⟩
    exact ⟨⟨⟨_,s,τ,h.clean eq b⟩,b⟩,rfl⟩
  constructor
  · apply (sampling p eq hm (Z := ∅) (by simp) hk hr hn).trans
    have sub : draws F B ∅ r ⊆ univ.image (fun x : Named F B r => ⇑(names x)) :=
      fun f hf => by obtain ⟨x,e⟩ := a f hf; exact mem_image.mpr ⟨x,mem_univ _,e⟩
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (card_le_card sub).trans (card_image_le.trans_eq card_univ)
  · have b := Nat.card_le_card_of_injective _ (names_injective (F := F) (r := r) p)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin] using b

#print axioms sampling
#print axioms named_bounds

end TdHost.Reserve
end
end
