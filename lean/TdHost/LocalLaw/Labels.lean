module

public import TdHost.LocalLaw.Centered

/-!
# Two forbidden steps on disjoint links

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


variable {m : ℕ} {c : Links V m}

def separated {α : Type} (a b x y : α) : Prop :=
  a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y

def hit (F : SimpleGraph V) (c : Links V m) (k l : Fin m) :=
  k.succ = l.castSucc ∧ Single c k ∧ Single c l ∧ F.Adj (c k).2 (c l).1

open Classical in
def twice (F : SimpleGraph V) (m : ℕ) : Finset (Links V m) :=
  univ.filter fun c => ∃ k l u v, hit F c k l ∧ hit F c u v ∧ separated k l u v

theorem select_clean (a b : V) (hc : c ∉ twice F m) :
    ∃ J ⊆ cleanSteps c, (cleanSteps c).card ≤ J.card + 4 ∧
      ∀ i ∈ J, ∀ u v, step a b c i = s(u,v) → ¬ F.Adj u v := by
  classical
  let D := (cleanSteps c).filter fun i => F.Adj (stepL a c i) (stepR b c i)
  have hh : ∀ i ∈ D, ∃ k l, i = k.succ ∧ i = l.castSucc ∧ hit F c k l := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.1 hi
    obtain ⟨k,l,hk,hl,h3,h4⟩ := mem_cleanSteps.1 h1
    rw [hk,stepL_succ,← hk,hl,stepR_castSucc] at h2
    exact ⟨k,l,hk,hl,hk.symm.trans hl,h3,h4,h2⟩
  have hd : D.card ≤ 4 := by
    rcases D.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simp [he]
    obtain ⟨k,l,_,_,hkl⟩ := hh i hi
    have sub : D ⊆ {k.succ,l.succ,k.castSucc,l.castSucc} := by
      intro j hj
      obtain ⟨u,v,hu,hv,huv⟩ := hh j hj
      by_contra hn
      have h1 := hkl.1
      have h2 := huv.1
      simp only [mem_insert,mem_singleton,not_or] at hn
      exact hc (mem_filter.2 ⟨mem_univ _,k,l,u,v,hkl,huv,by
        refine ⟨?_, fun e => hn.1 (hu.trans (congrArg _ e.symm)),
          fun e => hn.2.2.1 (hv.trans (congrArg _ e.symm)),
          fun e => hn.2.1 (hu.trans (congrArg _ e.symm)),
          fun e => hn.2.2.2 (hv.trans (congrArg _ e.symm)), ?_⟩
        · rintro rfl; exact absurd (congrArg Fin.val h1) (by simp)
        · rintro rfl; exact absurd (congrArg Fin.val h2) (by simp)⟩)
    exact (card_le_card sub).trans (by
      have h := card_insert_le k.succ {l.succ,k.castSucc,l.castSucc}
      have h' := card_insert_le l.succ {k.castSucc,l.castSucc}
      have h'' := card_insert_le k.castSucc {l.castSucc}
      rw [card_singleton] at h''
      omega)
  refine ⟨cleanSteps c \ D,sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card (show D ⊆ cleanSteps c from filter_subset _ _)
    omega
  intro i hi u v he hF
  refine (mem_sdiff.1 hi).2 (mem_filter.2 ⟨(mem_sdiff.1 hi).1, ?_⟩)
  rw [step] at he
  rcases Sym2.eq_iff.1 he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hF
  · exact hF.symm

open Classical in
theorem two_labels {r : ℕ} {a b x y : Fin r} (hs : separated a b x y)
    (α β γ δ : Bool) (F : SimpleGraph V) :
    (univ.filter fun f : Fin r → V × V =>
      F.Adj (sel α (f a)) (sel β (f b)) ∧ F.Adj (sel γ (f x)) (sel δ (f y))).card ≤
      (maxForbDeg F)^2 * Fintype.card V ^ (2*r-2) := by
  classical
  obtain ⟨hab,_,hay,hbx,hby,hxy⟩ := hs
  let Θ : (Fin r → V × V) → ({i // i ∉ ({b,y} : Finset (Fin r))} → V × V) × V × V :=
    fun f => (fun i => f i, sel (!β) (f b), sel (!δ) (f y))
  refine (card_le_mul_card_image (f := Θ) _ ((maxForbDeg F)^2) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_univ _).trans (le_of_eq ?_)))
  swap
  · have h2 : Fintype.card {i : Fin r // i ∉ ({b,y} : Finset (Fin r))} = r-2 := by
      rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,card_pair hby]
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,h2,← sq,← pow_mul,← pow_add]
    congr 1
    omega
  · rintro ⟨g,w,z⟩ -
    let A : {i // i ∉ ({b,y} : Finset (Fin r))} := ⟨a,by simp [hab,hay]⟩
    let X : {i // i ∉ ({b,y} : Finset (Fin r))} := ⟨x,by simp [hbx.symm,hxy]⟩
    refine (card_le_card_of_injOn (fun f => (sel β (f b),sel δ (f y)))
      (t := nb (edges F) (sel α (g A)) ×ˢ nb (edges F) (sel γ (g X))) ?_ ?_).trans ?_
    rotate_left 2
    · rw [card_product,nb_card,nb_card,sq]
      exact Nat.mul_le_mul (forbDeg_le_max F _) (forbDeg_le_max F _)
    · intro f hf
      obtain ⟨h1,h2⟩ := mem_filter.1 hf
      have ha : g A = f a := (congrFun (congrArg Prod.fst h2) A).symm
      have hx : g X = f x := (congrFun (congrArg Prod.fst h2) X).symm
      simp only [mem_coe,mem_product,mem_nb,mem_edges,ha,hx]
      exact (mem_filter.1 h1).2
    · intro f hf f' hf' hff
      have h := (mem_filter.1 hf).2.trans (mem_filter.1 hf').2.symm
      have he : ∀ (t : Bool) (p q : V × V), sel t p = sel t q → sel (!t) p = sel (!t) q → p = q := by
        intro t p q h1 h2
        cases t
        · exact Prod.ext h1 h2
        · exact Prod.ext h2 h1
      funext i
      by_cases hi : i ∈ ({b,y} : Finset (Fin r))
      · simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact he β _ _ (congrArg Prod.fst hff) (congrArg (fun p => p.2.1) h)
        · exact he δ _ _ (congrArg Prod.snd hff) (congrArg (fun p => p.2.2) h)
      · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩

lemma card_twice (F : SimpleGraph V) (m r : ℕ) :
    ((twice F m).filter fun c => numLinks c = r).card ≤
      (2*r)^m * (m * (m * (m * m))) * ((maxForbDeg F)^2 * Fintype.card V ^ (2*r-2)) := by
  classical
  let Φ : (Fin m → Fin r × Bool) → (Fin r → V × V) → Links V m := fun σ f i =>
    bif (σ i).2 then (f (σ i).1).swap else f (σ i).1
  let G : ((Fin m → Fin r × Bool) × (Fin m × Fin m × Fin m × Fin m)) → Finset (Links V m) :=
    fun ⟨σ,k,l,u,v⟩ =>
    if separated (σ k).1 (σ l).1 (σ u).1 (σ v).1 then
      (univ.filter fun f : Fin r → V × V =>
        F.Adj (sel (!(σ k).2) (f (σ k).1)) (sel (σ l).2 (f (σ l).1)) ∧
        F.Adj (sel (!(σ u).2) (f (σ u).1)) (sel (σ v).2 (f (σ v).1))).image (Φ σ)
    else ∅
  have h1 : (twice F m).filter (fun c => numLinks c = r) ⊆ univ.biUnion G := by
    intro c hc
    obtain ⟨h2,h3⟩ := mem_filter.1 hc
    obtain ⟨k,l,u,v,hkl,huv,hsep⟩ := (mem_filter.1 h2).2
    obtain ⟨f,σ,hf⟩ := exists_pattern h3
    have he : ∀ i, link c i = s((f (σ i).1).1, (f (σ i).1).2) := by
      intro i
      rw [link,hf i]
      cases (σ i).2
      · rfl
      · exact Sym2.eq_swap
    have hn : ∀ {i j}, Single c i → i ≠ j → (σ i).1 ≠ (σ j).1 := by
      intro i j hi hij e
      exact hij (hi j (by rw [he,he,e])).symm
    have hs : separated (σ k).1 (σ l).1 (σ u).1 (σ v).1 := by
      obtain ⟨h4,h5,h6,h7,h8,h9⟩ := hsep
      exact ⟨hn hkl.2.1 h4,hn hkl.2.1 h5,hn hkl.2.1 h6,hn hkl.2.2.1 h7,
        hn hkl.2.2.1 h8,hn huv.2.1 h9⟩
    refine mem_biUnion.2 ⟨(σ,k,l,u,v), mem_univ _, ?_⟩
    simp only [G,hs,ite_true]
    refine mem_image.2 ⟨f,mem_filter.2 ⟨mem_univ _,?_⟩,funext fun i => (hf i).symm⟩
    have fst : ∀ i, sel (σ i).2 (f (σ i).1) = (c i).1 := by
      intro i; rw [hf i]; cases (σ i).2 <;> rfl
    have snd : ∀ i, sel (!(σ i).2) (f (σ i).1) = (c i).2 := by
      intro i; rw [hf i]; cases (σ i).2 <;> rfl
    simp only [fst,snd]
    exact ⟨hkl.2.2.2,huv.2.2.2⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _
    ((maxForbDeg F)^2 * Fintype.card V ^ (2*r-2)) fun p _ => ?_).trans (le_of_eq ?_))
  · rcases p with ⟨σ,k,l,u,v⟩
    dsimp only [G]
    split_ifs with h
    · exact card_image_le.trans (two_labels h _ _ _ _ F)
    · simp
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [mul_comm r 2]

lemma sum_twice_le (F : SimpleGraph V)
    (hN : (1 : ℝ) ≤ Fintype.card V) :
    ∑ c ∈ twice F m, ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) ≤
      (m + 1) * ((2 * m) ^ m * (m * (m * (m * m)))) * ((maxForbDeg F : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹)^2) := by
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  rw [← sum_fiberwise_of_maps_to (t := range (m + 1)) (g := numLinks)
    fun c _ => mem_range.2 (Nat.lt_succ_of_le (numLinks_le c))]
  have h2 : ∀ r ∈ range (m + 1), ∑ c ∈ (twice F m).filter (fun c => numLinks c = r),
      ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) ≤
      ((2 * m) ^ m * (m * (m * (m * m)))) * ((maxForbDeg F : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹)^2) := by
    intro r hr
    have h3 : ∀ c ∈ (twice F m).filter (fun c => numLinks c = r),
        ((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) = ((Fintype.card V : ℝ)⁻¹) ^ (2 * r) :=
      fun c hc => by rw [(mem_filter.1 hc).2]
    rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h4 : (twice F m).filter (fun c => numLinks c = 0) = ∅ := by
        classical
        refine filter_eq_empty_iff.2 fun c hc h5 => ?_
        obtain ⟨k, -⟩ := (mem_filter.1 hc).2
        have h6 : link c k ∈ univ.image (link c) := mem_image_of_mem _ (mem_univ k)
        rw [numLinks, card_eq_zero] at h5
        rw [h5] at h6
        exact absurd h6 (notMem_empty _)
      rw [h4]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
    have h4 : (((twice F m).filter fun c => numLinks c = r).card : ℝ) ≤
        (2 * m) ^ m * (m * (m * (m * m))) * ((maxForbDeg F : ℝ)^2 * (Fintype.card V : ℝ) ^ (2 * r - 2)) := by
      have h5 : (((twice F m).filter fun c => numLinks c = r).card : ℝ) ≤
          (2 * r) ^ m * (m * (m * (m * m))) * ((maxForbDeg F : ℝ)^2 * (Fintype.card V : ℝ) ^ (2 * r - 2)) := by
        exact_mod_cast card_twice F m r
      refine h5.trans ?_
      have h6 : (r : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      gcongr
    calc _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (2 * m) ^ m * (m * (m * (m * m))) * ((maxForbDeg F : ℝ)^2 * (((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹) ^
            (2 * r - 2) * ((Fintype.card V : ℝ)⁻¹)^2)) := by
          conv_lhs => rw [show 2 * r = (2 * r - 2) + 2 by omega, pow_add]
          rw [Nat.add_sub_cancel, mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hN0.ne', one_pow, one_mul]
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]; push_cast; ring

end TdHost.LocalLaw
end
end
