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


open Reserve Reserve.Return Host
variable {n k r : ℕ} {F : SimpleGraph (Fin n)} {R : Finset (Fin n)}

def apart (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  (∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y) ∧
  (∀ x ∈ R, ∀ y ∈ R, ∀ v, F.Adj x v → F.Adj y v → x = y)

def ban (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  R ∪ R.biUnion (nbh F) ∪ (R.biUnion (nbh F)).biUnion (nbh F)

lemma ban_size (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hr : R.card ≤ k) :
    (ban F R).card ≤ 3*k^3 := by
  have b (S : Finset (Fin n)) := Colour.Disjoint.unions (U := S) (f := nbh F) (m := k)
    (fun r _ => maxForbDeg_le_iff.mp hm r)
  apply (card_union_le ..).trans
  apply (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hr (b R))) (b _)).trans
  refine le_trans (b := k+k*k+k*k*k) ?_ ?_
  · gcongr
    exact (b R).trans (by gcongr)
  have j := Nat.pow_le_pow_right hk (by decide : 2 ≤ 3)
  nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) k]

lemma added {x : Fin n} (h : apart F R) (g : x ∉ ban F R) : x ∉ R ∧ apart F (insert x R) := by
  have a (u) (hu : u ∈ R) : ¬F.Adj u x :=
    fun e => g (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_nbh.mpr e⟩)))
  have b (u) (hu : u ∈ R) (v) (e : F.Adj u v) (f : F.Adj x v) : False :=
    g (mem_union_right _ (mem_biUnion.mpr
      ⟨v,mem_biUnion.mpr ⟨u,hu,mem_nbh.mpr e⟩,mem_nbh.mpr f.symm⟩))
  refine ⟨fun e => g (mem_union_left _ (mem_union_left _ e)),?_,?_⟩
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|p <;> rcases mem_insert.mp hv with rfl|q
    · exact F.loopless.irrefl _
    · exact fun e => a _ q e.symm
    · exact a _ p
    exact h.1 _ p _ q
  intro u hu v hv w d e
  rcases mem_insert.mp hu with rfl|p <;> rcases mem_insert.mp hv with rfl|q
  · rfl
  · exact (b _ q _ e d).elim
  · exact (b _ p _ d e).elim
  exact h.2 _ p _ q _ d e

def good (F : SimpleGraph (Fin n)) (r : ℕ) :=
  univ.filter fun f : Fin r → Fin n => Function.Injective f ∧ apart F (univ.image f)

lemma greedy (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hr : r ≤ k) :
    (n-3*k^3)^r ≤ (good F r).card := by
  induction r with
  | zero =>
    have a : good F 0 = univ := eq_univ_of_forall fun f => mem_filter.mpr
      ⟨mem_univ _,Function.injective_of_subsingleton _,by simp [apart]⟩
    simp [a]
  | succ r ih =>
    let A := good F r
    let U := fun f : Fin r → Fin n => (ban F (univ.image f))ᶜ
    let cons : (Σ _f : Fin r → Fin n, Fin n) → Fin (r+1) → Fin n :=
      fun t => Fin.cons t.2 t.1
    have inj : Function.Injective cons := by
      rintro ⟨f,x⟩ ⟨g,y⟩ e
      have a : x = y := by simpa [cons] using congrFun e 0
      have b : f = g := funext fun i => by simpa [cons] using congrFun e i.succ
      subst x g
      rfl
    rw [pow_succ]
    apply (Nat.mul_le_mul_right _ (ih (by omega))).trans
    calc
      _ = ∑ _f ∈ A, (n-3*k^3) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ f ∈ A, (U f).card := by
        apply sum_le_sum
        intro f _
        rw [show U f = _ from rfl,card_compl,Fintype.card_fin]
        exact Nat.sub_le_sub_left (ban_size hm hk (card_image_le.trans (by simp; omega))) _
      _ = (A.sigma U).card := (card_sigma ..).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn cons _ inj.injOn
        rintro ⟨f,x⟩ ht
        obtain ⟨hf,hx⟩ := mem_sigma.mp ht
        obtain ⟨_,fi,a⟩ := mem_filter.mp hf
        obtain ⟨b,c⟩ := added a (mem_compl.mp hx)
        have e : univ.image (Fin.cons x f : Fin (r+1) → Fin n) = insert x (univ.image f) := by
          ext z
          simp [Fin.exists_fin_succ,eq_comm]
        exact mem_filter.mpr ⟨mem_univ _,Fin.cons_injective_iff.mpr
          ⟨fun ⟨i,hi⟩ => b (mem_image.mpr ⟨i,mem_univ _,hi⟩),fi⟩,
          by dsimp [cons]; rw [e]; exact c⟩

def allowed (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) :=
  (R ∪ R.biUnion (nbh F))ᶜ

lemma fibre_lower (h : apart F R) (hr : R.card = k) (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) :
    (n-3*k^2)^k.choose 2 ≤ Fintype.card {t : ReservePattern R // Clean F t} := by
  let U := allowed F R
  let i : U ↪ Outside R := ⟨fun v => ⟨v,fun a => mem_compl.mp v.property (mem_union_left _ a)⟩,
    fun _ _ e => Subtype.ext (congrArg (fun z : Outside R => z.val) e)⟩
  let f : (↥(R.powersetCard 2) ↪ U) → {t : ReservePattern R // Clean F t} := fun t =>
    ⟨t.trans i,fun x y => h.1 _ x.property _ y.property,
      fun x y v a b => Subtype.ext (h.2 _ x.property _ y.property _ a b),
      fun x q a => mem_compl.mp (t q).property
        (mem_union_right _ (mem_biUnion.mpr ⟨x,x.property,mem_nbh.mpr a⟩))⟩
  have j : Function.Injective f := fun _ _ e => Function.Embedding.ext fun v =>
    i.injective (DFunLike.congr_fun (congrArg Subtype.val e) v)
  apply le_trans _ (Fintype.card_le_of_injective f j)
  rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe,card_powersetCard,hr]
  have b := Colour.Disjoint.unions (U := R) (f := nbh F) (m := k)
    (fun r _ => maxForbDeg_le_iff.mp hm r)
  have q : n ≤ U.card+2*k^2 := by
    have c := card_union_le R (R.biUnion (nbh F))
    rw [hr] at b c
    unfold U allowed
    rw [card_compl,Fintype.card_fin]
    have : k + k*k ≤ 2*k^2 := by nlinarith
    omega
  have a : k.choose 2 ≤ k^2 := Nat.choose_le_pow _ _
  suffices ∀ r ≤ k.choose 2, (n-3*k^2)^r ≤ U.card.descFactorial r from this _ le_rfl
  intro r v
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))


lemma count_bounds (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) :
    (n-3*k^3)^k*(n-3*k^2)^k.choose 2 ≤ Fintype.card (Pattern F k) ∧
      Fintype.card (Pattern F k) ≤ n.descFactorial k * (n-k)^k.choose 2 := by
  let g (u : Enum n k) := Fintype.card {t : ReservePattern u.1 // Clean F t}
  have a : Fintype.card (Pattern F k) = ∑ u, g u := by
    unfold Pattern g
    rw [Fintype.card_sigma,Fintype.sum_sigma]
    apply sum_congr rfl
    intro R _
    trans ∑ _ : Fin k ≃ R, Fintype.card {t : ReservePattern R // Clean F t}
    · rw [Fintype.card_prod,sum_const,card_univ,smul_eq_mul]
    rfl
  rw [a]
  let e : Enum n k ≃ (Fin k ↪ Fin n) :=
    (enumEquiv n k).trans ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x,x.injective⟩,fun _ => rfl,fun _ => rfl⟩
  have j : Fintype.card (Enum n k) = n.descFactorial k := by
    rw [Fintype.card_congr e,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  constructor
  · let A := univ.filter fun u : Enum n k => apart F u.1
    have b : (good F k).card ≤ A.card := by
      let f (x : ↥(good F k)) := (enumEquiv n k).symm ⟨x.val,(mem_filter.mp x.property).2.1⟩
      have i : Function.Injective f := fun _ _ h =>
        Subtype.ext (congrArg (fun a : {f : Fin k → Fin n // Function.Injective f} => a.val) ((enumEquiv n k).symm.injective h))
      have c : ∀ x, f x ∈ A := by
        intro x
        have he : seq (f x) = x.val := congrArg Subtype.val ((enumEquiv n k).apply_symm_apply _)
        exact mem_filter.mpr ⟨mem_univ _,by rw [← seq_image,he]; exact (mem_filter.mp x.property).2.2⟩
      simpa using Fintype.card_le_of_injective (fun x => (⟨f x,c x⟩ : A))
        (fun _ _ h => i (congrArg Subtype.val h))
    apply (Nat.mul_le_mul_right _ ((greedy hm hk le_rfl).trans b)).trans
    rw [← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun u hu => fibre_lower (mem_filter.mp hu).2 (ordered u) hm hk).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [← j,← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  apply (Fintype.card_subtype_le _).trans
  unfold ReservePattern
  rw [Fintype.card_embedding_eq,card_outside,Fintype.card_fin,Fintype.card_coe,card_powersetCard,ordered]
  exact Nat.descFactorial_le_pow _ _

lemma bernoulli {n m t : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (1-t*(m:ℝ)/n)*(n:ℝ)^t ≤ ((n-m:ℕ):ℝ)^t := by
  have p : 0 < (n:ℝ) := by positivity
  have a := one_add_mul_le_pow (by
                                  rw [le_neg,neg_neg,div_le_iff₀ p]
                                  have : (m:ℝ) ≤ n := by exact_mod_cast hm
                                  linarith : (-2:ℝ) ≤ -(m/(n:ℝ))) t
  have b := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (n:ℝ)^t)
  rw [← mul_pow,show (1+ -(m/(n:ℝ)))*n = ((n-m:ℕ):ℝ) by rw [Nat.cast_sub hm]; field_simp; ring] at b
  convert b using 1
  ring

def population (n k : ℕ) := (n.descFactorial k:ℝ)*((n-k:ℕ):ℝ)^k.choose 2

theorem pattern_count (hm : maxForbDeg F ≤ k) (hk : 660 ≤ k) (hn : k^100 ≤ n) :
    (1-3*(k:ℝ)^4/n)^2 * population n k ≤ Fintype.card (Pattern F k) ∧
      (Fintype.card (Pattern F k):ℝ) ≤ population n k := by
  obtain ⟨h,c,_⟩ := costs hk hn
  have u := Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 3)
  have p : 0 < n := lt_of_lt_of_le (by positivity) h
  have t : 0 ≤ 1-3*(k:ℝ)^4/n := by
    have e : 660/(k:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
    exact sub_nonneg.mpr ((show 3*(k:ℝ)^4/n ≤ 660*(k:ℝ)^4/n by gcongr; norm_num).trans (c.trans e))
  obtain ⟨a,b⟩ := count_bounds hm (by omega)
  unfold population
  refine ⟨le_trans ?_ (Nat.cast_le.mpr a),by exact_mod_cast b⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,sq,mul_mul_mul_comm]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · refine le_trans ?_ (bernoulli p (by omega : 3*k^3 ≤ n))
    push_cast
    rw [show (k:ℝ)*(3*k^3) = 3*k^4 by ring]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow n k) t
  refine le_trans ?_ (bernoulli p (by omega : 3*k^2 ≤ n))
  apply mul_le_mul _ (by gcongr; omega) (by positivity) (by
    apply le_trans t
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    calc
      _ ≤ (k:ℝ)^2*(3*k^2) := by gcongr; exact_mod_cast Nat.choose_le_pow k 2
      _ = _ := by ring)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  calc
    _ ≤ (k:ℝ)^2*(3*k^2) := by gcongr; exact_mod_cast Nat.choose_le_pow k 2
    _ = _ := by ring

#print axioms pattern_count

end TdHost.Evaluation
end
end
