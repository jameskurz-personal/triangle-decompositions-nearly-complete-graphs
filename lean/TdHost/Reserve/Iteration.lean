module

public import TdHost.Reserve.Large
public import TdHost.Reserve.First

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

open Real
def loop (U : Finset (Fin n) → Finset (Blocks n)) (R : Finset (Fin n)) (m : ℕ) : ℕ :=
  ∑ f : Fin m → Fin n, if Function.Injective f ∧ ∀ i, f i ∉ R then
    (U (R ∪ univ.image f)).card else 0

variable {U : Finset (Fin n) → Finset (Blocks n)}

lemma loop_zero : loop U R 0 = (U R).card := by
  simp [loop,Function.injective_of_subsingleton]

lemma loop_succ (m : ℕ) :
    loop U R (m+1) = ∑ x ∈ Rᶜ, loop U (insert x R) m := by
  rw [loop,← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp,Fintype.sum_prod_type,
    ← sum_filter_of_ne (p := fun x => x ∉ R) (by
      intro x _ h
      by_contra hx
      apply h
      apply sum_eq_zero
      intro f _
      rw [ite_eq_right]
      exact fun g => by simpa [hx] using g.2 0)]
  have e : (univ.filter fun x => x ∉ R) = Rᶜ := by ext; simp
  rw [e]
  refine sum_congr rfl fun x hx => sum_congr rfl fun f _ => ?_
  have a : (Fin.consEquiv fun _ : Fin (m+1) => Fin n) (x,f) =
      (Fin.cons x f : Fin (m+1) → Fin n) := rfl
  have b : univ.image (Fin.cons x f : Fin (m+1) → Fin n) = insert x (univ.image f) := by
    ext; simp [Fin.exists_fin_succ,eq_comm]
  rw [a,b,union_insert,insert_union]
  congr 1
  simp [Fin.cons_injective_iff,Fin.forall_fin_succ,mem_compl.mp hx,Set.mem_range]
  grind

def Progress (U : Finset (Fin n) → Finset (Blocks n)) (S : Finset (Fin n)) (k : ℕ) :=
  ∀ R : Finset (Fin n), S ⊆ R → R.card ≤ 3*k →
    let count := ∑ x ∈ Rᶜ, (U (insert x R)).card
    (U R).card * ((n-330*k^3)*S.card.factorial) ≤ count ∧
      count ≤ (U R).card * ((n-R.card)*S.card.factorial)

lemma loop_bounds {m : ℕ} (hs : S ⊆ R) (hm : Progress U S k) (hr : R.card + m ≤ 3*k)
    (hn : 3*k ≤ n) :
    (U R).card * ((n-330*k^3)*S.card.factorial)^m ≤ loop U R m ∧
    loop U R m ≤ (U R).card * ((n-R.card).descFactorial m * S.card.factorial^m) := by
  induction m generalizing R with
  | zero => simp [loop_zero]
  | succ m ih =>
    have t (x) (hx : x ∈ Rᶜ) := ih (R := insert x R) (hs.trans (subset_insert ..)) (by
      rw [card_insert_of_notMem (mem_compl.mp hx)]; omega)
    obtain ⟨a,b⟩ := hm R hs (by omega)
    rw [loop_succ]
    constructor
    · apply le_trans _ (sum_le_sum fun x hx => (t x hx).1)
      rw [← sum_mul,pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ a
    apply (sum_le_sum fun x hx => (t x hx).2).trans
    have e (x) (hx : x ∈ Rᶜ) :
        n - (insert x R).card = n-R.card-1 := by rw [card_insert_of_notMem (mem_compl.mp hx)]; omega
    rw [sum_congr rfl (fun x hx => by rw [e x hx]),← sum_mul]
    apply (Nat.mul_le_mul_right _ b).trans_eq
    have u : (n-R.card).descFactorial (m+1) =
        (n-R.card)*(n-R.card-1).descFactorial m := by
      generalize h : n-R.card = q
      cases q with
      | zero => omega
      | succ q => rw [Nat.succ_descFactorial_succ,Nat.add_sub_cancel]
    rw [u,pow_succ']
    ring

/-- Step 4 for any family with the same one-point fibres. Each of the other 2k roots contributes exactly k! labels. -/
theorem loop_estimate (hs : S.card = k) (hm : Progress U S k) (hk : 1 ≤ k) (hn : 330*k^3 ≤ n) :
    let factor := ((n-k).descFactorial (2*k):ℝ) * (k.factorial:ℝ)^(2*k)
    (1-660*(k:ℝ)^4/n) * ((U S).card * factor) ≤ loop U S (2*k) ∧
      (loop U S (2*k):ℝ) ≤ (U S).card * factor := by
  have j : k ≤ k^3 := Nat.le_self_pow (by decide) _
  have u := loop_bounds (m := 2*k) (Subset.refl S) hm (by omega) (by omega)
  rw [hs] at u
  dsimp only
  refine ⟨?_,by exact_mod_cast u.2⟩
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a : (330:ℝ)*k^3 ≤ n := by exact_mod_cast hn
  have v : (1-660*(k:ℝ)^4/n)*((n-k).descFactorial (2*k):ℝ) ≤ ((n-330*k^3:ℕ):ℝ)^(2*k) := by
    by_cases e : 0 ≤ 1-660*(k:ℝ)^4/n
    · calc
        _ ≤ (1-660*(k:ℝ)^4/n)*(n:ℝ)^(2*k) := by
          gcongr
          exact_mod_cast (Nat.descFactorial_le_pow (n-k) (2*k)).trans
            (Nat.pow_le_pow_left (Nat.sub_le ..) _)
        _ ≤ (1+(-(330*(k:ℝ)^3/n)))^(2*k) * (n:ℝ)^(2*k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply le_trans _ (one_add_mul_le_pow (by rw [le_neg,neg_neg,div_le_iff₀ np]; linarith :
            (-2:ℝ) ≤ -(330*(k:ℝ)^3/n)) (2*k))
          push_cast
          exact le_of_eq (by ring)
        _ = _ := by
          rw [← mul_pow,Nat.cast_sub hn]
          push_cast
          congr 1
          field_simp
          ring
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) (by positivity)).trans (by positivity)
  have b := Nat.cast_le (α := ℝ) |>.mpr u.1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,mul_pow] at b
  apply le_trans _ b
  rw [mul_left_comm,← mul_assoc (1-660*(k:ℝ)^4/n)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (by positivity)) (by positivity)

abbrev iter (F : SimpleGraph (Fin n)) (S R : Finset (Fin n)) (m : ℕ) :=
  loop (stages F S) R m

/-- Step 4 for a fixed named last group, summed over its third-point
injections. Each of the other 2k roots contributes exactly k! labels. -/
theorem step4 (hs : S.card = k) (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hn : 330*k^3 ≤ n) :
    let factor := ((n-k).descFactorial (2*k):ℝ) * (k.factorial:ℝ)^(2*k)
    (1-660*(k:ℝ)^4/n) * ((stages F S S).card * factor) ≤ iter F S S (2*k) ∧
      (iter F S S (2*k):ℝ) ≤ (stages F S S).card * factor := by
  exact loop_estimate hs (fun _ h r => count_next h hm r hk) hk hn

#print axioms step4

end TdHost.Reserve.Return
end
end
