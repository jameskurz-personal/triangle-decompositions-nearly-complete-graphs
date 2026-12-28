module

public import TdHost.Reserve.Iteration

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

variable (σ : ReservePattern S)

/-- Keep the third points on the last group fixed throughout the return. -/
def fixed (F : SimpleGraph (Fin n)) (σ : ReservePattern S) (R : Finset (Fin n)) :=
  (stages F S R).filter (Realizes σ)

lemma mem_fixed : B ∈ fixed F σ R ↔ Stage F S R B ∧ Realizes σ B := by simp [fixed]

lemma survives (hs : S ⊆ R) (hx : x ∉ R) (h : Stage F S (insert x R) C) :
    Realizes σ (drop S C x) ↔ Realizes σ C := by
  refine ⟨fun a q => (mem_filter.mp (a q)).1,fun a q => mem_filter.mpr ⟨a q,.inl ?_⟩⟩
  intro g
  have e : x = (σ q).val := (mem_insert.mp g).resolve_right (fun j => hx (hs (pair_subset q j)))
  exact h.nice.thin _ (a q) (insert_subset (by rw [← e]; simp)
    ((pair_subset q).trans (hs.trans (subset_insert ..))))

lemma fixed_fibre (hs : S ⊆ R) (hx : x ∉ R) :
    (fixed F σ (insert x R)).card = ∑ B ∈ fixed F σ R, (fibre F S R x B).card := by
  rw [card_eq_sum_card_fiberwise (t := fixed F σ R) (f := fun C => drop S C x) (by
    intro C h
    obtain ⟨a,b⟩ := (mem_fixed σ).mp h
    exact (mem_fixed σ).mpr ⟨retreat a hs hx,(survives σ hs hx a).mpr b⟩)]
  apply sum_congr rfl
  intro B hb
  congr 1
  ext C
  simp only [fibre,mem_filter,mem_fixed,mem_stages]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨a,rfl⟩
  exact ⟨⟨a,(survives σ hs hx a).mp ((mem_fixed σ).mp hb).2⟩,rfl⟩

lemma fixed_progress (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) :
    Progress (fixed F σ) S k := by
  intro R hs hr
  dsimp only
  rw [sum_congr rfl (fun x hx => fixed_fibre σ (F := F) hs (mem_compl.mp hx)),sum_comm]
  constructor
  · rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro B hB
    have h := ((mem_fixed σ).mp hB).1
    have w := many_safe h hs hm hr hk
    have sub : univ.filter (Safe F S R B) ⊆ Rᶜ :=
      fun _ g => mem_compl.mpr (mem_filter.mp g).2.out
    calc
      _ ≤ (univ.filter (Safe F S R B)).card*S.card.factorial :=
        Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr w)
      _ = ∑ _x ∈ univ.filter (Safe F S R B), S.card.factorial := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (Safe F S R B), (fibre F S R x B).card :=
        sum_le_sum fun x hx => fibre_exact hs h (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset sub
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro B _
  exact (sum_le_sum (s := Rᶜ) (fun x hx => fibre_small (F := F) hs (mem_compl.mp hx) B)).trans_eq
    (by rw [sum_const,card_compl,Fintype.card_fin,smul_eq_mul])

def Extends (τ : ReservePattern R) := ∀ e, ∃ q, patternBlock σ e = patternBlock τ q

lemma fixed_sum (hs : S ⊆ R) :
    (fixed F σ R).card = ∑ τ : {t : ReservePattern R // Clean F t ∧ Extends σ t},
      Fintype.card (At F S τ.val) := by
  rw [← Fintype.card_sigma,← Fintype.card_coe]
  let f : (Σ τ : {t : ReservePattern R // Clean F t ∧ Extends σ t}, At F S τ.val) →
      ↥(fixed F σ R) := fun a => ⟨a.2.val,(mem_fixed σ).mpr ⟨a.2.property.1,fun e => by
        obtain ⟨q,w⟩ := a.1.property.2 e
        rw [w]
        exact a.2.property.2 q⟩⟩
  symm
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨τ,⟨B,h,a⟩⟩ ⟨t,⟨C,g,b⟩⟩ e
    have eq : B = C := congrArg Subtype.val e
    subst C
    have : τ = t := Subtype.ext (Realizes.unique h.pack a b)
    subst t
    rfl
  rintro ⟨B,h⟩
  obtain ⟨g,b⟩ := (mem_fixed σ).mp h
  obtain ⟨τ,a⟩ := good_of_nice g.pack g.nice
  have w : Extends σ τ := by
    intro e
    refine big_block g.pack a (b e) ?_
    obtain ⟨u,ub,ur,v,vb,vr,ne⟩ := big_iff (τ := σ) e
    exact ⟨u,ub,hs ur,v,vb,hs vr,ne⟩
  exact ⟨⟨⟨τ,stage_clean g a,w⟩,⟨B,g,a⟩⟩,rfl⟩

open Three.TwoReserves (last)

lemma fixed_two (s : Three.Exchangeable.Split R k) (eq : last s = S) :
    ((fixed F σ R).card:ℝ) = ∑ τ : {t : ReservePattern R // Clean F t ∧ Extends σ t},
      two (induced F R) (groups F τ.val s) := by
  subst S
  rw [fixed_sum σ (Three.TwoReserves.last_sub s),Nat.cast_sum]
  exact sum_congr rfl fun τ _ => large_count s τ.val τ.property.1

/-- Step 4 for each individual clean last pattern. The loop sums over
ordered choices of the other 2k points. Its inner count is given by fixed_two. -/
theorem step4_pattern (hc : Clean F σ) (u : Fin k ≃ S)
    (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hn : 330*k^3 ≤ n) :
    let count := loop (fixed F σ) S (2*k)
    let main := (Omega (induced F S) (fun v => (K F σ u.toEmbedding v).card)).card *
      (((n-k).descFactorial (2*k):ℝ) * (k.factorial:ℝ)^(2*k))
    (1-660*(k:ℝ)^4/n) * main ≤ count ∧ (count:ℝ) ≤ main := by
  have h : S.card = k := by simpa using (Fintype.card_congr u).symm
  have e : (fixed F σ S).card = Fintype.card (At F S σ) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => mem_fixed σ)
  have a := loop_estimate h (fixed_progress σ hm hk) hk hn
  rw [e,small_count hc u] at a
  exact a

#print axioms fixed_two
#print axioms step4_pattern

end TdHost.Reserve.Return
end
end
