module

public import TdHost.Reserve
public import TdHost.Pinning

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Reserve Colour.Palette
variable {V : Type} [Fintype V]

def delta (G : SimpleGraph V) (d : V → ℕ) (v : V) := d v + forbDeg G v

def edges (G : SimpleGraph V) := G.edgeFinset.card

lemma total_delta (G : SimpleGraph V) (d : V → ℕ) :
    ∑ v, delta G d v = (∑ v, d v) + 2*edges G := by
  simp only [delta,sum_add_distrib,sum_forbDeg,edges]

variable {n k : ℕ} {R : Finset (Fin n)} {F : SimpleGraph (Fin n)} {τ : ReservePattern R}

def rho (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) := ∑ r : R, forbDeg F r

def cross (F : SimpleGraph (Fin n)) (v : Outside R) :=
  univ.filter fun r : R => F.Adj r v

lemma cross_card (h : Clean F τ) (v : Outside R) : (cross F v).card ≤ 1 :=
  card_le_one.mpr fun r hr s hs => h.separate r s _ (mem_filter.mp hr).2 (mem_filter.mp hs).2

lemma split_degree (F : SimpleGraph (Fin n)) (v : Outside R) :
    (cross F v).card + forbDeg (induced F R) v = forbDeg F v := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun u => u ∈ R)
    (fun u => if F.Adj v u then (1:ℕ) else 0)
  unfold cross forbDeg Local.forbDeg
  simp only [sum_boole,Nat.cast_id] at e
  simp only [induced,SimpleGraph.comap_adj,inc,Function.Embedding.subtype_apply,
    F.adj_comm (v:Fin n)] at e ⊢
  convert e using 1; congr!

lemma lost_edges (h : Clean F τ) :
    edges (induced F R) + rho F R = PalomarTdHost.edgeCount F := by
  have a : (∑ v : Outside R, (cross F v).card) = rho F R := by
    have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Outside R))) (t := (univ : Finset ↥R))
      (fun (v : Outside R) (r : R) => F.Adj r v)
    refine eq.trans ?_
    unfold rho
    exact sum_congr rfl fun r _ => row_card h r
  have b := Fintype.sum_subtype_add_sum_subtype (fun u => u ∈ R) (forbDeg F)
  have b' : rho F R + (∑ v : Outside R, forbDeg F v) = ∑ v, forbDeg F v := by
    unfold rho
    convert b using 1; congr!
  clear b
  have b := b'
  simp_rw [← split_degree F,sum_add_distrib,a] at b
  rw [sum_forbDeg,sum_forbDeg] at b
  unfold edges PalomarTdHost.edgeCount
  omega

lemma named_size (s : Fin k ≃ R) : R.card = k := by simpa using (Fintype.card_congr s).symm

lemma total_support_size (h : Clean F τ) (s : Fin k ≃ R) :
    D (K F τ s.toEmbedding) + 2*k*k + rho F R = k*(n+1) := by
  have a := sum_congr (s₁ := univ) rfl fun i _ => support_size h s.toEmbedding i
  rw [sum_add_distrib,sum_add_distrib,← Palettes.total_support,sum_const,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,named_size s] at a
  have e : (∑ i, forbDeg F (s.toEmbedding i)) = rho F R :=
    Equiv.sum_comp s (fun r => forbDeg F r)
  rw [e] at a
  convert a using 1
  ring

lemma free_degree (h : Clean F τ) (s : Fin k ≃ R) (v : Outside R) :
    (K F τ s.toEmbedding v).card + (cross F v).card = dStar τ v := by
  let A := reserve τ v
  have sub : cross F v ⊆ A := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨e,_,rfl⟩
    exact h.avoid r e (mem_filter.mp hr).2
  have eq : (K F τ s.toEmbedding v).map s.toEmbedding = A \ cross F v := by
    ext r
    obtain ⟨i,rfl⟩ := s.surjective r
    simp [K,A,reserve,cross]
  rw [← card_map s.toEmbedding,eq,card_sdiff_add_card_eq_card sub,reserve_degree]

/-- (10.2) retains the simultaneous loss of one forbidden and one free edge. -/
theorem final_list (h : Clean F τ) (s : Fin k ≃ R) (v : Outside R) :
    delta (induced F R) (fun w => (K F τ s.toEmbedding w).card) v +
      (if v ∈ X F τ then 2 else 0) = k + forbDeg F v := by
  have e := free_degree h s v
  rw [dStar,named_size s] at e
  have b := split_degree F v
  have c := cross_card h v
  simp only [delta]
  by_cases hv : v ∈ Set.range τ
  · obtain ⟨q,rfl⟩ := hv
    have a : (cross F (τ q)).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr
      fun r _ => h.avoid r q)
    have hk := card_le_card (pair_subset q)
    rw [pair_card,named_size s] at hk
    rw [ite_eq_left (show τ q ∈ X F τ from mem_union_left _ (mem_map.mpr ⟨q,mem_univ _,rfl⟩))]
    rw [ite_eq_left (Set.mem_range_self q)] at e
    omega
  rw [ite_eq_right hv] at e
  have hx : v ∈ X F τ ↔ (cross F v).Nonempty := by
    simp only [X,mem_union,mem_map,mem_univ,true_and,mem_biUnion,row,mem_filter,cross,
      Finset.Nonempty]
    exact or_iff_right hv
  simp only [hx,← card_pos]
  split <;> omega

theorem final_parity (h : Clean F τ) (hd : PalomarTdHost.IsDivisible F)
    (s : Fin k ≃ R) (v : Outside R) :
    delta (induced F R) (fun w => (K F τ s.toEmbedding w).card) v % 2 =
      (Fintype.card (Outside R)-1)%2 := by
  have a := outside_card R
  rw [named_size s] at a
  have b := hd.1 v
  rw [vdeg_eq] at b
  have c := final_list h s v
  have := Fintype.card_pos_iff.mpr (show Nonempty (Outside R) from ⟨v⟩)
  split at c <;> omega

lemma twice_choose (m : ℕ) : 2*m.choose 2 = m*(m-1) := by
  rw [Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

/-- (10.3) before division by six. -/
theorem level_identity (h : Clean F τ) (s : Fin k ≃ R) :
    let N := Fintype.card (Outside R)
    let P := K F τ s.toEmbedding
    let D₁ := ∑ v, delta (induced F R) (fun w => (P w).card) v
    N*(N-1) + 6*k.choose 2 + 3*D P + 2*PalomarTdHost.edgeCount F =
      n*(n-1) + D₁ := by
  dsimp only
  rw [total_delta]
  have a := outside_card R
  rw [named_size s] at a
  have b := total_support_size h s
  have c := lost_edges h
  have t (m : ℕ) : m*(m-1)+m=m*m := by cases m <;> simp; ring
  change _ = n*(n-1) + (D (K F τ s.toEmbedding) + _)
  nlinarith only [t n,t (Fintype.card (Outside R)),t k,b,c,twice_choose k,
    congrArg (fun m => m*m) a,congrArg (fun m => k*m) a,a]

theorem level_six (h : Clean F τ) (hd : PalomarTdHost.IsDivisible F)
    (hm : maxForbDeg F ≤ k) (s : Fin k ≃ R) :
    6 ∣ Fintype.card (Outside R)*(Fintype.card (Outside R)-1) -
      ∑ v, delta (induced F R) (fun w => (K F τ s.toEmbedding w).card) v := by
  have e := level_identity h s
  dsimp only at e
  have t := twice_choose n
  have u := hd.2
  have a := Palettes.total_even (admissible h hd hm (by rw [named_size s]; omega) s.toEmbedding)
  rw [Nat.even_iff] at a
  omega

#print axioms lost_edges
#print axioms final_list
#print axioms level_identity
#print axioms level_six

end TdHost.Evaluation
end
end
