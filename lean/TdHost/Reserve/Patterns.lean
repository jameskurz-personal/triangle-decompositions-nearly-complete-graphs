module

public import TdHost.Palettes
public import TdHost.Inputs
public import StsV4.Three.Reduction

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open StsV4.Colour.Palette
variable {n k : ℕ} {R : Finset (Fin n)} {F : SimpleGraph (Fin n)} {τ : ReservePattern R}

/-- The order on the reserve names its points. The injection names the third points. -/
structure Clean (F : SimpleGraph (Fin n)) (τ : ReservePattern R) : Prop where
  independent : ∀ r s : R, ¬ F.Adj r s
  separate : ∀ r s : R, ∀ v, F.Adj r v → F.Adj s v → r = s
  avoid : ∀ r : R, ∀ e, ¬ F.Adj r (τ e)

abbrev Pattern (F : SimpleGraph (Fin n)) (k : ℕ) :=
  Σ R : Finset (Fin n), (Fin k ≃ R) × {τ : ReservePattern R // Clean F τ}

def induced (F : SimpleGraph (Fin n)) (R : Finset (Fin n)) := F.comap (inc R)

def K (F : SimpleGraph (Fin n)) (τ : ReservePattern R) (s : Fin k ↪ R)
    (v : Outside R) : Finset (Fin k) :=
  univ.filter fun i => v ∈ palette τ (s i) ∧ ¬ F.Adj (s i) v

def row (F : SimpleGraph (Fin n)) (r : R) : Finset (Outside R) :=
  univ.filter fun v => F.Adj r v

lemma row_card (h : Clean F τ) (r : R) : (row F r).card = forbDeg F r := by
  have e : (row F r).map (inc R) = univ.filter fun v => F.Adj r v := by
    ext v
    simp only [row, mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨w,a,b⟩ => b ▸ a, fun a => ⟨⟨v,fun hv => h.independent r ⟨v,hv⟩ a⟩,a,rfl⟩⟩
  rw [← card_map (inc R),e]
  rfl

lemma outside_card (R : Finset (Fin n)) : Fintype.card (Outside R) + R.card = n := by
  have e := Fintype.card_subtype_compl (fun v => v ∈ R)
  change Fintype.card (Outside R) = _ at e
  rw [Fintype.card_fin,Fintype.card_coe] at e
  have a := card_le_univ R
  rw [Fintype.card_fin] at a
  omega

/-- (9.2) in additive form, for any one of the named groups. -/
theorem support_size (h : Clean F τ) (s : Fin k ↪ R) (i : Fin k) :
    (support (K F τ s) i).card + 2*R.card + forbDeg F (s i) = n+1 := by
  have sub : row F (s i) ⊆ support (reserve τ) (s i) := by
    intro v hv
    simp only [support,reserve,mem_filter,mem_univ,true_and]
    rintro ⟨e,_,rfl⟩
    exact h.avoid _ e (mem_filter.mp hv).2
  have eq : support (K F τ s) i = support (reserve τ) (s i) \ row F (s i) := by
    ext
    simp [support,K,reserve,row]
  have a : R.card - 1 ≤ (R.card.choose 2) := by
    cases hr : R.card with
    | zero => simp
    | succ m => simp [Nat.choose_succ_succ]
  have b := Fintype.card_le_of_embedding τ
  rw [Fintype.card_coe,card_powersetCard] at b
  have c := card_le_card sub
  rw [eq,card_sdiff_of_subset sub,row_card h,reserve_support]
  rw [row_card h,reserve_support] at c
  have := outside_card R
  have := card_pos.mpr (show R.Nonempty from ⟨_,(s i).property⟩)
  omega

def X (F : SimpleGraph (Fin n)) (τ : ReservePattern R) :=
  univ.map τ ∪ (univ.biUnion fun r : R => row F r)

theorem few (τ : ReservePattern R) (h : Clean F τ) (hm : maxForbDeg F ≤ k)
    (hr : R.card ≤ 3*k) : (X F τ).card ≤ 12*k^2 := by
  apply (card_union_le ..).trans
  rw [card_map,card_univ,Fintype.card_coe,card_powersetCard]
  have a : (univ.biUnion fun r : R => row F r).card ≤ ∑ _r : R, k :=
    card_biUnion_le.trans (sum_le_sum fun r _ => by rw [row_card h]; exact (forbDeg_le_max F r).trans hm)
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at a
  exact (Nat.add_le_add (Nat.choose_le_pow _ _) a).trans (by
    calc
      _ ≤ (3*k)^2 + 3*k*k := by gcongr
      _ = _ := by ring)

lemma exceptional_sub (s : Fin k ↪ R) : exceptional (K F τ s) ⊆ X F τ := by
  intro v hv
  by_contra he
  apply (mem_filter.mp hv).2
  apply eq_univ_of_forall
  intro i
  refine mem_filter.mpr ⟨mem_univ _,?_,fun h => he (mem_union_right _
    (mem_biUnion.mpr ⟨s i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))⟩
  rintro ⟨e,_,eq⟩
  exact he (mem_union_left _ (mem_map.mpr ⟨e,mem_univ _,eq⟩))

lemma degree_lower (h : Clean F τ) (s : Fin k ↪ R) (v : Outside R) :
    k-2 ≤ (K F τ s v).card := by
  let U := univ.filter fun i => ¬(v ∈ palette τ (s i) ∧ ¬F.Adj (s i) v)
  have ha : (K F τ s v).card + U.card = k := by
    rw [K,show U = _ from rfl,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  suffices U.card ≤ 2 by omega
  by_cases he : v ∈ Set.range τ
  · obtain ⟨e,rfl⟩ := he
    rw [← card_map (s.trans (Function.Embedding.subtype _)),← pair_card e]
    apply card_le_card
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
    have hm : τ e ∈ missed τ (s i) := by
      by_contra hn
      exact (mem_filter.mp hi).2 ⟨hn,h.avoid _ _⟩
    obtain ⟨f,hf,ef⟩ := hm
    rwa [τ.injective ef] at hf
  · have adj (i) (hi : i ∈ U) : F.Adj (s i) v := by
      by_contra hn
      exact (mem_filter.mp hi).2 ⟨fun ⟨e,_,eq⟩ => he ⟨e,eq⟩,hn⟩
    exact (card_le_one.mpr fun i hi j hj => s.injective (h.separate _ _ _ (adj i hi) (adj j hj))).trans
      (by decide)

theorem admissible (h : Clean F τ) (hd : PalomarTdHost.IsDivisible F)
    (hm : maxForbDeg F ≤ k) (hr : R.card ≤ 3*k) (s : Fin k ↪ R) :
    Palettes.Admissible (K F τ s) 12 := by
  refine ⟨by simpa using degree_lower h s,by simpa using ((card_le_card (exceptional_sub s)).trans (few τ h hm hr)),fun i => ?_,fun i => ?_⟩
  · have a := hd.1 (s i)
    rw [vdeg_eq] at a
    have := support_size h s i
    have := outside_card R
    have := card_pos.mpr (show R.Nonempty from ⟨_,(s i).property⟩)
    rw [Nat.even_iff]
    omega
  · have := support_size h s i
    have := outside_card R
    have := (forbDeg_le_max F (s i)).trans hm
    rw [Fintype.card_fin]
    omega

def summand (p : Pattern F k) : ℝ :=
  let P := K F p.2.2.val p.2.1.toEmbedding
  meanCol P * (Omega (induced F p.1) (fun v => (P v).card)).card

def reserveSum (F : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ p : Pattern F k, summand p

#print axioms support_size
#print axioms admissible

end TdHost.Reserve
end
end
