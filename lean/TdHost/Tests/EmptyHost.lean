module

public import TdHost.Tests.Strong

/-!
# Lemma 3.3: the union bound and the relabelling of the points

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The last part of the proof of Lemma 3.3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete
Graphs*. `strong_fin` is the statement on the points `Fin N`, and `strong_card` is the statement on an arbitrary finite
set of points.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost

open Finset StsV4 StsV4.Host

/-- **The strong tests** (3.10) with the constant `C`, at the scale `h`. -/
structure StrongTests {V : Type} [Fintype V] [DecidableEq V] (C h : ℝ) (A : SimpleGraph V) : Prop where
  rect : ∀ S T : Finset V, |edgesIn A S T - h / Fintype.card V * (S.card * T.card)| ≤
    C * √(h * (S.card * T.card) * Real.log (Fintype.card V))
  rows : ∀ u v, u ≠ v → ((nbh A u ∩ nbh A v).card : ℝ) ≤ C * √(h * Real.log (Fintype.card V))

end TdHost

namespace TdEmpty

open Finset StsV4 StsV4.Host TdHost.Inputs TdHost
open scoped Classical

lemma card_exists_le {α ι : Type} (O : Finset α) (I : Finset ι) (R : ι → α → Prop) :
    ((O.filter fun P => ∃ i ∈ I, R i P).card : ℝ) ≤ ∑ i ∈ I, ((O.filter fun P => R i P).card : ℝ) := by
  have h : (O.filter fun P => ∃ i ∈ I, R i P) ⊆ I.biUnion fun i => O.filter fun P => R i P := by
    intro P hP
    obtain ⟨h1, i, hi, h2⟩ := mem_filter.1 hP
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨h1, h2⟩⟩
  exact_mod_cast (card_le_card h).trans card_biUnion_le

/-- The constant of the strong tests for the failure probability `N^{-K}`. -/
noncomputable def cS (C₀ : ℝ) (K : ℕ) : ℝ := (cR C₀ + cE + (K + 4) + 2) + (cQ C₀ + (K + 4))

/-- **Lemma 3.3 on the points `Fin N`.** -/
theorem strong_fin {N : ℕ} {d : Fin N → ℕ} {C₀ h : ℝ} (H : Big C₀ h N) (hC : 0 ≤ C₀)
    (hd : ∀ v, |(d v : ℝ) - h| ≤ C₀ * sig h N) (K : ℕ) :
    (((Omega ⊥ d).filter fun P => ¬StrongTests (cS C₀ K) h (leaveGraph P)).card : ℝ) ≤
      ((N : ℝ) ^ K)⁻¹ * (Omega (⊥ : SimpleGraph (Fin N)) d).card := by
  have hN := H.N_pos
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast H.four_le
  have hl := H.log_ge
  have hh := H.h_pos
  have hcE := cE_pos
  have hcR : 0 < cR C₀ := by unfold cR; positivity
  have hcQ : 0 < cQ C₀ := by unfold cQ; positivity
  set L := Real.log N with hL
  set c : ℝ := ((Omega (⊥ : SimpleGraph (Fin N)) d).card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hM : (0 : ℝ) ≤ K + 4 := by positivity
  have hexp : Real.exp (-(((K : ℝ) + 4) * L)) = ((N : ℝ) ^ (K + 4))⁻¹ := by
    rw [Real.exp_neg, show ((K : ℝ) + 4) * L = ((K + 4 : ℕ) : ℝ) * L by push_cast; ring, Real.exp_natCast_mul, hL,
      Real.exp_log hN]
  set I := (((univ : Finset (Finset (Fin N))).erase ∅) ×ˢ ((univ : Finset (Finset (Fin N))).erase ∅)).filter
    fun p => p.1.card ≤ p.2.card with hI
  set J := (univ : Finset (Fin N × Fin N)).filter fun p => p.1 ≠ p.2 with hJ
  set R₁ : Finset (Fin N) × Finset (Fin N) → Finset (Finset (Fin N)) → Prop := fun p P =>
    (cR C₀ + cE + (K + 4) + 2) * √(h * (p.1.card * p.2.card) * L) <
      |edgesIn (leaveGraph P) p.1 p.2 - h / N * (p.1.card * p.2.card)| with hR₁
  set R₂ : Fin N × Fin N → Finset (Finset (Fin N)) → Prop := fun p P =>
    (cQ C₀ + (K + 4)) * sig h N < co P p.1 p.2 with hR₂
  -- a packing that fails the tests fails one of these
  have hsub : ((Omega ⊥ d).filter fun P => ¬StrongTests (cS C₀ K) h (leaveGraph P)) ⊆
      ((Omega ⊥ d).filter fun P => ∃ p ∈ I, R₁ p P) ∪ (Omega ⊥ d).filter fun P => ∃ p ∈ J, R₂ p P := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_filter.1 hP
    by_contra hn
    rw [mem_union, mem_filter, mem_filter, not_or] at hn
    have hn1 : ¬∃ p ∈ I, R₁ p P := fun h => hn.1 ⟨h1, h⟩
    have hn2 : ¬∃ p ∈ J, R₂ p P := fun h => hn.2 ⟨h1, h⟩
    push Not at hn1 hn2
    have key : ∀ S T : Finset (Fin N), S.card ≤ T.card →
        |edgesIn (leaveGraph P) S T - h / N * (S.card * T.card)| ≤ cS C₀ K * √(h * (S.card * T.card) * L) := by
      intro S T hST
      rcases S.eq_empty_or_nonempty with rfl | hS
      · simp [edgesIn]
      have hT : T.Nonempty := card_pos.1 (lt_of_lt_of_le hS.card_pos hST)
      have h3 := not_lt.1 (hn1 (S, T) (mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨hS.ne_empty, mem_univ _⟩,
        mem_erase.2 ⟨hT.ne_empty, mem_univ _⟩⟩, hST⟩))
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      unfold cS; linarith
    refine h2 ⟨fun S T => ?_, fun u v huv => ?_⟩
    · rw [Fintype.card_fin]
      rcases le_total S.card T.card with hST | hST
      · exact key S T hST
      · rw [edgesIn_symm, mul_comm (S.card : ℝ)]; exact key T S hST
    · rw [Fintype.card_fin, ← co_eq]
      have h3 := not_lt.1 (hn2 (u, v) (mem_filter.2 ⟨mem_univ _, huv⟩))
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      unfold cS; linarith
  -- the rectangles
  have hrect : (((Omega ⊥ d).filter fun P => ∃ p ∈ I, R₁ p P).card : ℝ) ≤ 8 * (N : ℝ) ^ 2 * ((N : ℝ) ^ (K + 4))⁻¹ * c := by
    set r := Real.exp (-(((K : ℝ) + 4) / 2 * L)) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr2 : r ^ 2 = ((N : ℝ) ^ (K + 4))⁻¹ := by
      rw [← hexp, hr, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hNr : (Fintype.card (Fin N) : ℝ) * r ≤ 1 / 2 := by
      have h1 : r ≤ ((N : ℝ) ^ 2)⁻¹ := by
        have h2 : ((N : ℝ) ^ 2)⁻¹ = Real.exp (-(2 * L)) := by
          rw [Real.exp_neg, show 2 * L = ((2 : ℕ) : ℝ) * L by norm_num, Real.exp_natCast_mul, hL, Real.exp_log hN]
        rw [h2, hr, Real.exp_le_exp]
        have : 0 ≤ (K : ℝ) * L := by positivity
        linarith
      rw [Fintype.card_fin]
      calc (N : ℝ) * r ≤ N * ((N : ℝ) ^ 2)⁻¹ := by gcongr
        _ = 1 / N := by field_simp
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine (card_exists_le _ _ _).trans ?_
    calc _ ≤ ∑ p ∈ I, 2 * c * (r ^ p.1.card * r ^ p.2.card) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          have hS : p.1.Nonempty := ne_empty_iff_nonempty.1 (mem_erase.1 (mem_product.1 hp1).1).1
          refine (rect_bad H hC hd hM hS hp2).trans ?_
          have h6 : Real.exp (-(((K : ℝ) + 4) * p.2.card * L)) ≤ r ^ p.1.card * r ^ p.2.card := by
            rw [← pow_add, hr, ← Real.exp_natCast_mul, Real.exp_le_exp]
            have h3 : (p.1.card : ℝ) ≤ p.2.card := by exact_mod_cast hp2
            have h4 : 0 ≤ ((K : ℝ) + 4) / 2 * L := by positivity
            push_cast
            have h5 := mul_le_mul_of_nonneg_right h3 h4
            linarith
          have h7 := mul_le_mul_of_nonneg_left h6 hc0
          linarith
      _ ≤ ∑ p ∈ ((univ : Finset (Finset (Fin N))).erase ∅) ×ˢ ((univ : Finset (Finset (Fin N))).erase ∅),
            2 * c * (r ^ p.1.card * r ^ p.2.card) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * c * ((∑ S ∈ (univ : Finset (Finset (Fin N))).erase ∅, r ^ S.card) *
            ∑ S ∈ (univ : Finset (Finset (Fin N))).erase ∅, r ^ S.card) := by
          rw [← mul_sum, sum_mul_sum, sum_product]
      _ ≤ 2 * c * ((2 * (N * r)) * (2 * (N * r))) := by
          have h2 := sum_nonempty_pow (V := Fin N) hr0 hNr
          rw [Fintype.card_fin] at h2
          have h3 : 0 ≤ ∑ S ∈ (univ : Finset (Finset (Fin N))).erase ∅, r ^ S.card :=
            sum_nonneg fun _ _ => by positivity
          gcongr
      _ = _ := by rw [← hr2]; ring
  -- the rows
  have hrows : (((Omega ⊥ d).filter fun P => ∃ p ∈ J, R₂ p P).card : ℝ) ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ (K + 4))⁻¹ * c := by
    refine (card_exists_le _ _ _).trans ?_
    calc _ ≤ ∑ _p ∈ J, c * ((N : ℝ) ^ (K + 4))⁻¹ := by
          refine sum_le_sum fun p hp => ?_
          rw [← hexp]
          exact row_bad H hC hd hM (mem_filter.1 hp).2
      _ ≤ ∑ _p : Fin N × Fin N, c * ((N : ℝ) ^ (K + 4))⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h1 : (((Omega ⊥ d).filter fun P => ¬StrongTests (cS C₀ K) h (leaveGraph P)).card : ℝ) ≤ _ :=
    Nat.cast_le.2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at h1
  refine h1.trans ((add_le_add hrect hrows).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc0
  have h2 : (N : ℝ) ^ 2 * ((N : ℝ) ^ (K + 4))⁻¹ = ((N : ℝ) ^ K)⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by
    rw [show K + 4 = K + 2 + 2 by ring, pow_add, pow_add]; field_simp
  have h3 : ((N : ℝ) ^ 2)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h4 : (0 : ℝ) ≤ ((N : ℝ) ^ K)⁻¹ := by positivity
  calc 8 * (N : ℝ) ^ 2 * ((N : ℝ) ^ (K + 4))⁻¹ + (N : ℝ) ^ 2 * ((N : ℝ) ^ (K + 4))⁻¹ =
        ((N : ℝ) ^ K)⁻¹ * (9 * ((N : ℝ) ^ 2)⁻¹) := by rw [mul_assoc, h2]; ring
    _ ≤ ((N : ℝ) ^ K)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
    _ = _ := mul_one _

/-! ### Relabelling -/

section Relabel

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ≃ W)

/-- The packing with relabelled points. -/
def relabel (P : Finset (Finset V)) : Finset (Finset W) := P.map (mapEmbedding e.toEmbedding).toEmbedding

lemma mem_relabel {P : Finset (Finset V)} {b : Finset W} : b ∈ relabel e P ↔ ∃ c ∈ P, c.map e.toEmbedding = b := by
  simp [relabel]

lemma relabel_injective : Function.Injective (relabel e) := map_injective _

lemma leave_relabel (P : Finset (Finset V)) (u v : V) :
    (leaveGraph (relabel e P)).Adj (e u) (e v) ↔ (leaveGraph P).Adj u v := by
  simp only [leaveGraph_adj, mem_relabel, ne_eq, EmbeddingLike.apply_eq_iff_eq, forall_exists_index, and_imp]
  refine and_congr_right fun _ => ⟨fun h b hb hh => ?_, fun h b c hc hb hh => ?_⟩
  · exact h _ b hb rfl ⟨mem_map_of_mem _ hh.1, mem_map_of_mem _ hh.2⟩
  · subst hb
    exact h c hc ⟨by simpa using hh.1, by simpa using hh.2⟩

lemma packing_relabel {P : Finset (Finset V)} (hP : IsPacking P) : IsPacking (relabel e P) := by
  refine ⟨fun b hb => ?_, fun u v huv b hb b' hb' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := (mem_relabel e).1 hb
    rw [card_map]; exact hP.1 c hc
  · obtain ⟨c, hc, rfl⟩ := (mem_relabel e).1 hb
    obtain ⟨c', hc', rfl⟩ := (mem_relabel e).1 hb'
    rw [mem_map_equiv] at h1 h2 h3 h4
    rw [hP.2 (e.symm u) (e.symm v) (fun h => huv (e.symm.injective h)) c hc c' hc' h1 h2 h3 h4]

lemma nbh_relabel {A : SimpleGraph V} {B : SimpleGraph W} (h : ∀ u v, B.Adj (e u) (e v) ↔ A.Adj u v) (u : V) :
    nbh B (e u) = (nbh A u).map e.toEmbedding := by
  ext v
  rw [mem_nbh, mem_map_equiv, mem_nbh, ← h, e.apply_symm_apply]

lemma omega_relabel {P : Finset (Finset V)} {d : V → ℕ} (hP : P ∈ Omega ⊥ d) :
    relabel e P ∈ Omega ⊥ fun w => d (e.symm w) := by
  rw [mem_Omega] at hP ⊢
  refine ⟨packing_relabel e hP.1, fun _ _ _ _ _ _ => id, fun w => ?_⟩
  rw [← hP.2.2 (e.symm w), freeLeave_bot, freeLeave_bot]
  change Local.forbDeg _ _ = Local.forbDeg _ _
  rw [← card_nbh_forb, ← card_nbh_forb]
  have h1 := nbh_relabel e (leave_relabel e P) (e.symm w)
  rw [e.apply_symm_apply] at h1
  rw [h1, card_map]

lemma strong_relabel {A : SimpleGraph V} {B : SimpleGraph W} (h : ∀ u v, B.Adj (e u) (e v) ↔ A.Adj u v) {C s : ℝ}
    (H : StrongTests C s B) : StrongTests C s A := by
  have hc : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
  refine ⟨fun S T => ?_, fun u v huv => ?_⟩
  · have h1 := H.rect (S.map e.toEmbedding) (T.map e.toEmbedding)
    have h2 : edgesIn B (S.map e.toEmbedding) (T.map e.toEmbedding) = edgesIn A S T := by
      unfold edgesIn
      rw [sum_map]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_map]
      refine sum_congr rfl fun v _ => ?_
      by_cases h3 : A.Adj u v
      · rw [adj_of h3]; exact adj_of ((h u v).2 h3)
      · rw [adj_of_not h3]; exact adj_of_not fun h4 => h3 ((h u v).1 h4)
    rwa [h2, card_map, card_map, hc] at h1
  · have h1 := H.rows (e u) (e v) (fun h => huv (e.injective h))
    rwa [nbh_relabel e h, nbh_relabel e h, ← map_inter, card_map, hc] at h1

lemma card_omega_le (d : V → ℕ) :
    (Omega (⊥ : SimpleGraph V) d).card ≤ (Omega (⊥ : SimpleGraph W) fun w => d (e.symm w)).card :=
  card_le_card_of_injOn (relabel e) (fun _ hP => omega_relabel e hP) ((relabel_injective e).injOn)

lemma card_bad_le (d : V → ℕ) (C s : ℝ) :
    ((Omega ⊥ d).filter fun P => ¬StrongTests C s (leaveGraph P)).card ≤
      ((Omega ⊥ fun w => d (e.symm w)).filter fun P => ¬StrongTests C s (leaveGraph P)).card := by
  refine card_le_card_of_injOn (relabel e) (fun P hP => ?_) ((relabel_injective e).injOn)
  obtain ⟨h1, h2⟩ := mem_filter.1 hP
  exact mem_filter.2 ⟨omega_relabel e h1, fun h => h2 (strong_relabel e (leave_relabel e P) h)⟩

end Relabel

/-- **Lemma 3.3 on an arbitrary set of points.** -/
theorem strong_card {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} {C₀ h : ℝ} (H : Big C₀ h (Fintype.card V))
    (hC : 0 ≤ C₀) (hd : ∀ v, |(d v : ℝ) - h| ≤ C₀ * √(h * Real.log (Fintype.card V))) (K : ℕ) :
    (((Omega ⊥ d).filter fun P => ¬StrongTests (cS C₀ K) h (freeLeave ⊥ P)).card : ℝ) ≤
      ((Fintype.card V : ℝ) ^ K)⁻¹ * (Omega (⊥ : SimpleGraph V) d).card := by
  set e := Fintype.equivFin V with he
  have h1 := strong_fin (d := fun w => d (e.symm w)) H hC (fun w => hd (e.symm w)) K
  have h2 := card_bad_le e d (cS C₀ K) h
  have h3 := card_omega_le e.symm fun w => d (e.symm w)
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply] at h3
  simp only [freeLeave_bot]
  calc _ ≤ _ := (Nat.cast_le (α := ℝ)).2 h2
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.2 h3) (by positivity)

end TdEmpty

end
