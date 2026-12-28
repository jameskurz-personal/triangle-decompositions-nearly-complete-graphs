module

public import TdHost.Tests.Engine

/-!
# Smoothing by rooted alternating cycles at a real scale

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 3.3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*. The rooted cycles and their
exact counts are those of `StsV4.Host.Smoothing`.

-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdScaled

open Finset StsV4 StsV4.Host StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

section Perturb

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tests are stable under a bounded number of changes. -/
lemma Tests.perturb {ι : Type} {W : ι → Finset V} {R : ℕ} {k : ℝ} {t a δ M : ℝ}
    (hs : Scale R t k (Fintype.card V)) {A B : SimpleGraph V} (h : Tests k a W A)
    (hM : ∑ u, ∑ v, |adj B u v - adj A u v| ≤ M) (hδ : M ≤ δ * t ^ 14) : Tests k (a + δ) W B := by
  have ht := hs.pos
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans hM
  have hδ0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have : δ * t ^ 14 < 0 := mul_neg_of_neg_of_pos hn (by positivity)
    linarith
  have hrow : ∀ u, ∑ v, |adj B u v - adj A u v| ≤ M := fun u =>
    (single_le_sum (f := fun u => ∑ v, |adj B u v - adj A u v|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)).trans hM
  refine ⟨fun S T => ?_, fun u v huv => ?_, fun u i => ?_⟩
  · have h1 := h.rect S T
    rw [hs.rpow_rect] at h1 ⊢
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [edgesIn]
    have h2 : |edgesIn B S T - edgesIn A S T| ≤ M := by
      unfold edgesIn
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hM)
      calc _ ≤ ∑ u ∈ S, ∑ v, |adj B u v - adj A u v| := by
            refine sum_le_sum fun u _ => ?_
            rw [← sum_sub_distrib]
            exact (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 1 ≤ √((S.card : ℝ) * T.card) := by
      refine Real.one_le_sqrt.2 ?_
      have h4 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h5 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
      nlinarith
    have h4 : δ * t ^ 14 ≤ δ * t ^ 18 * √((S.card : ℝ) * T.card) := by
      calc δ * t ^ 14 ≤ δ * t ^ 18 * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (by norm_num)) hδ0
        _ ≤ _ := by gcongr
    have h5 : edgesIn B S T - k / Fintype.card V * (S.card * T.card) =
        (edgesIn B S T - edgesIn A S T) +
          (edgesIn A S T - k / Fintype.card V * (S.card * T.card)) := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have h1 := h.rows u v huv
    rw [hs.rpow_row, card_inter_eq] at h1 ⊢
    have h2 : ∑ z, adj B u z * adj B v z ≤ ∑ z, adj A u z * adj A v z + M := by
      have h3 : ∑ z, (adj B u z * adj B v z - adj A u z * adj A v z) ≤ M := by
        calc _ ≤ ∑ z, (|adj B u z - adj A u z| + |adj B v z - adj A v z|) :=
              sum_le_sum fun z _ => (le_abs_self _).trans (abs_mul_change A B u v z)
          _ ≤ M := by
              rw [sum_add_distrib]
              have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset V))
                (f := fun u => ∑ z, |adj B u z - adj A u z|)
                (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
              rw [sum_pair huv] at h4
              exact h4.trans hM
      rw [sum_sub_distrib] at h3
      linarith
    linarith
  · have h1 := h.fixed u i
    rw [hs.rpow_row, ← sum_adj] at h1 ⊢
    have h2 : ∑ z ∈ W i, adj B u z - ∑ z ∈ W i, adj A u z ≤ M := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ z ∈ W i, |adj B u z - adj A u z| := sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ z, |adj B u z - adj A u z| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ ≤ M := hrow u
    linarith

end Perturb

section CycleRates

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} {F : SimpleGraph V} {d : V → ℕ}

/-- The numbers of open chains with `n` links at all roots are `(1 + O(δ)) k^{n+1} / N`. -/
def ChainApprox (F : SimpleGraph V) (P : Finset (Finset V)) (k : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ 5 → ∀ u v, u ≠ x → v ≠ x →
    |chains F P n X x u v - k ^ (n + 1) / Fintype.card V| ≤
      δ * (k ^ (n + 1) / Fintype.card V)

/-- The total number of rooted cycles, (3.6). -/
lemma count_cycles {k : ℝ} {δ : ℝ} (hk0 : 0 ≤ k) (hδ : δ ≤ 1) (hN : (0 : ℝ) < Fintype.card V)
    (P : HostState F d) (h : ChainApprox F P.1 k n δ) :
    ((cycleMoves F d n).count P : ℝ) ≤ 2 * Fintype.card V * k ^ (n + 1) := by
  classical
  have hp := (mem_host.1 P.2).1
  set κ := k ^ (n + 1) / Fintype.card V with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 : ((cycleMoves F d n).count P : ℝ) = ∑ x, ∑ c : Links V (n + 1), occ F P.1 x c := by
    have h2 := sum_valid (n := n) P fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h2
    rw [← h2, Moves.count]
  rw [h1]
  calc _ ≤ ∑ _x : V, ∑ _p : V, 2 * κ := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_links_cons]
        refine sum_le_sum fun p _ => ?_
        calc _ = ∑ q, blk P.1 x p q * chains F P.1 n {x, p, q} x q p :=
              sum_congr rfl fun q _ => sum_occ_cons hp x p q
          _ ≤ ∑ q, blk P.1 x p q * (2 * κ) := by
              refine sum_le_sum fun q _ => ?_
              by_cases hb : ({x, p, q} : Finset V) ∈ P.1
              · obtain ⟨h3, h4, -⟩ := ne_of_card_triple (hp.1 _ hb)
                have h5 := (abs_le.1 (h x {x, p, q} (by simp) (by
                  rw [hp.1 _ hb]; norm_num) q p h4.symm h3.symm)).2
                refine mul_le_mul_of_nonneg_left ?_ (blk_nonneg _ _ _)
                have : δ * κ ≤ 1 * κ := by gcongr
                linarith
              · rw [blk_of_not hb, zero_mul, zero_mul]
          _ ≤ _ := by
              rw [← sum_mul]
              exact mul_le_of_le_one_left (by positivity) (sum_blk_le hp x p)
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [hκ]; field_simp

/-- The cycles through a given free pair, in one direction. -/
lemma step_sum {k : ℝ} {δ : ℝ} (hk0 : 0 ≤ k) (hδ0 : 0 ≤ δ) (hN : (0 : ℝ) < Fintype.card V)
    {P : Finset (Finset V)} (hp : IsPacking P) (h : ChainApprox F P k n δ) (u v : V) :
    ((Fintype.card V : ℝ) - (badRoots F P u v).card) * ((1 - δ) * (k ^ (n + 1) / Fintype.card V)) ≤
      ∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p ∧
    ∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p ≤
      Fintype.card V * ((1 + δ) * (k ^ (n + 1) / Fintype.card V)) := by
  classical
  set κ := k ^ (n + 1) / Fintype.card V with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hS : ∀ x p q, ({x, u, p} : Finset V) ∈ P → ({x, v, q} : Finset V) ∈ P →
      |chains F P n {q, v, x, p, u} x q p - κ| ≤ δ * κ := by
    intro x p q h1 h2
    refine h x _ (by simp) (by simpa using card_le_five) q p ?_ ?_
    · exact (ne_of_card_triple (hp.1 _ h2)).2.1.symm
    · exact (ne_of_card_triple (hp.1 _ h1)).2.1.symm
  have hnn : ∀ x p q, 0 ≤ blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p :=
    fun x p q => mul_nonneg (mul_nonneg (blk_nonneg _ _ _) (blk_nonneg _ _ _)) (chains_nonneg _ _ _ _ _)
  constructor
  · calc _ = ∑ _x ∈ (badRoots F P u v)ᶜ, (1 - δ) * κ := by
          rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _)]
      _ ≤ ∑ x ∈ (badRoots F P u v)ᶜ, ∑ p, ∑ q,
            blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p := by
          refine sum_le_sum fun x hx => ?_
          simp only [badRoots, mem_compl, mem_union, mem_insert, mem_singleton, mem_nbh, not_or] at hx
          obtain ⟨⟨⟨hxu, hxv⟩, hAu, hAv⟩, hFu, hFv⟩ := hx
          have h1 : ∃ p, ({x, u, p} : Finset V) ∈ P := by
            rcases cases_pair (F := F) hp (x := x) (u := u) hxu with h | h | h
            · exact absurd h.symm hAu
            · exact absurd h.symm hFu
            · exact h
          have h2 : ∃ q, ({x, v, q} : Finset V) ∈ P := by
            rcases cases_pair (F := F) hp (x := x) (u := v) hxv with h | h | h
            · exact absurd h.symm hAv
            · exact absurd h.symm hFv
            · exact h
          obtain ⟨p, hpb⟩ := h1
          obtain ⟨q, hqb⟩ := h2
          have h3 := (abs_le.1 (hS x p q hpb hqb)).1
          calc (1 - δ) * κ ≤ blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p := by
                rw [blk_of hpb, blk_of hqb]; linarith
            _ ≤ ∑ q, blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p :=
                single_le_sum (f := fun q =>
                  blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p)
                  (fun q _ => hnn x p q) (mem_univ q)
            _ ≤ _ := single_le_sum (f := fun p => ∑ q,
                  blk P x u p * blk P x v q * chains F P n {q, v, x, p, u} x q p)
                  (fun p _ => sum_nonneg fun q _ => hnn x p q) (mem_univ p)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
          sum_nonneg fun p _ => sum_nonneg fun q _ => hnn x p q
  · calc _ ≤ ∑ _x : V, (1 + δ) * κ := by
          refine sum_le_sum fun x _ => ?_
          calc _ ≤ ∑ p, ∑ q, blk P x u p * (blk P x v q * ((1 + δ) * κ)) := by
                refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
                rw [mul_assoc]
                by_cases h1 : ({x, u, p} : Finset V) ∈ P
                · by_cases h2 : ({x, v, q} : Finset V) ∈ P
                  · have h3 := (abs_le.1 (hS x p q h1 h2)).2
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                      (blk_nonneg _ _ _)) (blk_nonneg _ _ _)
                    linarith
                  · rw [blk_of_not h2, zero_mul, zero_mul]
                · rw [blk_of_not h1, zero_mul, zero_mul]
            _ = (∑ p, blk P x u p) * ((∑ q, blk P x v q) * ((1 + δ) * κ)) := by
                simp only [← mul_sum, ← sum_mul]
            _ ≤ 1 * (1 * ((1 + δ) * κ)) := by
                have h1 := sum_blk_le hp x u
                have h2 := sum_blk_le hp x v
                have h3 : 0 ≤ ∑ q, blk P x v q := sum_nonneg fun q _ => blk_nonneg _ _ _
                gcongr
            _ = _ := by ring
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The mean rate `λ`. -/
noncomputable def cycleRate (V : Type) [Fintype V] (n : ℕ) (k : ℝ) : ℝ := (n + 2) / (Fintype.card V * k)

/-- The normalization `2 N k^j` of the proposals. -/
noncomputable def cycleNorm (V : Type) [Fintype V] (n : ℕ) (k : ℝ) : ℝ :=
  2 * Fintype.card V * k ^ (n + 1 + 1)

/-- **The rates (3.6) and (3.7)** of the chain of the rooted cycles with `n + 2` links. -/
theorem cycle_rates {k t δ c : ℝ} (hc : 1 ≤ c) (hk1 : 1 ≤ k) (hck : c * t ^ 14 ≤ k) (hS : Setting c t k F d)
    (hkN : k ≤ Fintype.card V) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) {L : HostState F d → Prop}
    (h1 : ∀ P, L P → ChainApprox F P.1 k n δ) (h2 : ∀ P, L P → ChainApprox F P.1 k (n + 1) δ)
    (h3 : ∀ P, L P → ∀ ω, (cycleMoves F d (n + 1)).valid P ω →
      ChainApprox F ((cycleMoves F d (n + 1)).act P ω).1 k (n + 1) δ) :
    Rates ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k)) leaveOf L k (cycleRate V n k)
      (δ + (6 + 4 * c) * k / Fintype.card V) (4 * (n + 1 + 1)) := by
  classical
  have hk : (0 : ℝ) < k := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set q := cycleNorm V n k with hq
  have hq0 : 0 < q := by rw [hq, cycleNorm]; positivity
  set lam := cycleRate V n k with hlam
  have hlam0 : 0 < lam := by rw [hlam, cycleRate]; positivity
  set μ := cycleMoves F d (n + 1) with hμ
  have hlive : ∀ P, L P → (μ.count P : ℝ) ≤ q := fun P hP => count_cycles hk.le hδ hN P (h2 P hP)
  have hlive' : ∀ P, L P → ∀ ω, μ.valid P ω → (μ.count (μ.act P ω) : ℝ) ≤ q := fun P hP ω hω =>
    count_cycles hk.le hδ hN _ (h3 P hP ω hω)
  set ξ := (6 + 4 * c) * k / N with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  -- the addition probabilities
  have hadd0 : ∀ P, L P → ∀ u v, ¬(leaveOf P).Adj u v → (∀ w, ({w, u, v} : Finset V) ∉ P.1) →
      padd (μ.kernel q) leaveOf P u v = 0 := by
    intro P hP u v huv hno
    rw [padd, ite_eq_right huv, μ.sum_kernel P (hlive P hP) (hlive' P hP)
      (fun y => adj (leaveOf y) u v) (adj_of_not huv), sum_eq_zero, zero_div]
    intro ω hω
    have hω' := (mem_filter.1 hω).2
    refine adj_of_not fun h4 => ?_
    rcases (adj_act P hω' u v).1 h4 with h5 | ⟨i, hi⟩
    · exact huv h5.1
    · have h6 : linkBlock ω.1 ω.2 i ∈ P.1 := by
        have h0 : Occurs F P.1 ω.1 ω.2 := hω'
        exact h0.2.2.1 (mem_image_of_mem _ (mem_univ i))
      rcases Sym2.eq_iff.1 (hi : s((ω.2 i).1, (ω.2 i).2) = s(u, v)) with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · exact hno ω.1 (by rw [← h7, ← h8]; exact h6)
      · exact hno ω.1 (by rw [← h7, ← h8, pair_comm]; exact h6)
  have hadd1 : ∀ P, L P → ∀ u v w, ({w, u, v} : Finset V) ∈ P.1 →
      |padd (μ.kernel q) leaveOf P u v - lam * (k / N)| ≤ lam * (k / N) * δ := by
    intro P hP u v w hw
    have hp := (mem_host.1 P.2).1
    obtain ⟨hwu, hwv, huv⟩ := ne_of_card_triple (hp.1 _ hw)
    have hna : ¬(leaveOf P).Adj u v := fun h4 => h4.1.2 _ hw ⟨by simp, by simp⟩
    have e1 : padd (μ.kernel q) leaveOf P u v = ((n + 1 : ℕ) + 1) *
        (chains F P.1 (n + 1) {w, u, v} w v u + chains F P.1 (n + 1) {w, v, u} w u v) / q := by
      rw [padd, ite_eq_right hna, μ.sum_kernel P (hlive P hP) (hlive' P hP)
        (fun y => adj (leaveOf y) u v) (adj_of_not hna)]
      congr 1
      have e2 : ∑ ω with μ.valid P ω, adj (leaveOf (μ.act P ω)) u v =
          ∑ ω with μ.valid P ω, if ∃ i, link ω.2 i = s(u, v) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun ω hω => ?_
        have h5 := adj_act P (mem_filter.1 hω).2 u v
        by_cases h6 : ∃ i, link ω.2 i = s(u, v)
        · rw [ite_eq_left h6, adj_of (h5.2 (Or.inr h6))]
        · rw [ite_eq_right h6, adj_of_not fun h7 => (h5.1 h7).elim (fun h8 => hna h8.1) h6]
      rw [e2, sum_valid P fun ω => if ∃ i, link ω.2 i = s(u, v) then (1 : ℝ) else 0,
        count_link hp huv, sum_eq_single w]
      · rw [blk_of hw, one_mul]
      · intro x _ hx
        rw [blk_of_not, zero_mul]
        intro hb
        have h5 := hp.eq_of_mem hb hw huv (by simp) (by simp) (by simp) (by simp)
        have h6 : x ∈ ({w, u, v} : Finset V) := by rw [← h5]; simp
        obtain ⟨h7, h8, -⟩ := ne_of_card_triple (hp.1 _ hb)
        simp only [mem_insert, mem_singleton] at h6
        rcases h6 with h6 | h6 | h6
        exacts [hx h6, h7 h6, h8 h6]
      · exact fun h => absurd (mem_univ w) h
    have hc3 : ({w, u, v} : Finset V).card ≤ 5 := by rw [hp.1 _ hw]; norm_num
    have e3 := h2 P hP w {w, u, v} (by simp) hc3 v u hwv.symm hwu.symm
    have e4 := h2 P hP w {w, v, u} (by simp) (by rw [pair_comm v u]; exact hc3) u v hwu.symm hwv.symm
    rw [e1]
    set κ := k ^ (n + 1 + 1) / N with hκ
    have hκ0 : 0 < κ := by positivity
    have e5 : lam * (k / N) = ((n + 1 : ℕ) + 1) * (2 * κ) / q := by
      rw [hlam, cycleRate, hq, cycleNorm, hκ]; push_cast; field_simp; ring
    rw [e5, ← sub_div, ← mul_sub, abs_div, abs_of_pos hq0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) + 1), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le] at e3 e4 ⊢
    constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]
  -- the deletion probabilities
  have hdel : ∀ P, L P → ∀ u v, (leaveOf P).Adj u v →
      |pdel (μ.kernel q) leaveOf P u v - lam| ≤ lam * (δ + ξ) := by
    intro P hP u v huv
    have hp := (mem_host.1 P.2).1
    have e1 : pdel (μ.kernel q) leaveOf P u v = ((n + 1 : ℕ) + 1) *
        (∑ x, ∑ p, ∑ r, blk P.1 x u p * blk P.1 x v r * chains F P.1 n {r, v, x, p, u} x r p +
          ∑ x, ∑ p, ∑ r, blk P.1 x v p * blk P.1 x u r * chains F P.1 n {r, u, x, p, v} x r p) /
          q := by
      rw [pdel, ite_eq_left huv, μ.sum_kernel P (hlive P hP) (hlive' P hP)
        (fun y => 1 - adj (leaveOf y) u v) (by rw [adj_of huv, sub_self])]
      congr 1
      have e2 : ∑ ω with μ.valid P ω, (1 - adj (leaveOf (μ.act P ω)) u v) =
          ∑ ω with μ.valid P ω, if ∃ i, link (rot ω.2) i = s(u, v) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun ω hω => ?_
        have hω' := (mem_filter.1 hω).2
        have h5 := adj_act P hω' u v
        have h8 : ¬∃ i, link ω.2 i = s(u, v) := fun ⟨i, hi⟩ => link_not_adj P hω' hi huv
        by_cases h6 : ∃ i, link (rot ω.2) i = s(u, v)
        · rw [ite_eq_left h6, adj_of_not fun h7 => (h5.1 h7).elim (fun h9 => h9.2 h6) h8, sub_zero]
        · rw [ite_eq_right h6, adj_of (h5.2 (Or.inl ⟨huv, h6⟩)), sub_self]
      rw [e2, sum_valid P fun ω => if ∃ i, link (rot ω.2) i = s(u, v) then (1 : ℝ) else 0,
        count_step hp huv]
      congr 1
      simp only [sum_add_distrib]
    have hbad : ∀ u v, ((badRoots F P.1 u v).card : ℝ) ≤ ξ * N := by
      intro u v
      have h5 : (badRoots F P.1 u v).card ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add card_le_two ((card_union_le _ _).trans ?_))) ((card_union_le _ _).trans ?_))
        · rw [card_nbh_free P.2, card_nbh_free P.2]
        · rw [card_nbh_forb, card_nbh_forb]
      have h6 : ((badRoots F P.1 u v).card : ℝ) ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
        exact_mod_cast h5
      have h7 := (abs_le.1 (hS.deg u)).2
      have h8 := (abs_le.1 (hS.deg v)).2
      have h9 := hS.forb u
      have h10 := hS.forb v
      have h11 : ξ * N = (6 + 4 * c) * k := by rw [hξ]; field_simp
      rw [h11]
      linarith
    obtain ⟨a1, a2⟩ := step_sum hk.le hδ0 hN hp (h1 P hP) u v
    obtain ⟨b1, b2⟩ := step_sum hk.le hδ0 hN hp (h1 P hP) v u
    set κ := k ^ (n + 1) / N with hκ
    have hκ0 : 0 < κ := by positivity
    have e5 : lam = ((n + 1 : ℕ) + 1) * (2 * (N * κ)) / q := by
      rw [hlam, cycleRate, hq, cycleNorm, hκ, pow_succ k (n + 1)]; push_cast; field_simp; ring
    have low : ∀ u v, N * κ - N * κ * (δ + ξ) ≤
        (N - (badRoots F P.1 u v).card) * ((1 - δ) * κ) := by
      intro u v
      have h5 : (N - ξ * N) * ((1 - δ) * κ) ≤ (N - (badRoots F P.1 u v).card) * ((1 - δ) * κ) := by
        refine mul_le_mul_of_nonneg_right (by linarith [hbad u v]) ?_
        exact mul_nonneg (by linarith) hκ0.le
      have h6 : 0 ≤ N * κ * (ξ * δ) := by positivity
      nlinarith
    have hNκ : 0 ≤ N * κ * ξ := by positivity
    have e6 : lam * (δ + ξ) = ((n + 1 : ℕ) + 1) * (2 * (N * κ) * (δ + ξ)) / q := by
      rw [e5]; ring
    rw [e1, e6, e5, ← sub_div, ← mul_sub, abs_div, abs_of_pos hq0, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ) + 1)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0.le
    have l1 := low u v
    have l2 := low v u
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨hk.le, fun P u => ?_, hdel, fun P hP u v => ?_, fun P hP u => ?_, fun P hP y hy => ?_,
    fun P hP y hy u v z huv hu hv => ?_⟩
  · rw [show (nbh (leaveOf P) u).card = d u from card_nbh_free P.2 u]
    linarith [(abs_le.1 (hS.deg u)).2]
  · have hpos : 0 ≤ lam * (k / N) := by positivity
    by_cases hw : ∃ w, ({w, u, v} : Finset V) ∈ P.1
    · obtain ⟨w, hw⟩ := hw
      have h4 := (abs_le.1 (hadd1 P hP u v w hw)).2
      nlinarith
    · push Not at hw
      by_cases huv : (leaveOf P).Adj u v
      · rw [padd, ite_eq_left huv]; linarith
      · rw [hadd0 P hP u v huv hw]; linarith
  · have hp := (mem_host.1 P.2).1
    have hpos : 0 ≤ lam * (k / N) := by positivity
    set E : Finset V := {u} ∪ nbh (leaveOf P) u ∪ nbh F u with hE
    have h4 : ∀ v, |padd (μ.kernel q) leaveOf P u v - lam * (k / N)| ≤
        lam * (k / N) * δ + if v ∈ E then lam * (k / N) else 0 := by
      intro v
      by_cases hw : ∃ w, ({w, u, v} : Finset V) ∈ P.1
      · obtain ⟨w, hw⟩ := hw
        have h5 := hadd1 P hP u v w hw
        split_ifs <;> linarith
      · push Not at hw
        have h5 : padd (μ.kernel q) leaveOf P u v = 0 := by
          by_cases huv : (leaveOf P).Adj u v
          · rw [padd, ite_eq_left huv]
          · exact hadd0 P hP u v huv hw
        have h6 : v ∈ E := by
          simp only [hE, mem_union, mem_singleton, mem_nbh]
          by_cases huv : u = v
          · exact Or.inl (Or.inl huv.symm)
          rcases cases_pair (F := F) hp huv with h | h | ⟨w, hw'⟩
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
          · refine absurd ?_ (hw w)
            rw [show ({w, u, v} : Finset V) = {u, v, w} by
              ext z; simp only [mem_insert, mem_singleton]; tauto]
            exact hw'
        rw [h5, zero_sub, abs_neg, abs_of_nonneg hpos, ite_eq_left h6]
        have : 0 ≤ lam * (k / N) * δ := by positivity
        linarith
    have hEc : (E.card : ℝ) ≤ (6 + 4 * c) * k := by
      have h5 : E.card ≤ 1 + d u + forbDeg F u := by
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
        · rw [card_singleton, show (nbh (leaveOf P) u).card = d u from card_nbh_free P.2 u]
        · rw [card_nbh_forb]
      have h6 : (E.card : ℝ) ≤ 1 + d u + forbDeg F u := by exact_mod_cast h5
      have h7 := (abs_le.1 (hS.deg u)).2
      have h9 := hS.forb u
      nlinarith
    calc _ ≤ ∑ v, (lam * (k / N) * δ + if v ∈ E then lam * (k / N) else 0) :=
          sum_le_sum fun v _ => h4 v
      _ = N * (lam * (k / N) * δ) + E.card * (lam * (k / N)) := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
            nsmul_eq_mul]
      _ ≤ N * (lam * (k / N) * δ) + (6 + 4 * c) * k * (lam * (k / N)) := by gcongr
      _ = _ := by rw [hξ]; field_simp
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · simp only [sub_self, abs_zero, sum_const_zero]
      exact Nat.cast_nonneg _
    · exact change_le P hω
  · rcases μ.of_kernel_ne_zero hy with rfl | ⟨ω, hω, rfl⟩
    · exact Or.inl hu
    · rcases (adj_act P hω u z).1 hu with h4 | ⟨i, hi⟩
      · exact Or.inl h4.1
      rcases (adj_act P hω v z).1 hv with h4 | ⟨j, hj⟩
      · exact Or.inr h4.1
      exfalso
      have h0 : Occurs F P.1 ω.1 ω.2 := hω
      have hij := mem_link_unique h0.1 (z := z) (by rw [hi]; simp) (by rw [hj]; simp)
      rw [hij, hj] at hi
      exact huv (Sym2.congr_left.1 hi).symm

end CycleRates

section Smooth

/-- **The chain of the rooted alternating cycles smooths the free leave.** Here `n + 2` is the number
of links of the cycles. From every packing that passes the tests with the multiplier `a'` the chain
reaches, after `s = O(N k)` steps, a packing that passes the tests with the multiplier `a`, outside a
negligible probability. -/
theorem cycle_smoothing {a a' c : ℝ} (ha : 0 < a) (ha' : 0 < a') (hc : 1 ≤ c) (R Q : ℕ) {n : ℕ}
    (hn : minLinks R ≤ n) : ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℝ} {t : ℝ}
      {F : SimpleGraph V} {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c t k F d →
      0 < cycleNorm V n k ∧ ∃ s : ℕ, ∀ P : HostState F d, Tests k a' (nbh F) (leaveOf P) →
        iter ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k))
          (fun P => ¬Tests k a (nbh F) (leaveOf P)) s P ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ := by
  set a₀ := a' + a with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨T₁, hT₁, h1⟩ := chain_count_scale (R := R) (B := 5) hc (by linarith : 0 < 2 * a₀) hn
  obtain ⟨T₂, hT₂, h2⟩ := chain_count_scale (R := R) (B := 5) hc (by linarith : 0 < 2 * a₀)
    (Nat.le_succ_of_le hn)
  set E := chainErr (2 * a₀) c 5 n + chainErr (2 * a₀) c 5 (n + 1) with hE
  have hE1 := chainErr_nonneg hc (by linarith : 0 < 2 * a₀) 5 n
  have hE2 := chainErr_nonneg hc (by linarith : 0 < 2 * a₀) 5 (n + 1)
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  obtain ⟨T₃, hT₃, h3⟩ := smoothing_engine (w := c) ha (by linarith : 0 ≤ E + (6 + 4 * c))
    (M₀ := 4 * (n + 1 + 1)) (by omega) R Q 3
  refine ⟨max T₁ (max T₂ (max T₃ (max c (max E (max ((4 * (n + 1 + 1) : ℕ) / a₀)
    (max (n + 2) (8 * a' / a + 2))))))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d hs hTt hS
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hkN := hs.k_le_N
  have hck : c * t ^ 14 ≤ k := by
    rw [← hs.pow]
    calc c * t ^ 14 ≤ t * t ^ 14 := by gcongr
      _ = t ^ 15 := by ring
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have hq0 : 0 < cycleNorm V n k := by unfold cycleNorm; positivity
  refine ⟨hq0, ?_⟩
  set L : HostState F d → Prop := fun P => Tests k a₀ (nbh F) (leaveOf P) with hL
  set δ := E / t ^ 6 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have hap1 : ∀ P : HostState F d, Tests k (2 * a₀) (nbh F) (leaveOf P) →
      ChainApprox F P.1 k n δ := by
    intro P hP x X hx hX u v hu hv
    refine (h1 hs g1 hS P.2 hP hx hX u v hu hv).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hδ]; gcongr; rw [hE]; linarith
  have hap2 : ∀ P : HostState F d, Tests k (2 * a₀) (nbh F) (leaveOf P) →
      ChainApprox F P.1 k (n + 1) δ := by
    intro P hP x X hx hX u v hu hv
    refine (h2 hs g2 hS P.2 hP hx hX u v hu hv).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hδ]; gcongr; rw [hE]; linarith
  have hrates := cycle_rates (n := n) hc hs.one_le_k hck hS hkN hδ0 hδ1 (L := L)
    (fun P hP => hap1 P (hP.mono hk.le (by linarith))) (fun P hP => hap2 P (hP.mono hk.le (by linarith)))
    (fun P hP ω hω => hap2 _ (by
      have h4 := Tests.perturb hs hP (change_le P hω) (δ := a₀) (by
        rw [div_le_iff₀ ha₀0] at g6
        calc ((4 * (n + 1 + 1) : ℕ) : ℝ) ≤ a₀ * t := by linarith
          _ = a₀ * t ^ 1 := by rw [pow_one]
          _ ≤ a₀ * t ^ 14 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) ha₀0.le)
      rwa [← two_mul] at h4))
  have hK := (cycleMoves F d (n + 1)).stoch hq0
  have hl0 : 0 < cycleRate V n k := by unfold cycleRate; positivity
  have hNk : (n : ℝ) + 2 ≤ Fintype.card V * k := by
    have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    nlinarith
  have hl1 : cycleRate V n k ≤ 1 := by
    unfold cycleRate; rw [div_le_one (by positivity)]; exact hNk
  have hrates' : Rates ((cycleMoves F d (n + 1)).kernel (cycleNorm V n k)) leaveOf L k
      (cycleRate V n k) ((E + (6 + 4 * c)) / t ^ 6) (4 * (n + 1 + 1)) := by
    have hle : δ + (6 + 4 * c) * k / Fintype.card V ≤ (E + (6 + 4 * c)) / t ^ 6 := by
      have h5 : k / Fintype.card V ≤ 1 / t ^ 6 := by
        rw [div_le_div_iff₀ hN (by positivity), one_mul]
        refine le_trans ?_ hs.k_mul_le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
      have e1 : δ + (6 + 4 * c) * k / Fintype.card V =
          E / t ^ 6 + (6 + 4 * c) * (k / Fintype.card V) := by rw [hδ]; ring
      have e2 : (E + (6 + 4 * c)) / t ^ 6 = E / t ^ 6 + (6 + 4 * c) * (1 / t ^ 6) := by ring
      rw [e1, e2]
      gcongr
    exact ⟨hrates.k0, hrates.deg, fun P hP u v huv => (hrates.del P hP u v huv).trans (by gcongr), hrates.add_pt,
      fun P hP u => (hrates.add_row P hP u).trans (by gcongr), hrates.jump, hrates.matching⟩
  obtain ⟨s, hs1, hs2⟩ := exists_steps hl0 hl1 ha ha'
  refine ⟨s, fun P hP => ?_⟩
  refine h3 (gr := leaveOf) (L := L) (W := nbh F) hs g3 hK hrates' hl0 hl1 ?_ ?_ s ha'.le le_rfl
    (fun P hP => hP) hs1 ?_ P hP
  · have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    exact le_self_pow₀ h5 (by norm_num)
  · intro v; rw [card_nbh_forb]; exact hS.forb v
  · have h5 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hkN
    have h6 : 8 * a' / (a * cycleRate V n k) ≤ 8 * a' / a * (Fintype.card V * k) := by
      unfold cycleRate
      have h7 : 8 * a' / (a * (((n : ℝ) + 2) / (Fintype.card V * k))) =
          8 * a' / a * (Fintype.card V * k) / (n + 2) := by field_simp
      rw [h7]
      refine div_le_self (by positivity) ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h7 : 8 * a' / a * (Fintype.card V * k) ≤ (Fintype.card V - 2) * (Fintype.card V) ^ 2 := by
      have h8 : 8 * a' / a ≤ Fintype.card V - 2 := by linarith
      have h9 : (Fintype.card V : ℝ) * k ≤ (Fintype.card V : ℝ) ^ 2 := by rw [sq]; gcongr
      have h10 : 0 ≤ 8 * a' / a := by positivity
      exact mul_le_mul h8 h9 (by positivity) (h10.trans h8)
    have h8 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := one_le_pow₀ h5
    calc (s : ℝ) + 1 ≤ (Fintype.card V - 2) * (Fintype.card V : ℝ) ^ 2 + 2 := by linarith
      _ ≤ _ := by rw [pow_succ (Fintype.card V : ℝ) 2]; linarith

open Classical in
/-- The packings in `Ω(F, d)` whose free leave passes the tests at the scale `k`. -/
noncomputable def good (k a : ℝ) {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ) :
    Finset (Finset (Finset V)) :=
  (host F d).filter fun P => Tests k a (nbh F) (freeLeave F P)

lemma card_state {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) {d : V → ℕ} (k a : ℝ)
    [DecidablePred fun P : HostState F d => Tests k a (nbh F) (leaveOf P)] :
    (univ.filter fun P : HostState F d => Tests k a (nbh F) (leaveOf P)).card = (good k a F d).card := by
  classical
  refine card_bij (fun P _ => P.1) (fun P hP => ?_) (fun P _ P' _ h => Subtype.ext h) fun P hP => ?_
  · exact mem_filter.2 ⟨P.2, (mem_filter.1 hP).2⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact ⟨⟨P, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

/-- **Lemma 3.2** in terms of `t = k^{1/20}`: `Z_{a'}(F, d) - Z_a(F, d) ≤ N^{-Q} Z_{a'}(F, d)`. -/
theorem smoothing_scale {a a' c : ℝ} (ha : 0 < a) (ha' : 0 < a') (hc : 1 ≤ c) (R Q : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ}, Scale R t k (Fintype.card V) → T ≤ t → Setting c t k F d →
      ((good k a' F d).card : ℝ) - (good k a F d).card ≤
        ((Fintype.card V : ℝ) ^ Q)⁻¹ * (good k a' F d).card := by
  classical
  obtain ⟨T, hT, h⟩ := cycle_smoothing ha ha' hc R Q (n := minLinks R) le_rfl
  refine ⟨T, hT, ?_⟩
  intro V _ _ k t F d hs hTt hS
  obtain ⟨hq, s, h1⟩ := h hs hTt hS
  have h2 := card_le_of_iter ((cycleMoves F d (minLinks R + 1)).stoch hq)
    ((cycleMoves F d (minLinks R + 1)).column hq) (fun P => Tests k a (nbh F) (leaveOf P))
    (fun P => Tests k a' (nbh F) (leaveOf P)) s h1
  rwa [card_state, card_state] at h2

end Smooth

end TdScaled

end
