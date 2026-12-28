module

public import TdHost.AllTests.Scheme

/-!
# Lemma 7.4. Random samples are admissible and good

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

The probabilities of the exceptional events are those of `StsV4.Host.Sampling`; they concern a fixed packing and a
random sample, and use neither `F` nor the degrees at the sampled points.

* `admissible_of`: admissibility without the exceptional events, for arbitrary degrees.
* `good_of`: the condition (7.3) at the scales `h_i`.
* `sampling`: **Lemma 7.4**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost.AllTests

open Finset StsV4 StsV4.Local
open StsV4.Host StsV4.Host.DeletionBridge StsV4.Colour.PaletteBridge
open scoped Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

section Admissible

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)}

/-- The events for the positions of the sample that can prevent admissibility: a sampled pair is not covered, a block
contains three sampled points, and so on. They depend on the packing alone. -/
def BadPos (P : Finset (Finset V)) (x : ι → V) : Prop := BadA (⊥ : SimpleGraph V) (fun _ => 0) P 0 0 x

/-- Without these events a sequence of different points is admissible. -/
theorem admissible_of (hP : P ∈ Omega F d) {x : ι ↪ V} (hx : ¬BadPos P x) :
    Admissible F P (univ.map x) := by
  obtain ⟨h1, h2, h3⟩ := mem_host.1 hP
  unfold BadPos BadA at hx
  push Not at hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hx
  have hm : ∀ {r}, r ∈ univ.map x → ∃ a, x a = r := fun hr => by simpa using hr
  have hfl : ∀ {r v}, (freeLeave F P).Adj r v → (leaveGraph P).Adj r v := fun h => h.1
  have hout : ∀ r ∈ univ.map x, ∀ v, (leaveGraph P).Adj r v → v ∉ univ.map x := by
    intro r hr v h hv
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hv
    exact b2 a b (fun h' => h.ne (by rw [h'])) h
  have hcom : ∀ r ∈ univ.map x, ∀ s ∈ univ.map x, r ≠ s → ∀ v, (leaveGraph P).Adj r v →
      ¬(leaveGraph P).Adj s v := by
    intro r hr s hs hrs v h h'
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    exact b4 a b (fun h' => hrs (by rw [h'])) v h h'
  have hthird : ∀ r ∈ univ.map x, ∀ s ∈ univ.map x, ∀ t ∈ univ.map x, s ≠ t → ∀ v,
      ({s, t, v} : Finset V) ∈ P → ¬(leaveGraph P).Adj r v := by
    intro r hr s hs t ht hst v hv h
    obtain ⟨e, rfl⟩ := hm hr
    obtain ⟨a, rfl⟩ := hm hs
    obtain ⟨b, rfl⟩ := hm ht
    by_cases hae : a = e
    · subst hae; exact h.2 _ hv ⟨by simp, by simp⟩
    by_cases hbe : b = e
    · subst hbe; exact h.2 _ hv ⟨by simp, by simp⟩
    exact b6 a b e hae hbe v hv h
  refine ⟨fun r hr s hs hrs => ?_, fun r hr v h => hout r hr v (h2 h),
    fun r hr v h => hout r hr v h.1, fun r hr s hs hrs v h h' => hcom r hr s hs hrs v (h2 h) (h2 h'),
    fun r hr s hs hrs v h h' => hcom r hr s hs hrs v h.1 h'.1, fun r hr s hs v h h' => ?_,
    fun r hr s hs t ht hst v hv h => hthird r hr s hs t ht hst v hv (h2 h),
    fun r hr s hs t ht hst v hv h => hthird r hr s hs t ht hst v hv h.1,
    fun r hr s hs r' hr' s' hs' hrs hrs' v hv hv' => ?_⟩
  · obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    have hab : a ≠ b := fun h => hrs (by rw [h])
    rcases cases_pair (F := F) h1 hrs with h | h | ⟨w, hw⟩
    · exact absurd h.1 (b2 a b hab)
    · exact absurd (h2 h) (b2 a b hab)
    · refine ⟨w, fun hwR => ?_, hw⟩
      obtain ⟨e, rfl⟩ := hm hwR
      obtain ⟨-, n1, n2⟩ := ne_of_card_triple (h1.1 _ hw)
      exact b3 a b e hab (fun h => n1 (by rw [h])) (fun h => n2 (by rw [h])) hw
  · by_cases hrs : r = s
    · subst hrs; exact h'.2 h
    · exact hcom r hr s hs hrs v (h2 h) h'.1
  · by_contra hne
    -- a common point makes the two blocks equal
    have hbl : ∀ p, p ∈ ({r, s} : Finset V) → p ∈ ({r', s'} : Finset V) → False := by
      intro p hp hp'
      refine hne ?_
      obtain ⟨-, n1, n2⟩ := ne_of_card_triple (h1.1 _ hv)
      obtain ⟨-, n1', n2'⟩ := ne_of_card_triple (h1.1 _ hv')
      have hpv : p ≠ v := by
        rcases mem_insert.1 hp with rfl | hp
        · exact n1
        · rw [mem_singleton.1 hp]; exact n2
      have he := h1.eq_of_mem hv hv' hpv (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto) (by simp)
        (by simp only [mem_insert, mem_singleton] at hp' ⊢; tauto) (by simp)
      have e1 : ({r, s} : Finset V) = ({r, s, v} : Finset V).erase v := by
        ext y; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨n1, Or.inl rfl⟩, ⟨n2, Or.inr (Or.inl rfl)⟩]
        · tauto
      have e2 : ({r', s'} : Finset V) = ({r', s', v} : Finset V).erase v := by
        ext y; simp only [mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨n1', Or.inl rfl⟩, ⟨n2', Or.inr (Or.inl rfl)⟩]
        · tauto
      rw [e1, e2, he]
    obtain ⟨a, rfl⟩ := hm hr
    obtain ⟨b, rfl⟩ := hm hs
    obtain ⟨a', rfl⟩ := hm hr'
    obtain ⟨b', rfl⟩ := hm hs'
    exact b5 a b a' b' (fun h => hbl (x a) (by simp) (by rw [h]; simp))
      (fun h => hbl (x b) (by simp) (by rw [h]; simp)) (fun h => hrs' (by rw [h])) v hv hv'

end Admissible

section Good

variable {k : ℕ} {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} {ρ : Seq3 k V} {q : ℕ} {lam : ℝ}

/-- **Goodness** without the exceptional events. -/
theorem good_of (hPh : P ∈ Omega F d) (hx : ¬BadG P k q lam ρ) {Δ : ℕ}
    (hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ) (hN : 6 * k < Fintype.card V)
    (hmean : ∀ i, |gmean (sGraph P ρ i) - k| ≤ 2)
    (hrow : ∀ i, 7 * (q : ℝ) ≤ gmean (sGraph P ρ i) ^ (7 / 10 : ℝ))
    (hrect : ∀ i, lam + k / Fintype.card V * (Δ + 1 + 3 * k) + 2 ≤ gmean (sGraph P ρ i) ^ (9 / 10 : ℝ)) :
    GoodPair F P ρ := by
  classical
  obtain ⟨hP, hF, -⟩ := mem_host.1 hPh
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hcov : ∀ i u v, (sGraph P ρ i).Adj u v → ¬(leaveGraph P).Adj u v := by
    intro i u v h h'
    obtain ⟨-, j, hj⟩ := sGraph_adj.1 h
    exact h'.2 _ hj ⟨by simp, by simp⟩
  intro i
  have hrow := hrow i
  have hrect := hrect i
  refine ⟨fun u v h h' => ?_, fun S T => ?_, fun u v huv => ?_, fun u v => ?_⟩
  · rcases h' with h' | h' | ⟨i', hi, h'⟩
    · exact hcov i u v h (hF h')
    · exact hcov i u v h h'.1
    · obtain ⟨-, j, hj⟩ := sGraph_adj.1 h
      obtain ⟨-, j', hj'⟩ := sGraph_adj.1 h'
      exact hi (Prod.ext_iff.1 (ρ.injective (third_unique hP (mem_rot.1 hj) (mem_rot.1 hj')))).1.symm
  · -- rectangles
    rw [one_mul]
    set S' : Finset V := S.map (.subtype _) with hS'
    set T' : Finset V := T.map (.subtype _) with hT'
    have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    set N : ℝ := (Fintype.card V : ℝ) with hNd
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hcardO : (Fintype.card (Outside (pts ρ)) : ℝ) = N - 3 * k := by
      have h1 : (pts ρ).card = 3 * k := by rw [pts, card_map, card_univ]; simp
      rw [card_outside, h1, Nat.cast_sub (by omega)]; push_cast; rfl
    set N' : ℝ := (Fintype.card (Outside (pts ρ)) : ℝ) with hN'
    have hN'0 : N / 2 < N' := by
      have : (6 * k : ℝ) < N := by rw [hNd]; exact_mod_cast hN
      linarith
    have hc1 : (S'.card : ℝ) = S.card := by rw [hS', card_map]
    have hc2 : (T'.card : ℝ) = T.card := by rw [hT', card_map]
    set r := √((S.card : ℝ) * T.card) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hst : (S.card : ℝ) * T.card = r * r := (Real.mul_self_sqrt (by positivity)).symm
    have hrN : r ≤ N' := by
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      have f1 : (S.card : ℝ) ≤ N' := by rw [hN']; exact_mod_cast card_le_univ S
      have f2 : (T.card : ℝ) ≤ N' := by rw [hN']; exact_mod_cast card_le_univ T
      rw [sq]; gcongr
    -- the random part
    have e1 : edgesIn (sGraph P ρ i) S T = ∑ u ∈ S', ∑ v ∈ T', Xm P (fun j => (i, j)) ρ u v +
        k * ∑ u ∈ S', ∑ v ∈ T', Qmean P u v := by
      rw [edgesIn, hS', hT', mul_sum, ← sum_add_distrib, sum_map]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum, ← sum_add_distrib, sum_map]
      refine sum_congr rfl fun v _ => ?_
      rw [adj_sGraph hP, Xm, Matrix.sum_apply]
      simp only [Ym, Matrix.sub_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Function.Embedding.subtype_apply]
      ring
    have e2 := rect_le_norm (Xm P (fun j => (i, j)) ρ) S' T'
    have e3 := rect_Qmean hP hΔ (by omega) S' T'
    rw [hc1, hc2, ← hr, ← hNd] at e3
    rw [hc1, hc2, ← hr] at e2
    have e4 : ‖Xm P (fun j => (i, j)) ρ‖ ≤ lam := by
      by_contra h
      exact hx (Or.inl ⟨i, not_le.1 h⟩)
    have e5 : |k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card)| ≤ k / N * (3 * k) * r := by
      have hN'p : 0 < N' := by linarith
      have e6 : k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card) =
          -(k / N * (3 * k) * (r * r / N')) := by
        rw [hst]; field_simp; rw [hcardO]; ring
      rw [e6, abs_neg, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hN'p]
      exact mul_le_mul_of_nonneg_left hrN hr0
    have hN'p : 0 < N' := by linarith
    have e9 : |(k / N' - gmean (sGraph P ρ i) / N') * ((S.card : ℝ) * T.card)| ≤ 2 * r := by
      have e10 : (k / N' - gmean (sGraph P ρ i) / N') * ((S.card : ℝ) * T.card) =
          -(gmean (sGraph P ρ i) - k) * (r * r / N') := by rw [hst]; field_simp; ring
      have e11 : r * r / N' ≤ r := by
        rw [div_le_iff₀ hN'p]; exact mul_le_mul_of_nonneg_left hrN hr0
      rw [e10, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ r * r / N')]
      exact mul_le_mul (hmean i) e11 (by positivity) (by norm_num)
    have e7 : edgesIn (sGraph P ρ i) S T - gmean (sGraph P ρ i) / N' * (S.card * T.card) =
        ∑ u ∈ S', ∑ v ∈ T', Xm P (fun j => (i, j)) ρ u v +
        k * (∑ u ∈ S', ∑ v ∈ T', Qmean P u v - (S.card : ℝ) * T.card / N) +
        (k * ((S.card : ℝ) * T.card / N) - k / N' * (S.card * T.card)) +
        (k / N' - gmean (sGraph P ρ i) / N') * ((S.card : ℝ) * T.card) := by rw [e1]; ring
    rw [e7]
    have e8 : |(k : ℝ) * (∑ u ∈ S', ∑ v ∈ T', Qmean P u v - (S.card : ℝ) * T.card / N)| ≤
        k * ((Δ + 1) / N * r) := by
      rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul_of_nonneg_left e3 hk0
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add e2 e8)) e5)) e9).trans ?_)
    calc _ ≤ lam * r + k * ((Δ + 1) / N * r) + k / N * (3 * k) * r + 2 * r := by gcongr
      _ = (lam + k / N * (Δ + 1 + 3 * k) + 2) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrect hr0
  · rw [one_mul]
    refine le_trans ?_ hrow
    have h1 : ((nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i) v).card : ℝ) ≤ (3 * q : ℕ) := by
      exact_mod_cast rows_le hP hx i i u v (Or.inl huv)
    push_cast at h1
    linarith
  · rw [one_mul]
    refine le_trans ?_ hrow
    have hsub : nbh (sGraph P ρ i) u ∩ nbh (others F P ρ i) v ⊆
        ((nbh (sGraph P ρ i) u).filter fun w : Outside (pts ρ) => (leaveGraph P).Adj (v : V) w) ∪
          (univ.erase i).biUnion fun i' => nbh (sGraph P ρ i) u ∩ nbh (sGraph P ρ i') v := by
      intro w hw
      obtain ⟨h1, h2⟩ := mem_inter.1 hw
      rw [mem_union, mem_filter, mem_biUnion]
      rcases mem_nbh.1 h2 with h | h | ⟨i', hi, h⟩
      · exact Or.inl ⟨h1, hF h⟩
      · exact Or.inl ⟨h1, h.1⟩
      · exact Or.inr ⟨i', mem_erase.2 ⟨hi, mem_univ _⟩, mem_inter.2 ⟨h1, mem_nbh.2 h⟩⟩
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      (fixed_le hP hx i u v) (card_biUnion_le_card_mul _ _ (3 * q) fun i' hi' =>
        rows_le hP hx i i' u v (Or.inr (mem_erase.1 hi').1.symm))))
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h1
    have h2 : ((nbh (sGraph P ρ i) u ∩ nbh (others F P ρ i) v).card : ℝ) ≤ (7 * q : ℕ) := by
      exact_mod_cast h1.trans (by omega)
    push_cast at h2
    exact h2

end Good

set_option maxHeartbeats 1000000 in
/-- **Lemma 7.4 (Sampling).** Let `0 < κ < 1/100` and `k ≍ N^κ`, let `F` be any graph of maximum degree at most `c k`
and let `|d_v - k| ≤ c`. Let `ρ` be a uniformly random sequence of `3 k` distinct points. Then uniformly over all
`P ∈ Ω(F, d)` the pair `(P, ρ)` is admissible and good with probability `1 - o(1)`: for every `ε > 0` and all large
`N` at most the proportion `ε` of the sequences fails. The bound on `N` does not depend on `F`, `d` or `P`. -/
theorem sampling {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V → ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ),
      Range κ c k (Fintype.card V) → Setting c k F d →
      ∀ P ∈ Omega F d, ∀ [DecidablePred fun ρ : Seq3 k V => ¬Good F P ρ],
        ((univ.filter fun ρ : Seq3 k V => ¬Good F P ρ).card : ℝ) ≤ ε * Fintype.card (Seq3 k V) := by
  classical
  intro ε hε
  set R := expo κ with hR
  have hR1 : 1 ≤ R := one_le_expo hκ
  set s := 2 * R with hs
  set q' := 2 ^ s with hq'
  have hq'R : 2 * R ≤ q' := (Nat.lt_two_pow_self).le
  set e := 2 * c + 1 with he
  have he3 : 3 ≤ e := by linarith
  set C₁ : ℝ := 9 * e + 27 + 9 * e ^ 2 + 81 + 27 * e with hC₁
  set C₂ : ℝ := 3 * (2 ^ (2 * q') * (q' : ℝ) ^ (2 * q')) with hC₂
  set C₃ : ℝ := 3 * e ^ 6 + 9 ^ 6 with hC₃
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by have : 0 < q' := by rw [hq']; positivity
                           positivity
  have hC₃0 : 0 < C₃ := by positivity
  obtain ⟨N₀, hN₀⟩ := range_scale hκ hκ1 hc (max (2 * (C₁ + C₂ + C₃) / ε) (e + 150))
  refine ⟨N₀, ?_⟩
  intro V _ _ hN k F d hRg hS P hPh _
  obtain ⟨hsc, hT, -⟩ := hN₀ k _ hN hRg
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  rw [max_le_iff] at hT
  obtain ⟨T1, T2⟩ := hT
  have ht0 := hsc.pos
  have h1t := hsc.one_le
  have hNp := hsc.N_pos
  have hk0 := hsc.k_pos
  have hk1 := hsc.one_le_k
  have hkt := hsc.pow
  obtain ⟨hP, hF, hdeg⟩ := mem_host.1 hPh
  have hNn : 0 < Fintype.card V := by exact_mod_cast hNp
  have : Nonempty V := Fintype.card_pos_iff.1 hNn
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have hpow : ∀ {a b : ℕ}, a ≤ b → t ^ a ≤ t ^ b := fun h => pow_le_pow_right₀ h1t h
  -- the degrees in `L = F + A`
  set Δ := ⌊e * k⌋₊ with hΔd
  have hΔe : (Δ : ℝ) ≤ e * k := Nat.floor_le (by positivity)
  have hΔ : ∀ v, (nbh (leaveGraph P) v).card ≤ Δ := by
    intro v
    refine Nat.le_floor ?_
    have h1 : nbh (leaveGraph P) v ⊆ nbh F v ∪ nbh (freeLeave F P) v := by
      intro w hw
      rw [mem_union, mem_nbh, mem_nbh]
      by_cases h : F.Adj v w
      · exact Or.inl h
      · exact Or.inr ⟨mem_nbh.1 hw, h⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_nbh_forb, card_nbh_free hPh] at h2
    have h3 : ((nbh (leaveGraph P) v).card : ℝ) ≤ forbDeg F v + d v := by exact_mod_cast h2
    have h4 := hS.forb v
    have h5 := (abs_le.1 (hS.deg v)).2
    rw [he]; nlinarith
  -- admissibility
  have a1 := badA_tail (ι := Fin 3 × Fin k) (F := (⊥ : SimpleGraph V)) (d := fun _ => 0) (f₀ := 0) (d₀ := 0) hP hΔ
    (m := 0) (by
      refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ h => ?_))
      rcases h with h | h
      exacts [h (forbDeg_bot v), h rfl])
  have hcard : Fintype.card (Fin 3 × Fin k) = 3 * k := by simp
  have b1 : Pr (fun x : Fin 3 × Fin k → V => BadPos P x) ≤ C₁ / t := by
    refine a1.trans ?_
    rw [hcard, div_le_div_iff₀ hNp ht0]
    have hk4 : (k : ℝ) ^ 4 * t ≤ N := by
      rw [← hkt, ← pow_mul, ← pow_succ]; exact (hpow (by norm_num)).trans hsc.lo
    have p2 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
    have h1 : ((3 * k : ℕ) : ℝ) * ((0 : ℕ) : ℝ) + ((3 * k : ℕ) : ℝ) ^ 2 * Δ + ((3 * k : ℕ) : ℝ) ^ 3 +
        ((3 * k : ℕ) : ℝ) ^ 2 * (Δ : ℝ) ^ 2 + ((3 * k : ℕ) : ℝ) ^ 4 + ((3 * k : ℕ) : ℝ) ^ 3 * Δ ≤
        C₁ * (k : ℝ) ^ 4 := by
      push_cast
      calc _ ≤ (3 * k : ℝ) * 0 + (3 * k : ℝ) ^ 2 * (e * k) + (3 * k : ℝ) ^ 3 +
            (3 * k : ℝ) ^ 2 * (e * k) ^ 2 + (3 * k : ℝ) ^ 4 + (3 * k : ℝ) ^ 3 * (e * k) := by gcongr
        _ = (9 * e + 27) * (k : ℝ) ^ 3 + (9 * e ^ 2 + 81 + 27 * e) * (k : ℝ) ^ 4 := by ring
        _ ≤ (9 * e + 27) * (k : ℝ) ^ 4 + (9 * e ^ 2 + 81 + 27 * e) * (k : ℝ) ^ 4 := by gcongr
        _ = _ := by rw [hC₁]; ring
    calc _ ≤ C₁ * (k : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_right h1 ht0.le
      _ = C₁ * ((k : ℝ) ^ 4 * t) := by ring
      _ ≤ C₁ * N := by gcongr
  -- goodness
  have a2 := badG_tail (V := V) (k := k) hP hΔ 6 s (lam := t ^ 16) (by positivity)
  have b2 : Pr (fun x : Fin 3 × Fin k → V => BadG P k 6 (t ^ 16) x) ≤ (C₂ + C₃) / t := by
    refine a2.trans ?_
    rw [← hq', add_div]
    refine add_le_add ?_ ?_
    · have h1 : N * (k : ℝ) ^ q' / (t ^ 16) ^ (2 * q') ≤ 1 / t := by
        rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
        calc N * (k : ℝ) ^ q' * t ≤ t ^ (20 * R) * (t ^ 20) ^ q' * t := by
              rw [hkt]; gcongr; exact hsc.hi
          _ = t ^ (20 * R + 20 * q' + 1) := by rw [← pow_mul, ← pow_add, ← pow_succ]
          _ ≤ t ^ (16 * (2 * q')) := hpow (by omega)
          _ = _ := by rw [pow_mul]
      calc _ = C₂ * (N * (k : ℝ) ^ q' / (t ^ 16) ^ (2 * q')) := by rw [hC₂]; push_cast; ring
        _ ≤ C₂ * (1 / t) := by gcongr
        _ = _ := by ring
    · have hx : ∀ y : ℝ, 0 ≤ y → N ^ 2 * (y * (k : ℝ) ^ 2 / N) ^ 6 ≤ y ^ 6 / t := by
        intro y hy
        have h1 : N ^ 2 * (y * (k : ℝ) ^ 2 / N) ^ 6 = y ^ 6 * ((k : ℝ) ^ 12 / N ^ 4) := by field_simp
        have h2 : (k : ℝ) ^ 12 / N ^ 4 ≤ 1 / t := by
          rw [div_le_div_iff₀ (by positivity) ht0, one_mul]
          calc (k : ℝ) ^ 12 * t = t ^ 241 := by rw [← hkt]; ring
            _ ≤ t ^ 400 := hpow (by norm_num)
            _ = (t ^ 100) ^ 4 := by rw [← pow_mul]
            _ ≤ N ^ 4 := by gcongr; exact hsc.lo
        rw [h1]
        calc _ ≤ y ^ 6 * (1 / t) := by gcongr
          _ = _ := by ring
      have h3 : (k * (Δ / N) : ℝ) ^ 6 ≤ (e * (k : ℝ) ^ 2 / N) ^ 6 := by
        gcongr
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hNp.le
        calc (k : ℝ) * Δ ≤ k * (e * k) := by gcongr
          _ = _ := by ring
      have h4 : ((3 * k : ℝ) ^ 2 * (1 / N)) = 9 * (k : ℝ) ^ 2 / N := by ring
      rw [h4]
      calc _ ≤ 3 * N ^ 2 * (e * (k : ℝ) ^ 2 / N) ^ 6 + N ^ 2 * (9 * (k : ℝ) ^ 2 / N) ^ 6 := by gcongr
        _ = 3 * (N ^ 2 * (e * (k : ℝ) ^ 2 / N) ^ 6) + N ^ 2 * (9 * (k : ℝ) ^ 2 / N) ^ 6 := by ring
        _ ≤ 3 * (e ^ 6 / t) + 9 ^ 6 / t := add_le_add
            (mul_le_mul_of_nonneg_left (hx e (by linarith)) (by norm_num)) (hx 9 (by norm_num))
        _ = _ := by rw [hC₃]; ring
  -- both
  have b3 : Pr (fun x : Fin 3 × Fin k → V => BadPos P x ∨ BadG P k 6 (t ^ 16) x) ≤ ε / 2 := by
    refine (pr_or _ _).trans ((add_le_add b1 b2).trans ?_)
    rw [← add_div, div_le_iff₀ ht0]
    rw [div_le_iff₀ hε] at T1
    linarith
  have hkN : (k : ℝ) * t ^ 80 ≤ N := hsc.k_mul_le
  have ht50 : 50 ≤ t := by linarith
  have ht8 : t ≤ t ^ 80 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 80 := hpow (by norm_num)
  have hkN' : (k : ℝ) * 50 ≤ N := by nlinarith
  have h6k : 6 * k < Fintype.card V := by
    have : (6 * k : ℝ) < N := by linarith
    rw [hNd] at this
    exact_mod_cast this
  have hk2 : (k : ℝ) ^ 2 * t ≤ N := by
    rw [← hkt, ← pow_mul, ← pow_succ]; exact (hpow (by norm_num)).trans hsc.lo
  have hk2' : (k : ℝ) ^ 2 * t ^ 2 ≤ N := by
    rw [← hkt, ← pow_mul, ← pow_add]; exact (hpow (by norm_num)).trans hsc.lo
  have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hemb := emb_le b3 (by rw [hcard]; push_cast; nlinarith) hNn
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hemb
  refine le_trans ?_ hemb
  refine (Nat.cast_le (α := ℝ)).2 (card_le_card fun ρ hρ => ?_)
  rw [mem_filter] at hρ ⊢
  refine ⟨hρ.1, ?_⟩
  by_contra hbad
  push Not at hbad
  have hadm : Admissible F P (pts ρ) := admissible_of hPh hbad.1
  have hout := card_outside_pts ρ
  have hmean := gmean_sGraph hPh hadm (by omega)
  have hkt1 : 150 ≤ (k : ℝ) := by
    rw [← hkt]; linarith [le_self_pow₀ h1t (show 20 ≠ 0 by norm_num)]
  have hhalf : ∀ i, (k : ℝ) ≤ 2 * gmean (sGraph P ρ i) := fun i => by
    linarith [(abs_le.1 (hmean i)).1]
  refine hρ.2 ⟨hadm, good_of hPh hbad.2 hΔ h6k hmean (fun i => ?_) fun i => ?_⟩
  · have h1 := scale_ratio hk0.le (gmean_nonneg _) (show (0 : ℝ) ≤ 7 / 10 by norm_num) (by norm_num) (hhalf i)
    rw [hsc.rpow_row] at h1
    push_cast
    have h2 : (84 : ℝ) ≤ t ^ 14 := by linarith [le_self_pow₀ h1t (show 14 ≠ 0 by norm_num)]
    linarith
  · have h0 := scale_ratio hk0.le (gmean_nonneg _) (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num) (hhalf i)
    rw [hsc.rpow_rect] at h0
    have h1 : (k : ℝ) / N * (Δ + 1 + 3 * k) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hNp]
      calc (k : ℝ) * (Δ + 1 + 3 * k) ≤ k * (e * k + 1 * k + 3 * k) := by gcongr; linarith
        _ = (e + 4) * (k : ℝ) ^ 2 := by ring
        _ ≤ t * (k : ℝ) ^ 2 := by gcongr; linarith
        _ ≤ N := by linarith
    have h2 : (1 : ℝ) ≤ t ^ 16 := one_le_pow₀ h1t
    have h3 : t ^ 16 * 8 ≤ t ^ 18 := by
      calc t ^ 16 * 8 ≤ t ^ 16 * t ^ 2 := by gcongr; nlinarith
        _ = t ^ 18 := by ring
    linarith

end TdHost.AllTests

end
