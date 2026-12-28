module

public import TdHost.AllTests.Sampling

/-!
# Proposition 7.1. Almost all packings pass the tests

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

* `InRange`: the assumptions of Proposition 7.1 with explicit constants.
* `gmean_restr`: the mean `h'` of the restricted free leave is `h + O(k² / N)`.
* `failed_test_survives`: a test that fails for the free leave also fails on `V'` with half the multiplier, for most
  sequences.
* `coloured_mean_pattern`, `coloured_event_pattern`: **Lemma 7.5** as in the paper, uniformly over the patterns.
* `joint_rare`: the estimate (7.7).
* `all_tests_large`, `all_tests`: **Proposition 7.1**.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdHost.AllTests

open Finset StsV4 StsV4.Local StsV4.Local.Prescription
open StsV4.Host StsV4.Host.DeletionBridge StsV4.Host.SchemeBridge StsV4.Colour.PaletteBridge
open StsV4.Colour (Palette.Colouring Palette.IsColouring Palette.meanCol)
open StsV4.Prob.Finite (uExp uProb)

/-- **The assumptions of Proposition 7.1:** `k ≍ N^κ`; the graph `F` has maximum degree at most `c k` and is otherwise
arbitrary; `|d_v - k| ≤ c`; and `d` is constant outside the set `X` of at most `c k²` points. -/
structure InRange {V : Type} [Fintype V] (κ c : ℝ) (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V) :
    Prop where
  range : Range κ c k (Fintype.card V)
  setting : Setting c k F d
  few : (X.card : ℝ) ≤ c * k ^ 2
  flat : ∀ u ∉ X, ∀ v ∉ X, d u = d v

/-! ### The mean degree after the deletion -/

section Survive

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

lemma edgesIn_univ {W : Type} [Fintype W] (A : SimpleGraph W) :
    edgesIn A univ univ = ∑ u, ((nbh A u).card : ℝ) := by
  classical
  unfold edgesIn
  exact sum_congr rfl fun u _ => by rw [sum_adj, inter_univ]

lemma gmean_mul {W : Type} [Fintype W] (hN : (0 : ℝ) < Fintype.card W) (A : SimpleGraph W) :
    gmean A * Fintype.card W = edgesIn A univ univ := by
  rw [edgesIn_univ, gmean, meanDeg, degSum, div_mul_cancel₀ _ hN.ne']

lemma gmean_le {W : Type} [Fintype W] (hN : (0 : ℝ) < Fintype.card W) {A : SimpleGraph W} {m : ℝ}
    (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m) : gmean A ≤ m := by
  refine le_of_mul_le_mul_right ?_ hN
  rw [gmean_mul hN, edgesIn_univ]
  refine (sum_le_sum fun u _ => hA u).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **The mean `h'`:** the deletion of `n ≤ N / 2` points changes the mean degree by at most `6 n m / N`, where `m`
bounds the degrees. -/
theorem gmean_restr (R : I ↪ V) {A : SimpleGraph V} {m : ℝ} (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m)
    (hN : (0 : ℝ) < Fintype.card V) (hI : 2 * Fintype.card I ≤ Fintype.card V) :
    |gmean (restrOut R A) - gmean A| ≤ 6 * (Fintype.card I * m) / Fintype.card V := by
  classical
  have hO : (Fintype.card (Out R) : ℝ) = Fintype.card V - Fintype.card I := by
    have : (Fintype.card (Out R) : ℝ) + Fintype.card I = Fintype.card V := by exact_mod_cast card_out R
    linarith
  have hI' : 2 * (Fintype.card I : ℝ) ≤ Fintype.card V := by exact_mod_cast hI
  have hO2 : (Fintype.card V : ℝ) / 2 ≤ Fintype.card (Out R) := by linarith
  have hO0 : (0 : ℝ) < Fintype.card (Out R) := by linarith
  obtain ⟨h1, h2⟩ := edges_loss R A univ univ
  have hk : keep R (univ : Finset V) = univ := by ext; simp [keep]
  have h3 := edgesIn_keep R A univ univ
  rw [hk] at h3
  rw [← h3, ← gmean_mul hO0, ← gmean_mul hN] at h1 h2
  have h4 : ∑ i, rectWeight A univ univ (R i) ≤ Fintype.card I * (2 * m) := by
    refine (sum_le_sum fun i _ => (?_ : _ ≤ 2 * m)).trans (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
    have h5 : ∀ x, ∑ v ∈ (univ : Finset V), adj A x v = (nbh A x).card := fun x => by rw [sum_adj, inter_univ]
    unfold rectWeight
    simp only [mem_univ, ite_true]
    rw [sum_congr rfl fun u _ => adj_symm A u (R i), h5]
    linarith [hA (R i)]
  have h6 := gmean_nonneg A
  have h7 := gmean_le hN hA
  have h8 : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have h9 := mul_le_mul_of_nonneg_left h7 h8
  have h10 : 0 ≤ (Fintype.card I : ℝ) * gmean A := by positivity
  rw [hO] at h1 h2 hO0 hO2
  have h11 : |(gmean (restrOut R A) - gmean A) * (Fintype.card V - Fintype.card I)| ≤
      3 * (Fintype.card I * m) := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hO0] at h11
  rw [le_div_iff₀ hN]
  have h12 := mul_le_mul_of_nonneg_left hO2 (abs_nonneg (gmean (restrOut R A) - gmean A))
  linarith

lemma scale_ratio' {x y p ρ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hρ : 1 ≤ ρ)
    (h : x ≤ ρ * y) : x ^ p ≤ ρ * y ^ p := by
  calc x ^ p ≤ (ρ * y) ^ p := Real.rpow_le_rpow hx h hp
    _ = ρ ^ p * y ^ p := Real.mul_rpow (by linarith) hy
    _ ≤ ρ ^ (1 : ℝ) * y ^ p := by
        gcongr
    _ = _ := by rw [Real.rpow_one]

/-- The case of a rectangle, at a real scale and with a margin for the change of the mean degree. -/
lemma rect_survives_real {k : ℝ} (hk0 : 0 ≤ k) {A : SimpleGraph V} {m b : ℝ} (hA : ∀ v, ((nbh A v).card : ℝ) ≤ m)
    (hb : 0 < b) (hN : (0 : ℝ) < Fintype.card V)
    (hI : 2 * Fintype.card I ≤ Fintype.card V)
    (hm : 64 * (Fintype.card I * m) ≤ Fintype.card V * b)
    (hc : 32 * (k * Fintype.card I) ≤ √(Fintype.card V) * b) (S T : Finset V)
    (hST : b * √((S.card : ℝ) * T.card) <
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)|)
    (Q : (I ↪ V) → Prop) [DecidablePred Q] (hQ : ∀ R, Q R →
      |edgesIn (restrOut R A) (keep R S) (keep R T) -
        k / Fintype.card (Out R) * ((keep R S).card * (keep R T).card)| ≤
          3 * b / 4 * √(((keep R S).card : ℝ) * (keep R T).card)) :
    ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card (I ↪ V) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [edgesIn] at hST
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [edgesIn] at hST
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have ht1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
  have hsN : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have htN : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set s : ℝ := (S.card : ℝ) with hs
  set t : ℝ := (T.card : ℝ) with ht
  set h : ℝ := (Fintype.card I : ℝ) with hh
  have hh0 : 0 ≤ h := Nat.cast_nonneg _
  set r := √(s * t) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r * r = s * t := Real.mul_self_sqrt (by positivity)
  have hq0 : 0 < √N := Real.sqrt_pos.2 hN
  have hqq : √N * √N = N := Real.mul_self_sqrt hN.le
  have hsr : s ≤ √N * r := by
    rw [hr, ← Real.sqrt_mul hN.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc s ^ 2 = s * s * 1 := by ring
      _ ≤ N * s * t := by gcongr
      _ = _ := by ring
  have htr : t ≤ √N * r := by
    rw [hr, ← Real.sqrt_mul hN.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc t ^ 2 = t * 1 * t := by ring
      _ ≤ N * s * t := by gcongr
      _ = _ := by ring
  have hrN : r ≤ N := by
    refine Real.sqrt_le_iff.2 ⟨hN.le, ?_⟩
    rw [sq]; gcongr
  refine few_of_weight (w := rectWeight A S T) (rectWeight_nonneg A S T)
    (x := b / 8 * r) (by positivity) hN ?_ Q fun R hR => ?_
  · rw [sum_rectWeight]
    have h1 := edgesIn_le hA S T
    calc 4 * (h * (2 * edgesIn A S T)) ≤ 4 * (h * (2 * (m * r))) := by gcongr
      _ = 64 * (h * m) * r / 8 := by ring
      _ ≤ N * b * r / 8 := by gcongr
      _ = _ := by ring
  · by_contra h1
    push Not at h1
    obtain ⟨h2, h3⟩ := edges_loss R A S T
    have h4 := hQ R hR
    rw [edgesIn_keep, card_keep, card_keep] at h4
    set X := univ.map R with hX
    have hXc : X.card = Fintype.card I := by rw [hX, card_map, card_univ]
    have hcardO : (Fintype.card (Out R) : ℝ) = N - h := by
      have : (Fintype.card (Out R) : ℝ) + h = N := by rw [hh, hNd]; exact_mod_cast card_out R
      linarith
    rw [hcardO] at h4
    set s₁ : ℝ := ((S \ X).card : ℝ) with hs₁
    set t₁ : ℝ := ((T \ X).card : ℝ) with ht₁
    have a1 : s₁ ≤ s := Nat.cast_le.2 (card_le_card sdiff_subset)
    have a2 : t₁ ≤ t := Nat.cast_le.2 (card_le_card sdiff_subset)
    have a3 : s ≤ s₁ + h := by
      have : S.card ≤ (S \ X).card + Fintype.card I := by
        rw [← hXc]; have := le_card_sdiff X S; omega
      rw [hs, hs₁, hh]; exact_mod_cast this
    have a4 : t ≤ t₁ + h := by
      have : T.card ≤ (T \ X).card + Fintype.card I := by
        rw [← hXc]; have := le_card_sdiff X T; omega
      rw [ht, ht₁, hh]; exact_mod_cast this
    have a5 : 0 ≤ s₁ := Nat.cast_nonneg _
    have a6 : 0 ≤ t₁ := Nat.cast_nonneg _
    have hI' : 2 * h ≤ N := by rw [hh, hNd]; exact_mod_cast hI
    have hNh : N / 2 ≤ N - h := by linarith
    have hNh0 : 0 < N - h := by linarith
    -- the change of the centring term
    have b1 : |k / N * (s * t) - k / (N - h) * (s₁ * t₁)| ≤ b / 8 * r := by
      have c1 : 0 ≤ s * t - s₁ * t₁ := sub_nonneg.2 (by gcongr)
      have c2 : s * t - s₁ * t₁ ≤ h * t + s * h := by nlinarith
      have c3 : k / (N - h) - k / N = k * h / (N * (N - h)) := by field_simp; ring
      have c4 : 0 ≤ k * h / (N * (N - h)) := by positivity
      have c5 : k * h / (N * (N - h)) * (s₁ * t₁) ≤ 2 * (k * h / N) * r := by
        have c5' : s₁ * t₁ ≤ N * r := by
          calc s₁ * t₁ ≤ s * t := by gcongr
            _ = r * r := hrr.symm
            _ ≤ N * r := by gcongr
        calc _ ≤ k * h / (N * (N / 2)) * (N * r) :=
              mul_le_mul (by gcongr) c5' (by positivity) (by positivity)
          _ = _ := by field_simp
      have c6 : k / N * (s * t - s₁ * t₁) ≤ 2 * (k * h / √N) * r := by
        calc _ ≤ k / N * (h * (√N * r) + (√N * r) * h) := by
              gcongr
              exact c2.trans (by gcongr)
          _ = 2 * (k * h / N * √N) * r := by ring
          _ = 2 * (k * h / √N) * r := by
              congr 2
              rw [div_mul_eq_mul_div, div_eq_div_iff hN.ne' hq0.ne', mul_assoc, hqq]
      have c7 : k * h / N ≤ k * h / √N := by
        have hN1 : 1 ≤ N := hs1.trans hsN
        have : √N ≤ N := by
          calc √N = √N * 1 := (mul_one _).symm
            _ ≤ √N * √N := by gcongr; exact Real.one_le_sqrt.2 hN1
            _ = N := hqq
        gcongr
      have c8 : k * h / √N ≤ b / 32 := by
        rw [div_le_iff₀ hq0]; linarith
      have e : k / N * (s * t) - k / (N - h) * (s₁ * t₁) =
          k / N * (s * t - s₁ * t₁) - k * h / (N * (N - h)) * (s₁ * t₁) := by rw [← c3]; ring
      have c9 : 0 ≤ k / N * (s * t - s₁ * t₁) := by positivity
      have c10 : 0 ≤ k * h / (N * (N - h)) * (s₁ * t₁) := by positivity
      have c11 : 2 * (k * h / √N) * r ≤ 2 * (b / 32) * r := by gcongr
      have c12 : 2 * (k * h / N) * r ≤ 2 * (b / 32) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c7.trans c8) two_pos.le) hr0.le
      have c13 : 0 ≤ b * r := by positivity
      rw [e, abs_le]
      constructor <;> linarith
    have b2 : 3 * b / 4 * √(s₁ * t₁) ≤ 3 * b / 4 * r :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) (by positivity)
    have b3 := abs_le.1 (h4.trans b2)
    have b4 := abs_le.1 b1
    refine absurd hST (not_lt.2 ?_)
    rw [abs_le]
    constructor <;> linarith [b3.1, b3.2, b4.1, b4.2]
end Survive

/-- **A failed test survives the deletion.** Let `A` have degrees at most `2 k` and mean `h ≥ k / 2`. If a test (3.2)
with the multiplier `a` and the scale `h` fails for `A`, then for all but a quarter of the sequences of `3 k` points a
test with the multiplier `a / 2`, at the scale `h'` of the restricted graph, fails for the restriction of `A`. -/
theorem failed_test_survives {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F A : SimpleGraph V), Range κ c k (Fintype.card V) →
      (∀ v, ((nbh A v).card : ℝ) ≤ 2 * k) → (k : ℝ) / 2 ≤ gmean A → (∀ u v, A.Adj u v → ¬F.Adj u v) →
      ¬PassesTests (gmean A) a F A →
      ∀ Q : Seq3 k V → Prop, [DecidablePred Q] →
      (∀ R, Q R → PassesTests (gmean (restrOut R A)) (a / 2) (restrOut R F) (restrOut R A)) →
      ((univ.filter Q).card : ℝ) ≤ 1 / 4 * Fintype.card (Seq3 k V) := by
  obtain ⟨N₀, h⟩ := range_scale hκ hκ1 hc (max 192 (768 / a))
  refine ⟨N₀, ?_⟩
  intro V _ _ hN k F A hR hA hlow hAF hT Q _ hQ
  obtain ⟨hs, hT0, -⟩ := h k _ hN hR
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  simp only [max_le_iff] at hT0
  obtain ⟨g1, g2⟩ := hT0
  have hNp := hs.N_pos
  have hk1 := hs.one_le_k
  have h1t := hs.one_le
  have ht0 := hs.pos
  rw [div_le_iff₀ ha] at g2
  have hI : (Fintype.card (Fin 3 × Fin k) : ℝ) = 3 * k := by simp
  have htk : t ^ 20 = k := hs.pow
  have hkt : t ≤ k := by rw [← htk]; exact le_self_pow₀ h1t (by norm_num)
  have hkk : (k : ℝ) * k * t ^ 60 ≤ Fintype.card V := by
    refine le_trans (le_of_eq ?_) hs.lo
    rw [← htk]; ring
  have hkk1 : (k : ℝ) * k * t ≤ Fintype.card V := by
    refine le_trans ?_ hkk
    gcongr
    exact le_self_pow₀ h1t (by norm_num)
  have hsq : (k : ℝ) * k * t ≤ √(Fintype.card V) := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans (le_of_eq ?_) (le_trans (pow_le_pow_right₀ h1t (show 82 ≤ 100 by norm_num)) hs.lo)
    rw [← htk]; ring
  have hkk0 : 0 < (k : ℝ) * k := by positivity
  have hI2 : 2 * Fintype.card (Fin 3 × Fin k) ≤ Fintype.card V := by
    have h3 : (2 : ℝ) * Fintype.card (Fin 3 × Fin k) ≤ Fintype.card V := by rw [hI]; nlinarith
    exact_mod_cast h3
  set s := gmean A with hsd
  have hs1 : 1 ≤ s := by linarith
  have hs2 : s ≤ 2 * k := gmean_le hNp hA
  have hr1 : (1 : ℝ) ≤ s ^ (9 / 10 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  -- the mean after the deletion
  have hδ : ∀ R : Seq3 k V, |gmean (restrOut R A) - s| ≤ 36 / t := by
    intro R
    refine (gmean_restr R hA hNp hI2).trans ?_
    rw [hI, div_le_div_iff₀ hNp ht0]
    calc 6 * (3 * (k : ℝ) * (2 * k)) * t = 36 * (k * k * t) := by ring
      _ ≤ _ := by gcongr
  have hδ1 : 36 / t ≤ 1 / 4 := by rw [div_le_iff₀ ht0]; linarith
  have hδ2 : 36 / t ≤ a / 8 := by rw [div_le_iff₀ ht0]; linarith
  have hup : ∀ R : Seq3 k V, gmean (restrOut R A) ≤ 5 / 4 * s := fun R => by
    linarith [(abs_le.1 (hδ R)).2]
  have hrow : ∀ R : Seq3 k V, a / 2 * gmean (restrOut R A) ^ (7 / 10 : ℝ) ≤ a * s ^ (7 / 10 : ℝ) := by
    intro R
    have h1 := scale_ratio (gmean_nonneg _) (by linarith : 0 ≤ s) (show (0 : ℝ) ≤ 7 / 10 by norm_num) (by norm_num)
      ((hup R).trans (by linarith))
    calc _ ≤ a / 2 * (2 * s ^ (7 / 10 : ℝ)) := by gcongr
      _ = _ := by ring
  have hinter : 4 * ((Fintype.card (Fin 3 × Fin k) : ℝ) * (2 + 2 * k)) ≤ Fintype.card V := by rw [hI]; nlinarith
  by_cases h1 : ∀ S T : Finset V, |edgesIn A S T - s / Fintype.card V * (S.card * T.card)| ≤
      a * s ^ (9 / 10 : ℝ) * √(S.card * T.card)
  · by_cases h2 : ∀ u v, u ≠ v → ((nbh A u ∩ nbh A v).card : ℝ) ≤ a * s ^ (7 / 10 : ℝ)
    · have h3 : ¬∀ u i, ((nbh A u ∩ nbh F i).card : ℝ) ≤ a * s ^ (7 / 10 : ℝ) :=
        fun h3 => hT ⟨hAF, h1, h2, h3⟩
      push Not at h3
      obtain ⟨u, v, h4⟩ := h3
      exact inter_survives hA hNp hinter u v h4 Q fun R hu hv hR' =>
        ((hQ R hR').fixed ⟨u, hu⟩ ⟨v, hv⟩).trans (hrow R)
    · push Not at h2
      obtain ⟨u, v, huv, h4⟩ := h2
      exact inter_survives hA hNp hinter u v h4 Q fun R hu hv hR' =>
        ((hQ R hR').rows ⟨u, hu⟩ ⟨v, hv⟩ fun h5 => huv (congrArg Subtype.val h5)).trans (hrow R)
  · push Not at h1
    obtain ⟨S, T, h2⟩ := h1
    have hb : a ≤ a * s ^ (9 / 10 : ℝ) := le_mul_of_one_le_right ha.le hr1
    refine rect_survives_real (k := s) (by linarith) hA (by positivity) hNp hI2 ?_ ?_ S T h2 Q fun R hR' => ?_
    · rw [hI]
      calc 64 * (3 * (k : ℝ) * (2 * k)) = (k * k) * 384 := by ring
        _ ≤ (k * k) * (t * a) := by gcongr; linarith
        _ = (k * k * t) * a := by ring
        _ ≤ Fintype.card V * (a * s ^ (9 / 10 : ℝ)) := by gcongr
    · rw [hI]
      calc 32 * (s * (3 * k)) ≤ 32 * (2 * k * (3 * k)) := by gcongr
        _ ≤ (k * k) * 768 := by nlinarith
        _ ≤ (k * k) * (t * a) := by gcongr
        _ = (k * k * t) * a := by ring
        _ ≤ √(Fintype.card V) * (a * s ^ (9 / 10 : ℝ)) := by gcongr
    · have h3 := (hQ R hR').rect (keep R S) (keep R T)
      set s' := gmean (restrOut R A) with hs'
      set M : ℝ := (Fintype.card (Out R) : ℝ) with hM
      set x : ℝ := ((keep R S).card : ℝ) * (keep R T).card with hx
      have hx0 : 0 ≤ x := by positivity
      have hM0 : 0 < M := by
        have h4 := card_out R
        have h5 : 0 < Fintype.card (Out R) := by
          have h6 : 0 < Fintype.card V := by exact_mod_cast hNp
          omega
        rw [hM]; exact_mod_cast h5
      have h5 : x / M ≤ √x := by
        rw [div_le_iff₀ hM0]
        have h6 : √x ≤ M := by
          refine Real.sqrt_le_iff.2 ⟨hM0.le, ?_⟩
          rw [hx, sq]
          exact mul_le_mul (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_le.2 (card_le_univ _)) (Nat.cast_nonneg _) hM0.le
        calc x = √x * √x := (Real.mul_self_sqrt hx0).symm
          _ ≤ √x * M := by gcongr
      have h6 : |s' / M * x - s / M * x| ≤ a / 8 * √x := by
        rw [show s' / M * x - s / M * x = (s' - s) * (x / M) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / M)]
        exact mul_le_mul ((hδ R).trans hδ2) h5 (by positivity) (by positivity)
      have h7 := scale_ratio' (gmean_nonneg (restrOut R A)) (by linarith : 0 ≤ s) (show (0 : ℝ) ≤ 9 / 10 by norm_num)
        (by norm_num) (by norm_num) (hup R)
      have h8 : a / 2 * s' ^ (9 / 10 : ℝ) * √x ≤ 5 / 8 * (a * s ^ (9 / 10 : ℝ)) * √x := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have h9 := mul_le_mul_of_nonneg_left h7 (half_pos ha).le
        linarith
      have h9 : a / 8 * √x ≤ (a * s ^ (9 / 10 : ℝ)) / 8 * √x :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      calc _ ≤ |edgesIn (restrOut R A) (keep R S) (keep R T) - s' / M * x| + |s' / M * x - s / M * x| :=
            abs_sub_le _ _ _
        _ ≤ 5 / 8 * (a * s ^ (9 / 10 : ℝ)) * √x + (a * s ^ (9 / 10 : ℝ)) / 8 * √x :=
            add_le_add (h3.trans h8) (h6.trans h9)
        _ = _ := by ring

/-! ### The joint estimate -/

section Joint

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The number of good packings with an event that is determined by `A'`, in terms of the data. -/
lemma card_deletion (F : SimpleGraph V) (d : V → ℕ) (R : Seq3 k V) [Fintype (Pat F d R)]
    (E : SimpleGraph (Outside (pts R)) → Prop) [DecidablePred E]
    [DecidablePred fun P => Good F P R ∧ E (restr (pts R) (freeLeave F P))] :
    (((Omega F d).filter fun P => Good F P R ∧ E (restr (pts R) (freeLeave F P))).card : ℝ) =
      ∑ π : Pat F d R, (∏ i, DeletionBridge.norm F R π.1 i) * ∑ z : GroupData (restr (pts R) F) (lists F d R π.1),
        if E (z.1.1 none) then tripleF (colF F R π.1) z else 0 := by
  classical
  let _ : ∀ (π : Pat F d R) i G, Fintype (Palette.Colouring (pal F R π.1 i) G) := fun π i G => Fintype.ofFinite _
  have h1 : ((Omega F d).filter fun P => Good F P R ∧ E (restr (pts R) (freeLeave F P))).card =
      ∑ P : {P // P ∈ Omega F d ∧ Good F P R}, if E (restr (pts R) (freeLeave F P.1)) then 1 else 0 := by
    rw [← card_filter]
    symm
    refine card_bij (fun P _ => P.1) (fun P hP => ?_) (fun P _ P' _ h => Subtype.ext h) fun P hP => ?_
    · exact mem_filter.2 ⟨P.2.1, P.2.2, (mem_filter.1 hP).2⟩
    · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hP
      exact ⟨⟨P, h2, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
  have h2 : (∑ P : {P // P ∈ Omega F d ∧ Good F P R}, if E (restr (pts R) (freeLeave F P.1)) then 1 else 0) =
      ∑ q : Σ π : Pat F d R, Σ z : GroupData (restr (pts R) F) (lists F d R π.1), ∀ i, Palette.Colouring (pal F R π.1 i) (z.1.1 (some i)),
        if E (q.2.1.1.1 none) then 1 else 0 :=
    Fintype.sum_equiv (dataEquiv F d R) _ _ fun P => rfl
  rw [h1, h2, Fintype.sum_sigma]
  push_cast
  refine sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_sigma, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  change (∑ _y : (∀ i, Palette.Colouring (pal F R π.1 i) (z.1.1 (some i))), if E (z.1.1 none) then (1 : ℝ) else 0) = _
  rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul]
  have h3 : ∀ i, (Fintype.card (Palette.Colouring (pal F R π.1 i) (z.1.1 (some i))) : ℝ) =
      DeletionBridge.norm F R π.1 i * colF F R π.1 i (z.1.1 (some i)) := by
    intro i
    rw [colF, mul_div_cancel₀ _ (norm_pos π.1 i).ne', Nat.card_eq_fintype_card]
  split_ifs
  · rw [mul_one, Nat.cast_prod, prod_congr rfl fun i _ => h3 i, prod_mul_distrib, tripleF,
      Fin.prod_univ_three (f := fun i => colF F R π.1 i (z.1.1 (some i)))]
  · simp
end Joint

/-- The constant of the range on `V'`. -/
noncomputable def outConst (c : ℝ) : ℝ := 3 * c + 2

lemma one_le_outConst {c : ℝ} (hc : 1 ≤ c) : 1 ≤ outConst c := by unfold outConst; linarith

/-- **The deleted system is in the range of Lemma 7.5,** and the moments of Proposition 6.5 hold with any fixed error,
uniformly over the sequences and over the patterns for which good data exist. -/
theorem pattern_setup {κ c δ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → ∀ R : Seq3 k V,
      Fintype.card V ≤ 2 * Fintype.card (Outside (pts R)) ∧
      Range κ (outConst c) k (Fintype.card (Outside (pts R))) ∧
      ∀ π : Pat F d R, Param (outConst c) k (restr (pts R) F) (lists F d R π.1) ∧
        (Nonempty (GroupData (restr (pts R) F) (lists F d R π.1)) →
          PairMoments (restr (pts R) F) (lists F d R π.1) (colF F R π.1) δ) := by
  obtain ⟨N₀, hN₀, h4⟩ := range_small hκ hκ1 hc (max (max 152 (palConst c + 3 : ℕ)) ((36 / δ) ^ 2)) 6 one_pos
  refine ⟨N₀, ?_⟩
  intro V _ _ hN k F d X hH R
  obtain ⟨hR, hS, hX, hflat⟩ := hH
  obtain ⟨hbig, hk1, hpow, hsm, -⟩ := h4 k _ hN hR
  simp only [max_le_iff] at hbig
  obtain ⟨⟨b1, b2⟩, b3⟩ := hbig
  have k152 : 152 ≤ k := by exact_mod_cast b1
  have kC : palConst c + 3 ≤ k := by exact_mod_cast b2
  have hk0 : (0 : ℝ) < k := by linarith
  have hNp : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have h6k : 6 * k ≤ Fintype.card V := by
    rw [← mul_div_assoc, div_le_one hNp] at hsm
    exact_mod_cast hsm
  have hout := card_outside_pts R
  have hhalf : Fintype.card V ≤ 2 * Fintype.card (Outside (pts R)) := by omega
  have hle : Fintype.card (Outside (pts R)) ≤ Fintype.card V := by omega
  have hpow' : k ^ 100 ≤ Fintype.card (Outside (pts R)) := by
    have : k ≤ k ^ 100 := Nat.le_self_pow (by norm_num) k
    omega
  have hmom : 36 * √(1 / (k : ℝ)) ≤ δ := by
    have g1 : √(1 / (k : ℝ)) ≤ δ / 36 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, div_le_iff₀ (by positivity)] at b3
      rw [div_le_iff₀ hk0, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  refine ⟨hhalf, (hR.delete hκ (by linarith) (by linarith) hle hhalf).mono (by unfold outConst; linarith),
    fun π => ⟨⟨fun v => ?_, fun j v => ?_⟩, fun h0 => (pairMoments hS k152 kC hpow' hX hflat π h0).mono hmom⟩⟩
  · refine ((Nat.cast_le.2 (forbDeg_restr R F v)).trans (hS.forb v)).trans ?_
    gcongr
    unfold outConst; linarith
  · exact (lists_close hS π.2.1 j v).trans (by unfold outConst; linarith)

/-- **Lemma 7.5 (i),** as in the paper: `𝔼_{𝒟'}[f_1 f_2 f_3] = 1 + o(1)`, uniformly over all patterns for which good
data exist. -/
theorem coloured_mean_pattern {κ c ε : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → ∀ (R : Seq3 k V)
      (π : Pat F d R), Nonempty (GroupData (restr (pts R) F) (lists F d R π.1)) →
      |uExp (fun z : GroupData (restr (pts R) F) (lists F d R π.1) => tripleF (colF F R π.1) z) - 1| ≤ ε := by
  obtain ⟨δ, N₁, hδ, h1⟩ := coloured_mean hκ hκ1 (one_le_outConst hc) hε
  obtain ⟨N₂, h2⟩ := pattern_setup hκ hκ1 hc hδ
  refine ⟨max (2 * N₁) N₂, fun {V} _ _ hN k F d X hH R π h0 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := h2 hN.2 k F d X hH R
  exact h1 (by omega) k _ _ _ g2 (g3 π).1 (colF_nonneg F R π.1) ((g3 π).2 h0) h0

/-- **Lemma 7.5 (ii),** as in the paper: let `ℰ_0` be an event determined by `A'` that is negligible for the uniform
graph with the degrees `d'` that avoids `H`, uniformly over all `H ⊇ F_*` of maximum degree `O(k)`. Then
`𝔼_{𝒟'}[1_{ℰ_0} f_1 f_2 f_3]` is negligible, uniformly over all patterns for which good data exist. -/
theorem coloured_event_pattern {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → ∀ (R : Seq3 k V)
      (π : Pat F d R), Nonempty (GroupData (restr (pts R) F) (lists F d R π.1)) →
      ∀ (E : SimpleGraph (Outside (pts R)) → Prop) [DecidablePred E],
      (∀ H, restr (pts R) F ≤ H → (∀ v, (forbDeg H v : ℝ) ≤ groupConst (outConst c) * k) →
        uProb (fun A : GraphState H (lists F d R π.1 none) => E A.1) ≤
          ((Fintype.card (Outside (pts R)) : ℝ) ^ (8 * (K + 1)))⁻¹) →
      uExp (fun z : GroupData (restr (pts R) F) (lists F d R π.1) =>
        if E (z.1.1 none) then tripleF (colF F R π.1) z else 0) ≤
          ((Fintype.card (Outside (pts R)) : ℝ) ^ K)⁻¹ := by
  obtain ⟨N₁, h1⟩ := coloured_event hκ hκ1 (one_le_outConst hc) K
  obtain ⟨N₂, h2⟩ := pattern_setup hκ hκ1 hc one_pos
  refine ⟨max (2 * N₁) N₂, fun {V} _ _ hN k F d X hH R π h0 E _ hE => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := h2 hN.2 k F d X hH R
  exact h1 (by omega) k _ _ _ g2 (g3 π).1 (colF_nonneg F R π.1) ((g3 π).2 h0) h0 E hE

open Classical in
/-- **The estimate (7.7)** for one sequence `R`: among the packings that are admissible and good with `R`, those for
which the restriction `A'` of the free leave fails the tests relative to `F_*` with the multiplier `a`, at its own mean
`h'`, are rare. -/
theorem joint_rare {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → ∀ R : Seq3 k V,
      (((Omega F d).filter fun P => Good F P R ∧
          ¬PassesTests (gmean (restr (pts R) (freeLeave F P))) a (restr (pts R) F)
            (restr (pts R) (freeLeave F P))).card : ℝ) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ * (Omega F d).card := by
  have hge := le_groupConst (one_le_outConst hc)
  obtain ⟨N₁, h1⟩ := coloured_mean_pattern hκ hκ1 hc (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N₂, h2⟩ := coloured_event_pattern hκ hκ1 hc (K + 1)
  obtain ⟨N₃, h3⟩ := random_graph_small hκ hκ1 ((one_le_outConst hc).trans hge) ha (8 * (K + 1 + 1))
  obtain ⟨N₄, h4⟩ := pattern_setup hκ hκ1 hc one_pos
  refine ⟨max N₁ (max N₂ (max N₄ (2 * max N₃ (2 ^ (K + 1))))), ?_⟩
  intro V _ _ hN k F d X hH R
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n4, n3'⟩ := hN
  obtain ⟨hhalf, hR', hP⟩ := h4 n4 k F d X hH R
  set N' := Fintype.card (Outside (pts R)) with hN'
  have n3 : N₃ ≤ N' := by omega
  have n5 : 2 ^ (K + 1) ≤ N' := by omega
  have hN'0 : (0 : ℝ) < N' := by
    have : 0 < N' := lt_of_lt_of_le (by positivity) n5
    exact_mod_cast this
  have hNp : (0 : ℝ) < Fintype.card V := by
    have h5 : N' ≤ Fintype.card V := Fintype.card_subtype_le _
    exact hN'0.trans_le (by exact_mod_cast h5)
  let _ : Fintype (Pat F d R) := Fintype.ofFinite _
  set E : SimpleGraph (Outside (pts R)) → Prop := fun A => ¬PassesTests (gmean A) a (restr (pts R) F) A with hE
  -- the estimate for one pattern
  have key : ∀ π : Pat F d R, (∏ i, DeletionBridge.norm F R π.1 i) *
      ∑ z : GroupData (restr (pts R) F) (lists F d R π.1),
        (if E (z.1.1 none) then tripleF (colF F R π.1) z else 0) ≤ 2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
        ((∏ i, DeletionBridge.norm F R π.1 i) * ∑ z : GroupData (restr (pts R) F) (lists F d R π.1),
          if (fun _ => True : SimpleGraph (Outside (pts R)) → Prop) (z.1.1 none) then tripleF (colF F R π.1) z
            else 0) := by
    intro π
    have hn : 0 ≤ ∏ i, DeletionBridge.norm F R π.1 i := prod_nonneg fun i _ => (norm_pos π.1 i).le
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hn
    simp only [ite_true]
    rcases isEmpty_or_nonempty (GroupData (restr (pts R) F) (lists F d R π.1)) with h0 | h0
    · simp
    have g1 := (abs_le.1 (h1 n1 k F d X hH R π h0)).1
    have g2 := h2 n2 k F d X hH R π h0 E
      fun H hH1 hH2 => by
        refine (uProb_mono fun A hA h5 => hA ?_).trans (h3 n3 k H (lists F d R π.1 none) (hR'.mono hge)
          ⟨hH2, fun v => ((hP π).1.deg none v).trans hge⟩)
        have h6 : gmean A.1 = meanDeg (lists F d R π.1 none) := gmean_eq A.2.1
        rw [h6]
        refine ⟨fun u v huv hF => h5.disjoint u v huv (hH1 hF), h5.rect, h5.rows,
          fun u v => le_trans ?_ (h5.fixed u v)⟩
        refine Nat.cast_le.2 (card_le_card (inter_subset_inter_left fun w hw => ?_))
        exact mem_nbh.2 (hH1 (mem_nbh.1 hw))
    have hc0 : (0 : ℝ) < Fintype.card (GroupData (restr (pts R) F) (lists F d R π.1)) := by
      exact_mod_cast Fintype.card_pos
    unfold uExp at g1 g2
    rw [div_le_iff₀ hc0] at g2
    have g3 : (1 : ℝ) / 2 * Fintype.card (GroupData (restr (pts R) F) (lists F d R π.1)) ≤
        ∑ z : GroupData (restr (pts R) F) (lists F d R π.1), tripleF (colF F R π.1) z := by
      rw [← le_div_iff₀ hc0]; linarith
    refine g2.trans ?_
    have g4 : 0 ≤ 2 * ((N' : ℝ) ^ (K + 1))⁻¹ := by positivity
    calc _ = 2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
          (1 / 2 * Fintype.card (GroupData (restr (pts R) F) (lists F d R π.1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 g4
  have hsum : (((Omega F d).filter fun P => Good F P R ∧ E (restr (pts R) (freeLeave F P))).card : ℝ) ≤
      2 * ((N' : ℝ) ^ (K + 1))⁻¹ *
        ((Omega F d).filter fun P => Good F P R ∧ (fun _ => True : SimpleGraph (Outside (pts R)) → Prop)
          (restr (pts R) (freeLeave F P))).card := by
    rw [card_deletion F d R E, card_deletion F d R fun _ => True, mul_sum]
    exact sum_le_sum fun π _ => key π
  refine hsum.trans ?_
  have h6 : (((Omega F d).filter fun P => Good F P R ∧ (fun _ => True : SimpleGraph (Outside (pts R)) → Prop)
      (restr (pts R) (freeLeave F P))).card : ℝ) ≤ (Omega F d).card := Nat.cast_le.2 (card_filter_le _ _)
  have h7 : 2 * ((N' : ℝ) ^ (K + 1))⁻¹ ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ := by
    have h8 : (Fintype.card V : ℝ) ≤ 2 * N' := by exact_mod_cast hhalf
    have h9 : (2 : ℝ) ^ (K + 1) ≤ N' := by exact_mod_cast n5
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card V : ℝ) ^ K ≤ 2 * (2 * N') ^ K := by gcongr
      _ = 2 ^ (K + 1) * (N' : ℝ) ^ K := by rw [mul_pow]; ring
      _ ≤ N' * (N' : ℝ) ^ K := by gcongr
      _ = _ := by ring
  gcongr

/-- **Proposition 7.1 for large `N`.** -/
theorem all_tests_large {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X →
      ((Omega F d).card : ℝ) - Zcount a F d ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ * (Omega F d).card := by
  classical
  obtain ⟨N₁, h1⟩ := joint_rare (a := a / 2) hκ hκ1 hc (by positivity) (K + 1)
  obtain ⟨N₂, h2⟩ := sampling hκ hκ1 hc (1 / 4) (by norm_num)
  obtain ⟨N₃, h3⟩ := failed_test_survives hκ hκ1 hc ha
  obtain ⟨N₄, hN₄, h4⟩ := range_small hκ hκ1 hc (2 * c) 6 one_pos
  refine ⟨max N₁ (max N₂ (max N₃ N₄)), ?_⟩
  intro V _ _ hN k F d X hH
  have hR := hH.range
  have hS := hH.setting
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4⟩ := hN
  obtain ⟨hck, hk1, -, hsm, -⟩ := h4 k _ n4 hR
  have hN2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN₄.trans n4
  have hNp : (0 : ℝ) < Fintype.card V := by linarith
  have hmean := abs_le.1 (abs_meanDeg_sub_le (by exact_mod_cast hNp) hS.deg)
  set Bad : Finset (Finset V) → Seq3 k V → Prop := fun P R =>
    ¬PassesTests (gmean (restr (pts R) (freeLeave F P))) (a / 2) (restr (pts R) F) (restr (pts R) (freeLeave F P))
    with hBad
  set B := (Omega F d).filter fun P => ¬PassesTests (meanDeg d) a F (freeLeave F P) with hB
  have hBc : (B.card : ℝ) = (Omega F d).card - Zcount a F d := by
    have h5 := card_filter_add_card_filter_not (s := Omega F d)
      (fun P => PassesTests (meanDeg d) a F (freeLeave F P))
    have h6 : Zcount a F d = ((Omega F d).filter fun P => PassesTests (meanDeg d) a F (freeLeave F P)).card := by
      refine congrArg card ?_
      ext P
      rw [mem_calZ, mem_filter]
    rw [← h6] at h5
    have h7 : (Zcount a F d : ℝ) + B.card = (Omega F d).card := by exact_mod_cast h5
    linarith
  rw [← hBc]
  set M : ℝ := (Fintype.card (Seq3 k V) : ℝ) with hM
  have hM0 : 0 < M := by
    have h5 : Nonempty (Seq3 k V) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [← mul_div_assoc, div_le_one hNp] at hsm
      have h6 : 6 * k ≤ Fintype.card V := by exact_mod_cast hsm
      have h7 : Fintype.card (Fin 3 × Fin k) = 3 * k := by simp
      omega
    rw [hM]; exact_mod_cast Fintype.card_pos
  -- every bad packing has many sequences
  have hlow : ∀ P ∈ B, 1 / 2 * M ≤ ((univ.filter fun R : Seq3 k V => Good F P R ∧ Bad P R).card : ℝ) := by
    intro P hP
    obtain ⟨h5, h6⟩ := mem_filter.1 hP
    have h7 := h2 n2 k F d hR hS P h5
    have hg : gmean (freeLeave F P) = meanDeg d := gmean_eq (card_nbh_free h5)
    have h8 := h3 n3 k F (freeLeave F P) hR (fun v => by
      rw [card_nbh_free h5]
      linarith [(abs_le.1 (hS.deg v)).2]) (by rw [hg]; linarith [hmean.1]) (fun u v h => h.2) (by rwa [hg])
      (fun R => ¬Bad P R) fun R h => not_not.1 h
    have h9 : Fintype.card (Seq3 k V) ≤
        (univ.filter fun R : Seq3 k V => Good F P R ∧ Bad P R).card +
        (univ.filter fun R : Seq3 k V => ¬Bad P R).card + (univ.filter fun R : Seq3 k V => ¬Good F P R).card := by
      rw [← card_univ]
      refine (card_le_card fun R _ => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h10 : M ≤ ((univ.filter fun R : Seq3 k V => Good F P R ∧ Bad P R).card : ℝ) +
        ((univ.filter fun R : Seq3 k V => ¬Bad P R).card : ℝ) +
        ((univ.filter fun R : Seq3 k V => ¬Good F P R).card : ℝ) := by
      rw [hM]; exact_mod_cast h9
    linarith
  -- double counting
  have hdc : ∑ P ∈ B, ((univ.filter fun R : Seq3 k V => Good F P R ∧ Bad P R).card : ℝ) ≤
      ∑ R : Seq3 k V, (((Omega F d).filter fun P => Good F P R ∧ Bad P R).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [sum_comm]
    refine sum_le_sum fun R _ => ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hup : ∑ R : Seq3 k V, (((Omega F d).filter fun P => Good F P R ∧ Bad P R).card : ℝ) ≤
      M * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (Omega F d).card) := by
    refine (sum_le_sum fun R _ => (le_of_eq (by congr!)).trans
      (h1 n1 k F d X hH R)).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h5 : (B.card : ℝ) * (1 / 2 * M) ≤ M * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (Omega F d).card) := by
    refine le_trans (le_trans (le_of_eq ?_) (sum_le_sum hlow)) (hdc.trans hup)
    rw [sum_const, nsmul_eq_mul]
  have h6 : (B.card : ℝ) ≤ 2 * (((Fintype.card V : ℝ) ^ (K + 1))⁻¹ * (Omega F d).card) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 / 2 * M by positivity)
    linarith
  refine h6.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one hNp]; exact hN2

/-- **Proposition 7.1.** Let `0 < κ < 1/100` and `k ≍ N^κ`, let `F` be any graph of maximum degree `O(k)`, and let
`d_v = k + O(1)` be constant outside `O(k²)` points. For every fixed `a > 0` and every `K` there is `C` with
`0 ≤ |Ω(F, d)| - Z_a(F, d) ≤ C N^{-K} |Ω(F, d)|`, uniformly in `F` and `d`. -/
theorem all_tests {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X →
      0 ≤ ((Omega F d).card : ℝ) - Zcount a F d ∧
      ((Omega F d).card : ℝ) - Zcount a F d ≤ C / (Fintype.card V : ℝ) ^ K * (Omega F d).card := by
  obtain ⟨N₀, h⟩ := all_tests_large hκ hκ1 hc ha K
  refine ⟨(N₀ : ℝ) ^ K + 1, by positivity, fun {V} _ _ hN k F d X hH => ?_⟩
  refine ⟨sub_nonneg.2 (Nat.cast_le.2 (Zcount_le a F d)), ?_⟩
  refine negligible_all (by exact_mod_cast hN) (Nat.cast_nonneg _)
    (sub_le_self _ (Nat.cast_nonneg _)) fun h1 => ?_
  exact h (by exact_mod_cast h1) k F d X hH

/-- **Proposition 7.1 for the exceptional set:** if `Ω(F, d) ≠ ∅`, then
`|Ω(F, d) \ 𝒵_a(F, d)| / |Ω(F, d)| ≤ C N^{-K}`. -/
theorem all_tests_ratio {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 0 < Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → (Omega F d).Nonempty →
      ((Omega F d \ calZ a F d).card : ℝ) / (Omega F d).card ≤ C / (Fintype.card V : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := all_tests hκ hκ1 hc ha K
  refine ⟨C, hC, fun {V} _ _ hN k F d X hH hne => ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast hne.card_pos : (0 : ℝ) < (Omega F d).card),
    card_sdiff_of_subset (calZ_subset a F d), Nat.cast_sub (card_le_card (calZ_subset a F d))]
  exact (h hN k F d X hH).2

/-- For large `N`, if `Ω(F, d) ≠ ∅`, then some packing passes the tests. -/
theorem all_tests_pos {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → (Omega F d).Nonempty →
      0 < Zcount a F d := by
  obtain ⟨N₀, h⟩ := all_tests_large hκ hκ1 hc ha 1
  refine ⟨max N₀ 2, fun {V} _ _ hN k F d X hH hne => ?_⟩
  simp only [max_le_iff] at hN
  have h1 := h hN.1 k F d X hH
  have h2 : (0 : ℝ) < (Omega F d).card := by exact_mod_cast hne.card_pos
  have h3 : ((Fintype.card V : ℝ) ^ 1)⁻¹ ≤ 1 / 2 := by
    rw [pow_one, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hN.2)
  have h4 := mul_le_mul_of_nonneg_right h3 h2.le
  have h5 : (0 : ℝ) < Zcount a F d := by linarith
  exact_mod_cast h5

end TdHost.AllTests

end
