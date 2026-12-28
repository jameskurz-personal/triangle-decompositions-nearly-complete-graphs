module

public import TdHost.AllTests.Base

/-!
# Lemma 7.2. Moments of the number of packings that pass the tests

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

`restricted_moments`: for tuples `(G_1, …, G_q)` of disjoint graphs with degrees `k + O(1)` that avoid `F`, the number
`𝖹 = Z_1(G_1 + ⋯ + G_q + F, d)` is positive everywhere if it is not identically zero, and
`𝔼 (𝖹 / 𝔼 𝖹)^s = 1 + O(k³ / N)` for `s = 2, 4, 8`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.AllTests

open Finset StsV4 StsV4.Local StsV4.Local.Prescription
open StsV4.Host (Range Setting uniConst le_uniConst forb_uni uni_switch)

/-- The union of `q ≤ Q` graphs with degrees `k + O(1)` and `F` is in the setting of Section 7. -/
lemma setting_uni {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {F : SimpleGraph V}
    {D : ι → V → ℕ} {d : V → ℕ} {c : ℝ} (hc : 1 ≤ c) {Q k : ℕ} (hQ : Fintype.card ι ≤ Q) (hk : 1 ≤ k)
    (hF : ∀ v, (forbDeg F v : ℝ) ≤ c * k) (hD : ∀ i v, |(D i v : ℝ) - k| ≤ c) (hd : ∀ v, |(d v : ℝ) - k| ≤ c)
    {x : ι → SimpleGraph V} (hx : Gap.IsTuple F D x) : Setting (uniConst c Q) k (Gap.uni F x) d :=
  ⟨forb_uni hc hQ hk hF hD hx, fun v => (hd v).trans (le_uniConst hc Q)⟩

/-- The relative Lipschitz bound (2.5) for `𝖹`: the effect of one switching of one of the graphs. -/
theorem restricted_lipschitz {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (Q : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      ∀ x y : Inputs.GraphTuple F D, Inputs.Switching F x.1 y.1 →
        |(Zcount 1 (Gap.uni F y.1) d : ℝ) - Zcount 1 (Gap.uni F x.1) d| ≤
          C * (k / Fintype.card V) * (Zcount 1 (Gap.uni F x.1) d + Zcount 1 (Gap.uni F y.1) d) := by
  have hc' := le_uniConst hc Q
  obtain ⟨C, N₁, hC, h⟩ := switch_counts hκ hκ1 (hc.trans hc')
  obtain ⟨N₂, -, h2⟩ := range_small hκ hκ1 hc 1 1 one_pos
  refine ⟨C, max N₁ N₂, hC, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd x y hxy
  obtain ⟨-, h4, -, -, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  obtain ⟨i, p, q, r, s, hsw, hy⟩ := hxy
  obtain ⟨hL, he⟩ := uni_switch x.2 hsw
  have g1 := h ((le_max_left _ _).trans hN) k (Gap.uni F x.1) d p q r s (hR.mono hc')
    (setting_uni hc hQ h4 hF hD hd x.2) hL
  rw [← he, ← hy] at g1
  rw [add_comm (Zcount 1 (Gap.uni F x.1) d : ℝ)]
  exact g1

/-- **Lemma 7.2.** Let `0 < κ < 1/100` and `k ≍ N^κ`. Consider at most `Q` disjoint graphs with prescribed degrees
`k + O(1)` that avoid a graph `F` of maximum degree `O(k)`, under the uniform law, and let
`𝖹 = Z_1(G_1 + ⋯ + G_q + F, d)` for a list `d_v = k + O(1)`. If `𝖹` is not identically zero, then it is positive
everywhere, and `|𝔼 (𝖹 / 𝔼 𝖹)^s - 1| ≤ C k³ / N` for `s = 2, 4, 8`. -/
theorem restricted_moments {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (Q : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      (∃ x : Inputs.GraphTuple F D, Zcount 1 (Gap.uni F x.1) d ≠ 0) →
      let ψ := fun x : Inputs.GraphTuple F D => (Zcount 1 (Gap.uni F x.1) d : ℝ)
      (∀ x, 0 < ψ x) ∧ ∀ s ∈ ({2, 4, 8} : Finset ℕ),
        |Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) - 1| ≤ C * ((k : ℝ) ^ 3 / Fintype.card V) := by
  obtain ⟨C, N₁, hC, h⟩ := restricted_lipschitz hκ hκ1 hc Q
  set A := ⌈c⌉₊ with hA
  have hAc : c ≤ (A : ℝ) := Nat.le_ceil c
  obtain ⟨K, k₀, hK, hm⟩ := Inputs.switching_moments Q A A hC
  obtain ⟨N₂, -, h2⟩ := range_small hκ hκ1 hc k₀ 1 one_pos
  refine ⟨K, max N₁ N₂, hK.le, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd ⟨x₀, hx₀⟩ ψ
  obtain ⟨h3, -, h5, -, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  refine hm k (by exact_mod_cast h3) (Fs := F) (d := D) hQ
    ((Nat.le_mul_of_pos_left _ (by norm_num)).trans h5) (fun i v => ?_) (fun v => ?_) ψ
    (fun x => Nat.cast_nonneg _) ⟨x₀, Nat.cast_ne_zero.2 hx₀⟩ fun x y hxy =>
      h ((le_max_left _ _).trans hN) hQ k F D d hR hF hD hd x y hxy
  · obtain ⟨a1, a2⟩ := abs_le.1 (hD i v)
    constructor
    · have : (k : ℝ) ≤ D i v + A := by linarith
      exact_mod_cast this
    · have : (D i v : ℝ) ≤ k + A := by linarith
      exact_mod_cast this
  · have : (forbDeg F v : ℝ) ≤ A * k := (hF v).trans (by gcongr)
    exact_mod_cast this

/-- **Lemma 7.2 with `1 + o(1)`**, as moments that are not normalized: `(𝔼 𝖹)^s ≤ 𝔼 𝖹^s ≤ (1 + ε) (𝔼 𝖹)^s`. -/
theorem restricted_moments_small {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (Q : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ Q →
      ∀ (k : ℕ) (F : SimpleGraph V) (D : ι → V → ℕ) (d : V → ℕ), Range κ c k (Fintype.card V) →
      (∀ v, (forbDeg F v : ℝ) ≤ c * k) → (∀ i v, |(D i v : ℝ) - k| ≤ c) → (∀ v, |(d v : ℝ) - k| ≤ c) →
      (∃ x : Gap.Tuple F D, Zcount 1 (Gap.uni F x.1) d ≠ 0) →
      Gap.MomentBounds (fun x : Gap.Tuple F D => (Zcount 1 (Gap.uni F x.1) d : ℝ)) ε := by
  obtain ⟨C, N₁, -, h⟩ := restricted_moments hκ hκ1 hc Q
  obtain ⟨N₂, -, h2⟩ := range_small hκ hκ1 hc 1 C hε
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ _ hN ι _ _ hQ k F D d hR hF hD hd hne
  obtain ⟨-, -, -, -, h5⟩ := h2 k _ ((le_max_right _ _).trans hN) hR
  obtain ⟨g1, g2⟩ := h ((le_max_left _ _).trans hN) hQ k F D d hR hF hD hd hne
  set ψ := fun x : Gap.Tuple F D => (Zcount 1 (Gap.uni F x.1) d : ℝ) with hψ
  have : Nonempty (Gap.Tuple F D) := ⟨hne.choose⟩
  have hpos : 0 < Gap.mean ψ := by
    have hc0 : (0 : ℝ) < Fintype.card (Gap.Tuple F D) := by exact_mod_cast Fintype.card_pos
    exact div_pos (sum_pos (fun x _ => g1 x) univ_nonempty) hc0
  refine ⟨g1, hpos, fun s hs => ?_⟩
  have e : Gap.mean (fun x => (ψ x / Gap.mean ψ) ^ s) = Gap.mean (fun x => ψ x ^ s) / Gap.mean ψ ^ s := by
    rw [div_eq_inv_mul, ← Gap.mean_const_mul]
    congr 1
    funext x
    rw [div_pow, div_eq_inv_mul]
  have g3 := (abs_le.1 (g2 s hs)).2
  rw [e] at g3
  constructor
  · have h6 := (convexOn_pow s).map_sum_le (t := (univ : Finset (Gap.Tuple F D)))
      (w := fun _ => (Fintype.card (Gap.Tuple F D) : ℝ)⁻¹) (p := ψ) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)])
      fun x _ => (g1 x).le
    simp only [smul_eq_mul, inv_mul_eq_div, ← sum_div] at h6
    exact h6
  · rw [sub_le_iff_le_add, div_le_iff₀ (pow_pos hpos _)] at g3
    refine g3.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hpos _).le)
    linarith

/-! ### Sections 3.2 and 3.4 in the range of Section 7 -/

/-- **Lemma 3.2 in the range of Section 7.** -/
theorem smoothing_small {κ c a a' : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (haa : a ≤ a')
    (K : ℕ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      (Zcount a' F d : ℝ) - Zcount a F d ≤ ((Fintype.card V : ℝ) ^ K)⁻¹ * Zcount a' F d := by
  obtain ⟨N₁, h1⟩ := setting_window hκ hκ1 hc
  obtain ⟨C, hC, h2⟩ := TdHost.smoothing (half_pos hκ) (4 * c) ha haa (K + 1)
  refine ⟨max N₁ (max 1 ⌈C⌉₊), fun {V} _ _ hN k F d hR hS => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast n2
  have hCN : C ≤ Fintype.card V := (Nat.le_ceil C).trans (Nat.cast_le.2 n3)
  refine (h2 F d (window_regime n2 (h1 k F d n1 hR hS).1)).2.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity), pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact hCN

/-- **Lemma 3.4 in the range of Section 7.** -/
theorem random_graph_small {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), Range κ c k (Fintype.card V) → Setting c k F d →
      Prob.Finite.uProb (fun G : StsV4.Host.GraphState F d => ¬PassesTests (meanDeg d) a F G.1) ≤
        ((Fintype.card V : ℝ) ^ K)⁻¹ := by
  obtain ⟨C, hC, h2⟩ := TdHost.random_graph hκ (by linarith) hc ha (K + 1)
  refine ⟨max 1 ⌈C⌉₊, fun {V} _ _ hN k F d hR hS => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n2, n3⟩ := hN
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast n2
  have hCN : C ≤ Fintype.card V := (Nat.le_ceil C).trans (Nat.cast_le.2 n3)
  refine (h2 (k : ℝ) F d n2 ⟨hR.lo, hR.hi, hS.forb, hS.deg⟩).trans ?_
  rw [div_le_iff₀ (by positivity), pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact hCN

/-- Two lists that are close to the same `k` have comparable scales. -/
lemma scale_ratio {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : x ≤ 2 * y) :
    x ^ p ≤ 2 * y ^ p := by
  calc x ^ p ≤ (2 * y) ^ p := Real.rpow_le_rpow hx h hp
    _ = (2 : ℝ) ^ p * y ^ p := Real.mul_rpow (by norm_num) hy
    _ ≤ (2 : ℝ) ^ (1 : ℝ) * y ^ p := by
        gcongr
        norm_num
    _ = _ := by rw [Real.rpow_one]

end TdHost.AllTests
end
end
