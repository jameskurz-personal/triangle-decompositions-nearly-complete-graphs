module

public import TdHost.PalomarDefs
public import TdHost.Main

/-!
# The Palomar solution for *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The ten theorems of `TdHostChallenge`, with the same names and the same statements, proved by the library `TdHost`. The
definitions are those of `TdHost.PalomarDefs`, a copy of the definitions of `TdHostChallenge`. This file does not import
`TdHostChallenge`; `scripts/KernelComparator.lean` compares the two on the kernel terms.
-/

@[expose] public section

namespace PalomarTdHost

open Filter Topology

/-! ### The ten statements -/

/-- **Theorem 1.1 (i).** Let `0 ≤ α < 1/300`. Uniformly over all divisible graphs `F` on `n` points with
`Δ(F) ≤ n^α`, the number of triangle decompositions of `K_n \ F` is `(1 + o(1)) 𝒜(F) e^{-t₃(F) / n}`. -/
theorem main_thm_1_1_i (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n :=
  TdHost.Main.main_thm_1_1_i α hα₀ hα

/-- **Theorem 1.1 (ii).** Let `0 ≤ α < 1/200` and `C ≥ 0`. The same formula holds uniformly over all divisible graphs
`F` on `n` points with `Δ(F) ≤ n^α` and `max a_v - min a_v ≤ C`. -/
theorem main_thm_1_1_ii (α C : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 200) (hC : 0 ≤ C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        (maxDeg F : ℝ) - minDeg F ≤ C →
          |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n :=
  TdHost.Main.main_thm_1_1_ii α C hα₀ hα hC

/-- **Corollary 1.2.** Let `α < 1/200`. Uniformly over all `f ≤ n^α` with (1.5) and all `f`-regular graphs `F` on `n`
points, the number of triangle decompositions of `K_n \ F` is `(1 + o(1)) 𝒜(n, f) e^{-t₃(F) / n}`. -/
theorem cor_1_2_regular (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n f : ℕ, (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ F : regGraphs n f,
        |(tdCount (forbComplement F.1) : ℝ) / (calAReg n f * Real.exp (-(t3 F.1 : ℝ) / n)) - 1| ≤ ε n :=
  TdHost.Main.cor_1_2_regular α hα

/-- **Theorem 1.3 (a).** Uniformly for `1 ≤ f ≤ n^{1/3 - ε}` with (1.5), the mean of `TD(K_n \ F)` over the
`f`-regular graphs `F` is `(1 + o(1)) 𝒜(n, f)`. -/
theorem thm_1_3_a_mean (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → DivRegular n f →
        |meanTd n f / calAReg n f - 1| ≤ δ n :=
  TdHost.Main.thm_1_3_a_mean ε hε

/-- **Theorem 1.3 (b).** Uniformly for `n^{κ₀} ≤ f ≤ n^{1/3 - ε}` with (1.5), and with `I = (n (n - 1) - n f) / 6`,
`𝒜(n, f) = (1 + o(1)) a_I(n) 2^{n - 1} (n f)!! n^{-n f} e^{f (f + 1) / 4}`. -/
theorem thm_1_3_b_compare (ε κ₀ : ℝ) (hε : 0 < ε) (hκ₀ : 0 < κ₀) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, (n : ℝ) ^ κ₀ ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → DivRegular n f →
        |calAReg n f / averageTerm n f - 1| ≤ δ n :=
  TdHost.Main.thm_1_3_b_compare ε κ₀ hε hκ₀

/-- **Theorem 1.3 (c).** Let `α < 1/200`. For large `n`, for all `1 ≤ f ≤ n^α` with (1.5) and every `η > 0`, the
inequality `t₃(F) ≤ η n` holds for all but a proportion of at most `(4/3) f³ / (n η)` of the `f`-regular graphs. If
`η_n → 0`, then uniformly all `f`-regular graphs `F` with `t₃(F) ≤ η_n n` satisfy
`TD(K_n \ F) = (1 + o(1)) 𝒜(n, f)`. -/
theorem thm_1_3_c_typical (α : ℝ) (hα : α < 1 / 200) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ η : ℝ, 0 < η →
      (Nat.card {F : regGraphs n f // ¬(t3 F.1 : ℝ) ≤ η * n} : ℝ) ≤
        4 / 3 * (f : ℝ) ^ 3 / (n * η) * Fintype.card (regGraphs n f)) ∧
    ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → DivRegular n f → ∀ F : regGraphs n f,
          (t3 F.1 : ℝ) ≤ η n * n → |(tdCount (forbComplement F.1) : ℝ) / calAReg n f - 1| ≤ δ n :=
  TdHost.Main.thm_1_3_c_typical α hα

/-- **Corollary 1.4.** Let `α < 1/300`. Uniformly over all `n ≡ 1, 3 (mod 6)` and all partial systems `Q` on `n`
points with `r_v ≤ n^α / 2` for every `v`, a uniformly random Steiner triple system `𝐒` contains `Q` with the
probability `(1 + o(1)) n^{-b} exp((1/n) ∑_v r_v² - 3 b² / n² - t₃(Q) / n)`. -/
theorem cor_1_4_partial (α : ℝ) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Admissible n → ∀ Q : Finset (Finset (Fin n)), IsPartialSTS Q →
        (∀ v, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
          |containProb Q / partialTerm Q - 1| ≤ ε n :=
  TdHost.Main.cor_1_4_partial α hα

/-- **Corollary 1.4, special case.** If in addition `b · max_v r_v = o(n)`, then `ℙ(Q ⊆ 𝐒) = (1 + o(1)) n^{-b}`. The
hypothesis is stated as `b r_v ≤ η_n n` for all `v`, where `η_n → 0`. -/
theorem cor_1_4_partial_o1 (α : ℝ) (hα : α < 1 / 300) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Admissible n → ∀ Q : Finset (Finset (Fin n)), IsPartialSTS Q →
        (∀ v, (repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
        (∀ v, (Q.card : ℝ) * repCount Q v ≤ η n * n) →
          |containProb Q / ((n : ℝ) ^ Q.card)⁻¹ - 1| ≤ ε n :=
  TdHost.Main.cor_1_4_partial_o1 α hα η hη

/-- **Corollary 1.5.** As `n → ∞` with `n ≡ 3 (mod 6)`, the mean number of parallel classes in a uniformly random
Steiner triple system on `n` points is `(1 + o(1)) √3 e^{1/3} (n / (2 e²))^{n / 3}`. -/
theorem cor_1_5_parallel :
    Tendsto (fun n : ℕ => meanParallelClasses n / parallelTerm n) (atTop ⊓ 𝓟 {n | n % 6 = 3}) (𝓝 1) :=
  TdHost.Main.cor_1_5_parallel

/-- **Corollary 1.6.** Let `α < 1/200`. Uniformly over all `n` and all divisors `g` of `n` with `1 ≤ g ≤ n^α`,
`n ≡ g (mod 2)` and `6 ∣ n (n - g)`, the number of `3`-GDDs of type `g^{n / g}` with given groups is
`(1 + o(1)) √(3/2) exp(19/72 + (g - 1)/6) (n / e²)^{n (n - 1) / 6} e^{c n} n^{-n (g - 1) / 6}`. The groups are the
fibres of a map `grp` onto `n / g` labels, each of size `g`. -/
theorem cor_1_6_gdd (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n g : ℕ, 1 ≤ g → (g : ℝ) ≤ (n : ℝ) ^ α → g ∣ n → n % 2 = g % 2 → 6 ∣ n * (n - g) →
        ∀ grp : Fin n → Fin (n / g), (∀ i, (Finset.univ.filter fun v => grp v = i).card = g) →
          |(gddCount grp : ℝ) / gddTerm n g - 1| ≤ ε n :=
  TdHost.Main.cor_1_6_gdd α hα

end PalomarTdHost

end
