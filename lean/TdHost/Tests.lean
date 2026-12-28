module

public import TdHost.Tests.RandomGraph
public import TdHost.Tests.EmptyHost

/-!
# Tests for the free pairs

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*. The scale is the real mean
degree `h = D / N` (`StsV4.Local.meanDeg d`), and `F` is an arbitrary graph.

| Paper | Here |
| :-- | :-- |
| (3.1) | `Regime`; `WideRegime` allows `\|d_v - h\| ≤ C₀ h^{7/10}` |
| (3.3) | `norm_of_tests` |
| Lemma 3.1 | `chain_count`, `chain_count_paper`, `chain_count_wide`; `rooted_cycles_le`, `cycles_through_link`, `cycles_through_step` |
| Lemma 3.2 | `smoothing`, `smoothing_sdiff`, `smoothing_ratio`, `smoothing_pos`, `smoothing_wide` |
| Lemma 3.3 | `empty_strong_tests`, `empty_tests`, `empty_tests_ratio` |
| Lemma 3.4 | `random_graph`, `random_graph_family`, `random_graph_wide`, `random_graph_delta` |

The constants depend only on the parameters that are quantified before them, so they are uniform in `V`, `F` and `d`.
"Negligible" means at most `C N^{-K}` for every `K`, with `C` depending on `K`.
-/

@[expose] public section

namespace TdHost

open Finset StsV4 StsV4.Host StsV4.Local StsV4.Local.Prescription

/-! ### The assumptions -/

section Regime

variable {V : Type} [Fintype V]

/-- **The assumptions (3.1)** on `F` and `d`, with `h = D / N`. -/
structure Regime (κ₀ C₀ : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Prop where
  card_pos : 0 < Fintype.card V
  lo : (Fintype.card V : ℝ) ^ κ₀ ≤ meanDeg d
  hi : meanDeg d ≤ (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)
  forb : ∀ v, (forbDeg F v : ℝ) ≤ C₀ * meanDeg d
  dev : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C₀ * √(meanDeg d * Real.log (Fintype.card V))

/-- The assumptions (3.1) with the weaker bound `|d_v - h| ≤ C₀ h^{7/10}` for the degrees. -/
structure WideRegime (κ₀ C₀ : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Prop where
  card_pos : 0 < Fintype.card V
  lo : (Fintype.card V : ℝ) ^ κ₀ ≤ meanDeg d
  hi : meanDeg d ≤ (Fintype.card V : ℝ) ^ (1 / 3 : ℝ)
  forb : ∀ v, (forbDeg F v : ℝ) ≤ C₀ * meanDeg d
  dev : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C₀ * meanDeg d ^ (7 / 10 : ℝ)

/-- The constant of `Regime.wide`. -/
noncomputable def wideConst (κ₀ C₀ : ℝ) : ℝ := max C₀ 0 * (1 + √(1 / (2 / 5 * κ₀)))

/-- `(h log N)^{1/2} = O(h^{7/10})`. -/
lemma Regime.wide {κ₀ C₀ : ℝ} (hκ : 0 < κ₀) {F : SimpleGraph V} {d : V → ℕ} (H : Regime κ₀ C₀ F d) :
    WideRegime κ₀ (wideConst κ₀ C₀) F d := by
  have hN : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast H.card_pos
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  set h := meanDeg d with hh
  have h1 : 1 ≤ h := (Real.one_le_rpow hN hκ.le).trans H.lo
  have h0 : 0 < h := by linarith
  set s := √(1 / (2 / 5 * κ₀)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hm : 0 ≤ max C₀ 0 := le_max_right _ _
  have hC : C₀ ≤ wideConst κ₀ C₀ := by
    refine (le_max_left C₀ 0).trans ?_
    unfold wideConst
    exact le_mul_of_one_le_right hm (by linarith)
  refine ⟨H.card_pos, H.lo, H.hi, fun v => (H.forb v).trans (mul_le_mul_of_nonneg_right hC h0.le), fun v => ?_⟩
  have h2 : Real.log (Fintype.card V) ≤ h ^ (2 / 5 : ℝ) * (1 / (2 / 5 * κ₀)) := by
    refine (Real.log_le_rpow_div hN0.le (by positivity : 0 < 2 / 5 * κ₀)).trans ?_
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [mul_comm (2 / 5 : ℝ) κ₀, Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow (by positivity) H.lo (by norm_num)
  have h3 : √(h * Real.log (Fintype.card V)) ≤ h ^ (7 / 10 : ℝ) * s := by
    have h4 : (h ^ (7 / 10 : ℝ)) ^ 2 = h * h ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      nth_rw 2 [← Real.rpow_one h]
      rw [← Real.rpow_add h0]; norm_num
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, h4, hs, Real.sq_sqrt (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 h0.le
  calc _ ≤ C₀ * √(h * Real.log (Fintype.card V)) := H.dev v
    _ ≤ max C₀ 0 * (h ^ (7 / 10 : ℝ) * s) :=
        mul_le_mul (le_max_left _ _) h3 (Real.sqrt_nonneg _) hm
    _ ≤ _ := by
        unfold wideConst
        have : 0 ≤ max C₀ 0 * h ^ (7 / 10 : ℝ) := by positivity
        linarith

/-- For large `N` the scale `t = h^{1/20}` is as large as we like. -/
theorem WideRegime.scale {κ₀ : ℝ} (hκ : 0 < κ₀) (C₀ T : ℝ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V]
    {F : SimpleGraph V} {d : V → ℕ}, N₀ ≤ Fintype.card V → WideRegime κ₀ C₀ F d →
      TdScaled.Scale (expo κ₀) (meanDeg d ^ (1 / 20 : ℝ)) (meanDeg d) (Fintype.card V) ∧
        T ≤ meanDeg d ^ (1 / 20 : ℝ) ∧
        TdScaled.Setting (max C₀ 1) (meanDeg d ^ (1 / 20 : ℝ)) (meanDeg d) F d := by
  set T' := max T 1 with hT'
  have hT1 : 1 ≤ T' := le_max_right _ _
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ κ₀) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (htend.eventually_ge_atTop (T' ^ 20))
  refine ⟨N₀, fun {V} _ {F d} hN H => ?_⟩
  have hT := (hN₀ _ hN).trans H.lo
  set h := meanDeg d with hh
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast H.card_pos
  have h1 : 1 ≤ h := (one_le_pow₀ hT1).trans hT
  have h0 : 0 < h := by linarith
  set t := h ^ (1 / 20 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos h0 _
  have hth : t ^ 20 = h := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hTt : T' ≤ t := by
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) ht0.le ?_
    rw [hth]; exact hT
  have hs : TdScaled.Scale (expo κ₀) t h (Fintype.card V) := by
    refine ⟨hT1.trans hTt, hth, ?_, ?_⟩
    · calc t ^ 60 = h ^ 3 := by rw [← hth, ← pow_mul]
        _ ≤ ((Fintype.card V : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by gcongr; exact H.hi
        _ = Fintype.card V := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    · calc (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) ^ κ₀) ^ (1 / κ₀) := by
            rw [← Real.rpow_mul hN0.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
        _ ≤ h ^ (1 / κ₀) := Real.rpow_le_rpow (by positivity) H.lo (by positivity)
        _ ≤ h ^ ((expo κ₀ : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le h1 (le_trans ?_ (Nat.le_ceil _))
            gcongr; norm_num
        _ = t ^ (20 * expo κ₀) := by rw [Real.rpow_natCast, pow_mul, hth]
  refine ⟨hs, (le_max_left _ _).trans hTt, fun v => ?_, fun v => ?_⟩
  · exact (H.forb v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  · refine (H.dev v).trans ?_
    rw [hs.rpow_row]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Regime

/-! ### The tests -/

section Tests

variable {V : Type} [Fintype V] [DecidableEq V]

lemma passesTests_iff {h a : ℝ} {F A : SimpleGraph V} (hA : ∀ u v, A.Adj u v → ¬F.Adj u v) :
    PassesTests h a F A ↔ TdScaled.Tests h a (nbh F) A :=
  ⟨fun H => ⟨H.rect, H.rows, H.fixed⟩, fun H => ⟨hA, H.rect, H.rows, H.fixed⟩⟩

lemma passesTests_free {h a : ℝ} {F : SimpleGraph V} {P : Finset (Finset V)} :
    PassesTests h a F (freeLeave F P) ↔ TdScaled.Tests h a (nbh F) (freeLeave F P) :=
  passesTests_iff fun _ _ h => h.2

lemma calZ_eq_good (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : calZ a F d = TdScaled.good (meanDeg d) a F d := by
  classical
  ext P
  rw [mem_calZ, TdScaled.good, mem_filter]
  exact and_congr_right fun _ => passesTests_free

open scoped Matrix.Norms.L2Operator in
/-- **The operator norm on the tests, (3.3):** `‖A - (h/N) J‖ ≤ 8 a h^{9/10} log (2N)`. -/
theorem norm_of_tests {h a : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {F A : SimpleGraph V} (H : PassesTests h a F A) :
    ‖(Matrix.of fun u v => adj A u v - h / Fintype.card V : Matrix V V ℝ)‖ ≤
      8 * (a * h ^ (9 / 10 : ℝ)) * Real.log (2 * Fintype.card V) := by
  refine Inputs.norm_of_rectangles _ (by positivity) fun S T => ?_
  have h1 := H.rect S T
  simp only [Matrix.of_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have e : (S.card : ℝ) * (T.card * (h / Fintype.card V)) = h / Fintype.card V * (S.card * T.card) := by ring
  rw [e]; exact h1

end Tests

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1** for degrees `d_v = h + O(h^{7/10})`. -/
theorem chain_count_wide {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (B : ℕ) {m : ℕ}
    (hm : minLinks (expo κ₀) ≤ m) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V → WideRegime κ₀ C₀ F d → ∀ P ∈ calZ a F d,
      ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ B → ∀ u v, u ≠ x → v ≠ x →
        |((openChains F P m X x u v).card : ℝ) - meanDeg d ^ (m + 1) / Fintype.card V| ≤
          C * meanDeg d ^ (-(3 / 10) : ℝ) * (meanDeg d ^ (m + 1) / Fintype.card V) := by
  have hc : 1 ≤ max C₀ 1 := le_max_right _ _
  obtain ⟨T, -, h⟩ := TdScaled.chain_count_scale (R := expo κ₀) (B := B) hc ha hm
  obtain ⟨N₀, hN₀⟩ := WideRegime.scale hκ C₀ T
  refine ⟨chainErr a (max C₀ 1) B m, N₀, chainErr_nonneg hc ha B m, ?_⟩
  intro V _ _ F d hN H P hP x X hx hX u v hu hv
  obtain ⟨hs, hTt, hS⟩ := hN₀ hN H
  obtain ⟨hP1, hP2⟩ := mem_calZ.1 hP
  have h6 : meanDeg d ^ (-(3 / 10) : ℝ) = ((meanDeg d ^ (1 / 20 : ℝ)) ^ 6)⁻¹ := by
    rw [Real.rpow_neg hs.k_pos.le, ← hs.rpow 6]; norm_num
  rw [h6, ← div_eq_mul_inv, card_openChains]
  exact h hs hTt hS hP1 (passesTests_free.1 hP2) hx hX u v hu hv

/-- **Lemma 3.1.** Assume (3.1), and let `P ∈ 𝒵_a(F, d)`. The number of open chains with `m` links and `m + 1` free
steps, at a root `x` with given ends `u, v`, whose interior points avoid a set `X` of at most `B` points that contains
the root, is `(1 + O(h^{-3/10})) h^{m+1} / N`, for every fixed `m ≥ minLinks ⌈2/κ₀⌉`. -/
theorem chain_count {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (B : ℕ) {m : ℕ} (hm : minLinks (expo κ₀) ≤ m) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ),
      N₀ ≤ Fintype.card V → Regime κ₀ C₀ F d → ∀ P ∈ calZ a F d,
      ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ B → ∀ u v, u ≠ x → v ≠ x →
        |((openChains F P m X x u v).card : ℝ) - meanDeg d ^ (m + 1) / Fintype.card V| ≤
          C * meanDeg d ^ (-(3 / 10) : ℝ) * (meanDeg d ^ (m + 1) / Fintype.card V) := by
  obtain ⟨C, N₀, hC, h⟩ := chain_count_wide hκ (wideConst κ₀ C₀) ha B hm
  exact ⟨C, N₀, hC, fun F d hN H => h F d hN (H.wide hκ)⟩

/-- The number `j = ⌈1000/κ₀⌉ + 100` of (3.4). -/
noncomputable def chainLength (κ₀ : ℝ) : ℕ := ⌈1000 / κ₀⌉₊ + 100

/-- **Lemma 3.1 for the lengths of the paper:** `ℓ ∈ {j - 1, j}` free steps and `ℓ - 1` links. -/
theorem chain_count_paper {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (B : ℕ) {l : ℕ}
    (hl : l = chainLength κ₀ - 1 ∨ l = chainLength κ₀) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ),
      N₀ ≤ Fintype.card V → Regime κ₀ C₀ F d → ∀ P ∈ calZ a F d,
      ∀ (x : V) (X : Finset V), x ∈ X → X.card ≤ B → ∀ u v, u ≠ x → v ≠ x →
        |((openChains F P (l - 1) X x u v).card : ℝ) - meanDeg d ^ l / Fintype.card V| ≤
          C * meanDeg d ^ (-(3 / 10) : ℝ) * (meanDeg d ^ l / Fintype.card V) := by
  have h1 := minLinks_le_paper hκ
  have h2 : l - 1 + 1 = l := by unfold chainLength at hl; omega
  have h3 := chain_count hκ C₀ ha B (m := l - 1) (by unfold chainLength at hl; omega)
  rwa [h2] at h3

/-- The total number of rooted cycles with `m + 1` links is at most `2 N h^{m+1}`. -/
theorem rooted_cycles_le {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) {m : ℕ}
    (hm : minLinks (expo κ₀) ≤ m) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
      (d : V → ℕ), N₀ ≤ Fintype.card V → WideRegime κ₀ C₀ F d → ∀ P : HostState F d, P.1 ∈ calZ a F d →
        ((cycleMoves F d m).count P : ℝ) ≤ 2 * Fintype.card V * meanDeg d ^ (m + 1) := by
  have hc : 1 ≤ max C₀ 1 := le_max_right _ _
  obtain ⟨T, -, h⟩ := TdScaled.chain_count_scale (R := expo κ₀) (B := 5) hc ha hm
  obtain ⟨N₀, hN₀⟩ := WideRegime.scale hκ C₀ (max T (chainErr a (max C₀ 1) 5 m))
  refine ⟨N₀, fun {V} _ _ F d hN H P hP => ?_⟩
  obtain ⟨hs, hTt, hS⟩ := hN₀ hN H
  have ht6 : meanDeg d ^ (1 / 20 : ℝ) ≤ (meanDeg d ^ (1 / 20 : ℝ)) ^ 6 := le_self_pow₀ hs.one_le (by norm_num)
  refine TdScaled.count_cycles hs.k_pos.le (δ := chainErr a (max C₀ 1) 5 m / (meanDeg d ^ (1 / 20 : ℝ)) ^ 6)
    ?_ hs.N_pos P ?_
  · rw [div_le_one (pow_pos hs.pos _)]
    exact ((le_max_right _ _).trans hTt).trans ht6
  · intro x X hx hX u v hu hv
    exact h hs ((le_max_left _ _).trans hTt) hS P.2 (passesTests_free.1 (mem_calZ.1 hP).2)
      hx hX u v hu hv

/-- `h^{-3/10} = t^{-6}`. -/
lemma rpow_neg_eq {R N : ℕ} {h : ℝ} (hs : TdScaled.Scale R (h ^ (1 / 20 : ℝ)) h N) :
    h ^ (-(3 / 10) : ℝ) = ((h ^ (1 / 20 : ℝ)) ^ 6)⁻¹ := by
  rw [Real.rpow_neg hs.k_pos.le, ← hs.rpow 6]; norm_num

open Classical in
/-- **The rooted cycles through a given link**, the count in (3.7). Let `{w, u, v}` be a block of `P ∈ 𝒵_a(F, d)`. The
rooted cycles with `m + 1` links that contain the link `uv` have the root `w`, and their number is
`(1 + O(h^{-3/10})) 2 (m + 1) h^{m+1} / N`. The factor `2 (m + 1)` counts the starting links and directions. -/
theorem cycles_through_link {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) {m : ℕ}
    (hm : minLinks (expo κ₀) ≤ m) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V → WideRegime κ₀ C₀ F d → ∀ P ∈ calZ a F d,
      ∀ u v w : V, ({w, u, v} : Finset V) ∈ P →
        |∑ x, ∑ c : Links V (m + 1), occ F P x c * (if ∃ i, link c i = s(u, v) then 1 else 0) -
            2 * (m + 1) * (meanDeg d ^ (m + 1) / Fintype.card V)| ≤
          C * meanDeg d ^ (-(3 / 10) : ℝ) * (2 * (m + 1) * (meanDeg d ^ (m + 1) / Fintype.card V)) := by
  obtain ⟨C, N₀, hC, h⟩ := chain_count_wide hκ C₀ ha 3 hm
  refine ⟨C, N₀, hC, fun {V} _ _ F d hN H P hP u v w hw => ?_⟩
  have hp : IsPacking P := isPacking_of_mem (mem_calZ.1 hP).1
  obtain ⟨hwu, hwv, huv⟩ := ne_of_card_triple (hp.1 _ hw)
  have h1 := h F d hN H P hP w {w, u, v} (by simp) (hp.1 _ hw).le v u hwv.symm hwu.symm
  have h2 := h F d hN H P hP w {w, v, u} (by simp) (by rw [pair_comm v u]; exact (hp.1 _ hw).le) u v
    hwu.symm hwv.symm
  rw [card_openChains] at h1 h2
  change |chains F P m _ _ _ _ - _| ≤ _ at h1
  change |chains F P m _ _ _ _ - _| ≤ _ at h2
  rw [count_link hp huv, sum_eq_single w]
  · rw [blk_of hw, one_mul]
    set Λ := meanDeg d ^ (m + 1) / (Fintype.card V : ℝ) with hΛ
    set δ := C * meanDeg d ^ (-(3 / 10) : ℝ) with hδ
    have e1 : ((m : ℝ) + 1) * (chains F P m {w, u, v} w v u + chains F P m {w, v, u} w u v) - 2 * (m + 1) * Λ =
        (m + 1) * ((chains F P m {w, u, v} w v u - Λ) + (chains F P m {w, v, u} w u v - Λ)) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1)]
    have h3 := (abs_add_le (chains F P m {w, u, v} w v u - Λ) (chains F P m {w, v, u} w u v - Λ)).trans
      (add_le_add h1 h2)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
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

open Classical in
/-- **The rooted cycles through a given free pair**, the count in (3.6). Let `uv` be free in `P ∈ 𝒵_a(F, d)`. The number
of rooted cycles with `m + 2` links that contain the free step `uv` is `(1 + O(h^{-3/10})) 2 (m + 2) h^{m+1}`. -/
theorem cycles_through_step {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) {m : ℕ}
    (hm : minLinks (expo κ₀) ≤ m) : ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V → WideRegime κ₀ C₀ F d → ∀ P ∈ calZ a F d,
      ∀ u v : V, (freeLeave F P).Adj u v →
        |∑ x, ∑ c : Links V (m + 1 + 1), occ F P x c * (if ∃ i, link (rot c) i = s(u, v) then 1 else 0) -
            2 * (m + 2) * meanDeg d ^ (m + 1)| ≤
          C * meanDeg d ^ (-(3 / 10) : ℝ) * (2 * (m + 2) * meanDeg d ^ (m + 1)) := by
  obtain ⟨C, N₁, hC, h⟩ := chain_count_wide hκ C₀ ha 5 hm
  obtain ⟨N₂, hN₂⟩ := WideRegime.scale hκ C₀ 1
  set M := max C₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨C + (4 + 4 * M), max N₁ N₂, by positivity, fun {V} _ _ F d hN H P hP u v huv => ?_⟩
  obtain ⟨hs, -, hS⟩ := hN₂ ((le_max_right _ _).trans hN) H
  have hPO := (mem_calZ.1 hP).1
  have hp : IsPacking P := isPacking_of_mem hPO
  set t := meanDeg d ^ (1 / 20 : ℝ) with ht
  have hN0 := hs.N_pos
  have hh := hs.k_pos
  set h₀ := meanDeg d with hh₀
  set ε := h₀ ^ (-(3 / 10) : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have happ : TdScaled.ChainApprox F P h₀ m (C * ε) := by
    intro x X hx hX a b ha' hb
    have h1 := h F d ((le_max_left _ _).trans hN) H P hP x X hx hX a b ha' hb
    rw [card_openChains] at h1
    exact h1
  -- the bad roots
  have hhN : h₀ / Fintype.card V ≤ ε := by
    rw [hε, rpow_neg_eq hs, div_le_iff₀ hN0, inv_mul_eq_div, le_div_iff₀ (pow_pos hs.pos _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (by norm_num)) hh.le).trans hs.k_mul_le
  have hbad : ∀ u v, ((badRoots F P u v).card : ℝ) ≤ (4 + 4 * M) * ε * Fintype.card V := by
    intro u v
    have h5 : (badRoots F P u v).card ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add card_le_two ((card_union_le _ _).trans ?_))) ((card_union_le _ _).trans ?_))
      · rw [card_nbh_free hPO, card_nbh_free hPO]
      · rw [card_nbh_forb, card_nbh_forb]
    have h6 : ((badRoots F P u v).card : ℝ) ≤ 2 + (d u + d v) + (forbDeg F u + forbDeg F v) := by
      exact_mod_cast h5
    have h7 : ∀ v, (d v : ℝ) ≤ h₀ + M * h₀ := fun v => by
      have h8 := (abs_le.1 (hS.deg v)).2
      have h9 : M * t ^ 14 ≤ M * h₀ := by
        rw [← hs.pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (by norm_num)) (by linarith)
      linarith
    have h8 : h₀ ≤ ε * Fintype.card V := by rwa [div_le_iff₀ hN0] at hhN
    have h9 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ 4 + 4 * M)
    have h10 := hs.one_le_k
    linarith [h7 u, h7 v, hS.forb u, hS.forb v]
  set κ := h₀ ^ (m + 1) / (Fintype.card V : ℝ) with hκ'
  have hκ0 : 0 ≤ κ := by positivity
  have hNκ : (Fintype.card V : ℝ) * κ = h₀ ^ (m + 1) := by rw [hκ']; field_simp
  have key : ∀ u v, |∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P m {q, v, x, p, u} x q p -
      h₀ ^ (m + 1)| ≤ (C + (4 + 4 * M)) * ε * h₀ ^ (m + 1) := by
    intro u v
    obtain ⟨a1, a2⟩ := TdScaled.step_sum hh.le (by positivity : 0 ≤ C * ε) hN0 hp happ u v
    have b1 := mul_le_mul_of_nonneg_right (hbad u v) hκ0
    have b2 : 0 ≤ ((badRoots F P u v).card : ℝ) * (C * ε * κ) := by positivity
    have b3 : 0 ≤ (4 + 4 * M) * ε * (Fintype.card V * κ) := by positivity
    rw [← hNκ, abs_le]
    constructor <;> nlinarith
  rw [count_step hp huv]
  simp only [sum_add_distrib]
  have k1 := key u v
  have k2 := key v u
  set A := ∑ x, ∑ p, ∑ q, blk P x u p * blk P x v q * chains F P m {q, v, x, p, u} x q p with hA
  set B := ∑ x, ∑ p, ∑ q, blk P x v p * blk P x u q * chains F P m {q, u, x, p, v} x q p with hB
  have e1 : (((m + 1 : ℕ) : ℝ) + 1) * (A + B) - 2 * (m + 2) * h₀ ^ (m + 1) =
      (m + 2) * ((A - h₀ ^ (m + 1)) + (B - h₀ ^ (m + 1))) := by push_cast; ring
  rw [e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2)) (by positivity)).trans
    (le_of_eq (by ring))

/-! ### Lemma 3.2 -/

/-- From large `N` to all `N`. -/
lemma negligible_all {N₀ K : ℕ} {N x z : ℝ} (hN : 0 < N) (hz : 0 ≤ z) (hx : x ≤ z)
    (h : N₀ ≤ N → x ≤ (N ^ K)⁻¹ * z) : x ≤ ((N₀ : ℝ) ^ K + 1) / N ^ K * z := by
  have hK : 0 < N ^ K := by positivity
  rcases le_total (N₀ : ℝ) N with h1 | h1
  · refine (h h1).trans (mul_le_mul_of_nonneg_right ?_ hz)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ K by positivity]) hK.le
  · refine hx.trans (le_mul_of_one_le_left hz ?_)
    rw [one_le_div hK]
    linarith [pow_le_pow_left₀ hN.le h1 K]

/-- **Lemma 3.2** for degrees `d_v = h + O(h^{7/10})`. The multipliers `a, a' > 0` are arbitrary. -/
theorem smoothing_wide {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (ha' : 0 < a') (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ),
      WideRegime κ₀ C₀ F d →
      (Zcount a' F d : ℝ) - Zcount a F d ≤ C / (Fintype.card V : ℝ) ^ K * Zcount a' F d := by
  obtain ⟨T, -, h⟩ := TdScaled.smoothing_scale ha ha' (le_max_right C₀ 1) (expo κ₀) K
  obtain ⟨N₀, hN₀⟩ := WideRegime.scale hκ C₀ T
  refine ⟨(N₀ : ℝ) ^ K + 1, by positivity, fun {V} _ _ F d H => ?_⟩
  refine negligible_all (by exact_mod_cast H.card_pos) (Nat.cast_nonneg _)
    (by linarith [show (0 : ℝ) ≤ Zcount a F d from Nat.cast_nonneg _]) fun hN => ?_
  obtain ⟨hs, hTt, hS⟩ := hN₀ (by exact_mod_cast hN) H
  have h1 := h hs hTt hS
  unfold Zcount
  rwa [calZ_eq_good, calZ_eq_good]

/-- **Lemma 3.2 (Smoothing).** Assume (3.1). For all fixed `0 < a ≤ a'` and every `K` there is `C` with
`0 ≤ Z_{a'}(F, d) - Z_a(F, d) ≤ C N^{-K} Z_{a'}(F, d)`. -/
theorem smoothing {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (haa : a ≤ a') (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), Regime κ₀ C₀ F d →
      0 ≤ (Zcount a' F d : ℝ) - Zcount a F d ∧
      (Zcount a' F d : ℝ) - Zcount a F d ≤ C / (Fintype.card V : ℝ) ^ K * Zcount a' F d := by
  obtain ⟨C, hC, h⟩ := smoothing_wide hκ (wideConst κ₀ C₀) ha (ha.trans_le haa) K
  exact ⟨C, hC, fun F d H => ⟨sub_nonneg.2 (Nat.cast_le.2 (Zcount_mono haa F d)), h F d (H.wide hκ)⟩⟩

/-- **Lemma 3.2 for the exceptional set:** `|𝒵_{a'} \ 𝒵_a| ≤ C N^{-K} |𝒵_{a'}|`. -/
theorem smoothing_sdiff {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (haa : a ≤ a') (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), Regime κ₀ C₀ F d →
      ((calZ a' F d \ calZ a F d).card : ℝ) ≤ C / (Fintype.card V : ℝ) ^ K * (calZ a' F d).card := by
  obtain ⟨C, hC, h⟩ := smoothing hκ C₀ ha haa K
  refine ⟨C, hC, fun {V} _ _ F d H => ?_⟩
  have h1 := (h F d H).2
  have h2 : ((calZ a' F d \ calZ a F d).card : ℝ) + (calZ a F d).card = (calZ a' F d).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (calZ_mono haa F d)
  unfold Zcount at h1
  linarith

/-- **The ratio in Lemma 3.2:** `1 - C N^{-K} ≤ Z_a(F, d) / Z_{a'}(F, d) ≤ 1` if `Z_{a'}(F, d) > 0`. -/
theorem smoothing_ratio {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (haa : a ≤ a') (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), Regime κ₀ C₀ F d →
      (calZ a' F d).Nonempty →
      1 - C / (Fintype.card V : ℝ) ^ K ≤ (Zcount a F d : ℝ) / Zcount a' F d ∧
        (Zcount a F d : ℝ) / Zcount a' F d ≤ 1 := by
  obtain ⟨C, hC, h⟩ := smoothing hκ C₀ ha haa K
  refine ⟨C, hC, fun {V} _ _ F d H hne => ?_⟩
  have hp : (0 : ℝ) < Zcount a' F d := by exact_mod_cast hne.card_pos
  obtain ⟨h1, h2⟩ := h F d H
  rw [le_div_iff₀ hp, div_le_one hp]
  constructor <;> linarith

/-- For large `N`, if some packing passes the tests with the multiplier `a'`, then some packing passes them with the
smaller multiplier `a`. -/
theorem smoothing_pos {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (haa : a ≤ a') :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V →
      Regime κ₀ C₀ F d → 0 < Zcount a' F d → 0 < Zcount a F d := by
  obtain ⟨C, hC, h⟩ := smoothing hκ C₀ ha haa 1
  refine ⟨⌈2 * C⌉₊, fun {V} _ _ F d hN H hp => ?_⟩
  have hN' : 2 * C ≤ Fintype.card V := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hp' : (0 : ℝ) < Zcount a' F d := by exact_mod_cast hp
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast H.card_pos
  have h1 := (h F d H).2
  have h2 : C / (Fintype.card V : ℝ) ^ 1 ≤ 1 / 2 := by
    rw [pow_one, div_le_iff₀ hN0]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hp'.le
  have h4 : (0 : ℝ) < Zcount a F d := by linarith
  exact_mod_cast h4

/-! ### Lemma 3.3 -/

/-- For large `N` the assumptions of the numerical part of Lemma 3.3 hold. -/
lemma Regime.big {κ₀ : ℝ} (hκ : 0 < κ₀) (C₀ T : ℝ) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V]
    {F : SimpleGraph V} {d : V → ℕ}, N₀ ≤ Fintype.card V → Regime κ₀ C₀ F d →
      ∃ t : ℝ, TdScaled.Scale (expo κ₀) t (meanDeg d) (Fintype.card V) ∧ T ≤ t ∧
        Real.log (Fintype.card V) ≤ t ∧ TdEmpty.Big (max C₀ 0) (meanDeg d) (Fintype.card V) := by
  obtain ⟨T₁, -, hlog⟩ := TdScaled.log_le_scale 1 (expo κ₀)
  set M := max C₀ 0 with hM
  obtain ⟨N₀, hN₀⟩ := WideRegime.scale hκ (wideConst κ₀ C₀) (max T (max T₁ (max 4 (1 + M ^ 2))))
  refine ⟨N₀, fun {V} _ {F d} hN H => ?_⟩
  obtain ⟨hs, hTt, -⟩ := hN₀ hN (H.wide hκ)
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4⟩ := hTt
  set t := meanDeg d ^ (1 / 20 : ℝ) with ht
  have hN0 := hs.N_pos
  have h1t := hs.one_le
  have hl := hlog t _ _ hs g2
  rw [one_mul] at hl
  have hl' : Real.log (Fintype.card V) ≤ t := (Real.log_le_log hN0 (by linarith)).trans hl
  have hN4 : (4 : ℝ) ≤ Fintype.card V := by
    refine le_trans (g3.trans ?_) hs.lo
    exact le_self_pow₀ h1t (by norm_num)
  refine ⟨t, hs, g1, hl', by exact_mod_cast hN4, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_d9]
  · calc (1 + M ^ 2) * Real.log (Fintype.card V) ≤ t * t := by
          have : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by linarith)
          gcongr
      _ = t ^ 2 := (sq t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
      _ = _ := hs.pow
  · calc meanDeg d ^ 2 = t ^ 40 := by rw [← hs.pow, ← pow_mul]
      _ ≤ t ^ 60 := pow_le_pow_right₀ h1t (by norm_num)
      _ ≤ _ := hs.lo

open Classical in
/-- **Lemma 3.3 (strong tests).** Assume (3.1) with `F = ∅`. For every `K` there are constants `C_K` and `C` such that
the packings in `Ω(∅, d)` that fail the strong tests (3.10) with the constant `C_K` have proportion at most `C N^{-K}`. -/
theorem empty_strong_tests {κ₀ : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (K : ℕ) : ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ), Regime κ₀ C₀ ⊥ d →
      (({P ∈ Omega ⊥ d | ¬StrongTests CK (meanDeg d) (freeLeave ⊥ P)} : Finset _).card : ℝ) ≤
        C / (Fintype.card V : ℝ) ^ K * (Omega (⊥ : SimpleGraph V) d).card := by
  obtain ⟨N₀, hN₀⟩ := Regime.big hκ C₀ 0
  have hm : 0 ≤ max C₀ 0 := le_max_right _ _
  have hcE := TdEmpty.cE_pos
  refine ⟨TdEmpty.cS (max C₀ 0) K, (N₀ : ℝ) ^ K + 1, ?_, by positivity, fun {V} _ _ d H => ?_⟩
  · unfold TdEmpty.cS TdEmpty.cR TdEmpty.cQ; positivity
  refine negligible_all (by exact_mod_cast H.card_pos) (Nat.cast_nonneg _)
    (Nat.cast_le.2 (card_filter_le _ _)) fun hN => ?_
  obtain ⟨t, -, -, -, hB⟩ := hN₀ (by exact_mod_cast hN) H
  refine le_trans (le_of_eq ?_) (TdEmpty.strong_card hB hm (fun v => (H.dev v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))) K)
  congr!

/-- For large `N` the strong tests imply the tests with any fixed multiplier. -/
theorem strong_imp_tests {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ C : ℝ) (ha : 0 < a) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V]
    [DecidableEq V] (d : V → ℕ), N₀ ≤ Fintype.card V → Regime κ₀ C₀ (⊥ : SimpleGraph V) d →
      ∀ A : SimpleGraph V, StrongTests C (meanDeg d) A → PassesTests (meanDeg d) a ⊥ A := by
  obtain ⟨N₀, hN₀⟩ := Regime.big hκ C₀ (C / a)
  refine ⟨N₀, fun {V} _ _ d hN H A hA => ?_⟩
  obtain ⟨t, hs, hT, hl, -⟩ := hN₀ hN H
  have h1t := hs.one_le
  have ht := hs.pos
  rw [div_le_iff₀ ha] at hT
  have h1 : C * √(meanDeg d * Real.log (Fintype.card V)) ≤ a * t ^ 14 := by
    have h2 : √(meanDeg d * Real.log (Fintype.card V)) ≤ t ^ 11 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← hs.pow]
      calc t ^ 20 * Real.log (Fintype.card V) ≤ t ^ 20 * t := by gcongr
        _ = t ^ 21 := by ring
        _ ≤ t ^ 22 := pow_le_pow_right₀ h1t (by norm_num)
        _ = _ := by ring
    calc _ ≤ t * a * √(meanDeg d * Real.log (Fintype.card V)) :=
          mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg _)
      _ ≤ t * a * t ^ 11 := by gcongr
      _ = a * t ^ 12 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨fun _ _ _ => id, fun S T => (hA.rect S T).trans ?_, fun u v huv => (hA.rows u v huv).trans ?_,
    fun u v => ?_⟩
  · rw [hs.rpow_rect]
    have h2 : √(meanDeg d * (S.card * T.card) * Real.log (Fintype.card V)) =
        √(meanDeg d * Real.log (Fintype.card V)) * √((S.card : ℝ) * T.card) := by
      rw [mul_right_comm, Real.sqrt_mul' _ (by positivity)]
    rw [h2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) ha.le
  · rw [hs.rpow_row]; exact h1
  · have h2 : nbh (⊥ : SimpleGraph V) v = ∅ := by ext; simp
    rw [h2, inter_empty, card_empty, hs.rpow_row]
    push_cast; positivity

/-- **Lemma 3.3.** Assume (3.1) with `F = ∅`. For every fixed `a > 0` and every `K` there is `C` with
`0 ≤ |Ω(∅, d)| - Z_a(∅, d) ≤ C N^{-K} |Ω(∅, d)|`. -/
theorem empty_tests {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ), Regime κ₀ C₀ ⊥ d →
      0 ≤ ((Omega (⊥ : SimpleGraph V) d).card : ℝ) - Zcount a ⊥ d ∧
      ((Omega (⊥ : SimpleGraph V) d).card : ℝ) - Zcount a ⊥ d ≤
        C / (Fintype.card V : ℝ) ^ K * (Omega (⊥ : SimpleGraph V) d).card := by
  classical
  obtain ⟨CK, C, -, hC, h⟩ := empty_strong_tests hκ C₀ K
  obtain ⟨N₀, hN₀⟩ := strong_imp_tests hκ C₀ CK ha
  refine ⟨C + ((N₀ : ℝ) ^ K + 1), by positivity, fun {V} _ _ d H => ?_⟩
  have hle : (Zcount a (⊥ : SimpleGraph V) d : ℝ) ≤ (Omega (⊥ : SimpleGraph V) d).card :=
    Nat.cast_le.2 (Zcount_le a ⊥ d)
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast H.card_pos
  refine ⟨sub_nonneg.2 hle, ?_⟩
  rw [add_div, add_mul]
  have hnn : ∀ c : ℝ, 0 ≤ c → 0 ≤ c / (Fintype.card V : ℝ) ^ K * (Omega (⊥ : SimpleGraph V) d).card :=
    fun c hc => by positivity
  rcases le_total N₀ (Fintype.card V) with hN | hN
  · refine le_trans ?_ (le_add_of_nonneg_right (hnn _ (by positivity)))
    refine le_trans ?_ (h d H)
    have h1 : Omega (⊥ : SimpleGraph V) d ⊆
        calZ a ⊥ d ∪ {P ∈ Omega ⊥ d | ¬StrongTests CK (meanDeg d) (freeLeave ⊥ P)} := by
      intro P hP
      by_cases h2 : StrongTests CK (meanDeg d) (freeLeave ⊥ P)
      · exact mem_union_left _ (mem_calZ.2 ⟨hP, hN₀ d hN H _ h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hP, h2⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : ((Omega (⊥ : SimpleGraph V) d).card : ℝ) ≤ Zcount a ⊥ d +
        ({P ∈ Omega ⊥ d | ¬StrongTests CK (meanDeg d) (freeLeave ⊥ P)} : Finset _).card := by exact_mod_cast h2
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_left (hnn _ hC.le))
    have h1 : (0 : ℝ) ≤ Zcount a (⊥ : SimpleGraph V) d := Nat.cast_nonneg _
    have h2 : (Fintype.card V : ℝ) ^ K ≤ (N₀ : ℝ) ^ K := pow_le_pow_left₀ hN0.le (by exact_mod_cast hN) K
    refine (sub_le_self _ h1).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    rw [one_le_div (by positivity)]
    linarith

/-- **The ratio in Lemma 3.3:** `1 - C N^{-K} ≤ Z_a(∅, d) / |Ω(∅, d)| ≤ 1` if `Ω(∅, d) ≠ ∅`. -/
theorem empty_tests_ratio {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ), Regime κ₀ C₀ ⊥ d →
      (Omega (⊥ : SimpleGraph V) d).Nonempty →
      1 - C / (Fintype.card V : ℝ) ^ K ≤ (Zcount a ⊥ d : ℝ) / (Omega (⊥ : SimpleGraph V) d).card ∧
        (Zcount a ⊥ d : ℝ) / (Omega (⊥ : SimpleGraph V) d).card ≤ 1 := by
  obtain ⟨C, hC, h⟩ := empty_tests hκ C₀ ha K
  refine ⟨C, hC, fun {V} _ _ d H hne => ?_⟩
  have hp : (0 : ℝ) < (Omega (⊥ : SimpleGraph V) d).card := by exact_mod_cast hne.card_pos
  obtain ⟨h1, h2⟩ := h d H
  rw [le_div_iff₀ hp, div_le_one hp]
  constructor <;> linarith

/-! ### Lemma 3.4 -/

lemma uProb_le_one {Ω : Type} [Fintype Ω] (E : Ω → Prop) : Prob.Finite.uProb E ≤ 1 := by
  unfold Prob.Finite.uProb Prob.Finite.uExp
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (sum_le_sum fun x _ => (?_ : _ ≤ (1 : ℝ))).trans (by simp)
  split_ifs <;> norm_num

/-- **Lemma 3.4** for degrees `d_v = h + O(h^{7/10})` and a family of at most `N^J` fixed sets of size `O(h)` in place
of the neighbourhoods in `F`. -/
theorem random_graph_wide {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ w : ℝ) (ha : 0 < a) (K J : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), WideRegime κ₀ C₀ F d →
      ∀ {ι : Type} [Fintype ι] (W : ι → Finset V), Fintype.card ι ≤ Fintype.card V ^ J →
      (∀ i, ((W i).card : ℝ) ≤ w * meanDeg d) →
      Prob.Finite.uProb (fun G : GraphState F d => ¬TdScaled.Tests (meanDeg d) a W G.1) ≤
        C / (Fintype.card V : ℝ) ^ K := by
  obtain ⟨T, -, h⟩ := TdScaled.random_graph_scale (w := w) ha (le_max_right C₀ 1) (expo κ₀) K J
  obtain ⟨N₀, hN₀⟩ := WideRegime.scale hκ C₀ T
  refine ⟨(N₀ : ℝ) ^ K + 1, by positivity, fun {V} _ _ F d H ι _ W hι hW => ?_⟩
  have h1 := negligible_all (N₀ := N₀) (K := K) (z := 1) (N := Fintype.card V)
    (x := Prob.Finite.uProb fun G : GraphState F d => ¬TdScaled.Tests (meanDeg d) a W G.1)
    (by exact_mod_cast H.card_pos) zero_le_one (uProb_le_one _) fun hN => by
      obtain ⟨hs, hTt, hS⟩ := hN₀ (by exact_mod_cast hN) H
      rw [mul_one]
      exact h W hs hTt hS (by exact_mod_cast hι) hW
  rwa [mul_one] at h1

/-- **Lemma 3.4** for degrees `d_v = h + O(h^{7/10})`: the uniform graph with the degrees `d` that avoids `F` passes the
tests outside a negligible probability. -/
theorem random_graph_wide_tests {κ₀ a : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), WideRegime κ₀ C₀ F d →
      Prob.Finite.uProb (fun G : GraphState F d => ¬PassesTests (meanDeg d) a F G.1) ≤
        C / (Fintype.card V : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := random_graph_wide hκ C₀ C₀ ha K 1
  refine ⟨C, hC, fun {V} _ _ F d H => ?_⟩
  have h1 := h F d H (nbh F) (by rw [pow_one]) (fun v => by rw [card_nbh_forb]; exact H.forb v)
  have h2 : (fun G : GraphState F d => ¬PassesTests (meanDeg d) a F G.1) =
      fun G : GraphState F d => ¬TdScaled.Tests (meanDeg d) a (nbh F) G.1 := by
    funext G
    exact propext (not_congr (passesTests_iff G.2.2))
  rw [h2]; exact h1

/-- **Lemma 3.4** for degrees `d_v = h + O(Δ₊)`, where `Δ₊² = O(h)`. -/
theorem random_graph_delta {κ₀ a : ℝ} (hκ : 0 < κ₀) (c : ℝ) (ha : 0 < a) (K : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) (d : V → ℕ), 0 < Fintype.card V →
      (Fintype.card V : ℝ) ^ κ₀ ≤ meanDeg d → meanDeg d ≤ (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) →
      (DeltaPlus F : ℝ) ^ 2 ≤ c * meanDeg d → (∀ v, |(d v : ℝ) - meanDeg d| ≤ c * DeltaPlus F) →
      Prob.Finite.uProb (fun G : GraphState F d => ¬PassesTests (meanDeg d) a F G.1) ≤
        C / (Fintype.card V : ℝ) ^ K := by
  set M := max c 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  obtain ⟨C, hC, h⟩ := random_graph_wide_tests hκ (M * M) ha K
  refine ⟨C, hC, fun {V} _ _ F d hN hlo hhi hD hd => h F d ⟨hN, hlo, hhi, fun v => ?_, fun v => ?_⟩⟩
  all_goals
    have h1 : 1 ≤ meanDeg d := (Real.one_le_rpow (by exact_mod_cast hN) hκ.le).trans hlo
    have h0 : 0 < meanDeg d := by linarith
    have hD1 : (1 : ℝ) ≤ DeltaPlus F := by exact_mod_cast one_le_DeltaPlus F
    have hD2 : (DeltaPlus F : ℝ) ^ 2 ≤ M * meanDeg d :=
      hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  · calc (forbDeg F v : ℝ) ≤ DeltaPlus F := by
          exact_mod_cast (forbDeg_le_max F v).trans (maxForbDeg_le_DeltaPlus F)
      _ ≤ (DeltaPlus F : ℝ) ^ 2 := le_self_pow₀ hD1 (by norm_num)
      _ ≤ M * meanDeg d := hD2
      _ ≤ M * M * meanDeg d := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hM1) h0.le
  · have h2 : (DeltaPlus F : ℝ) ≤ M * meanDeg d ^ (7 / 10 : ℝ) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : meanDeg d ≤ (meanDeg d ^ (7 / 10 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        nth_rw 1 [← Real.rpow_one (meanDeg d)]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      calc (DeltaPlus F : ℝ) ^ 2 ≤ M * meanDeg d := hD2
        _ ≤ (M * M) * (meanDeg d ^ (7 / 10 : ℝ)) ^ 2 :=
            mul_le_mul (le_mul_of_one_le_left (by linarith) hM1) h3 h0.le (by positivity)
        _ = _ := by ring
    calc _ ≤ c * (DeltaPlus F : ℝ) := hd v
      _ ≤ M * (M * meanDeg d ^ (7 / 10 : ℝ)) :=
          mul_le_mul (le_max_left _ _) h2 (by linarith) (by linarith)
      _ = _ := by ring

/-- The range of Lemma 3.4: `k ≍ N^κ`, `F` has maximum degree `O(k)` and `d_i = k + O(1)`. -/
structure NearConstant {V : Type} [Fintype V] (κ c k : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Prop where
  lo : (Fintype.card V : ℝ) ^ κ ≤ c * k
  hi : k ≤ c * (Fintype.card V : ℝ) ^ κ
  forb : ∀ v, (forbDeg F v : ℝ) ≤ c * k
  deg : ∀ v, |(d v : ℝ) - k| ≤ c

/-- The mean of a nearly constant list. -/
lemma abs_meanDeg_sub_le {V : Type} [Fintype V] (hN : 0 < Fintype.card V) {c k : ℝ} {d : V → ℕ}
    (h : ∀ v, |(d v : ℝ) - k| ≤ c) : |meanDeg d - k| ≤ c := by
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have h1 : meanDeg d - k = (∑ v, ((d v : ℝ) - k)) / Fintype.card V := by
    unfold meanDeg degSum
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [h1, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => h v).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- For large `N` a nearly constant list satisfies the assumptions of the other lemmas. -/
theorem NearConstant.wide {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 3) (hc : 1 ≤ c) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V]
    (k : ℝ) (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V → NearConstant κ c k F d →
      WideRegime (κ / 2) (2 * c + c ^ 2) F d := by
  have t1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (κ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have t2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3 - κ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (((t1.eventually_ge_atTop (c + c ^ 2)).and
    (t2.eventually_ge_atTop (2 * c))).and (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun {V} _ k F d hN H => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN₀ _ hN
  have hNpos : 0 < Fintype.card V := h3
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  obtain ⟨m1, m2⟩ := abs_le.1 (abs_meanDeg_sub_le hNpos H.deg)
  set h := meanDeg d with hh
  set x := (Fintype.card V : ℝ) ^ (κ / 2) with hx
  have hx2 : (Fintype.card V : ℝ) ^ κ = x * x := by rw [hx, ← Real.rpow_add hN0]; ring_nf
  have hx1 : 1 ≤ x := by nlinarith
  have hk : (1 + c) * x ≤ k := by
    have a1 : (c + c ^ 2) * x ≤ c * k := by
      calc (c + c ^ 2) * x ≤ x * x := by gcongr
        _ ≤ c * k := hx2 ▸ H.lo
    have a2 : c * ((1 + c) * x) ≤ c * k := by linarith
    exact le_of_mul_le_mul_left a2 (by linarith)
  have hlo : x ≤ h := by nlinarith
  have hh1 : 1 ≤ h := hx1.trans hlo
  have hkh : k ≤ (1 + c) * h := by nlinarith
  refine ⟨hNpos, hlo, ?_, fun v => ?_, fun v => ?_⟩
  · have a1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ κ := Real.one_le_rpow hN1 hκ.le
    calc h ≤ 2 * c * (Fintype.card V : ℝ) ^ κ := by nlinarith [H.hi]
      _ ≤ (Fintype.card V : ℝ) ^ (1 / 3 - κ) * (Fintype.card V : ℝ) ^ κ := by gcongr
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  · refine (H.forb v).trans ?_
    calc c * k ≤ c * ((1 + c) * h) := by gcongr
      _ ≤ _ := by nlinarith
  · have a1 : |(d v : ℝ) - h| ≤ 2 * c := by
      obtain ⟨b1, b2⟩ := abs_le.1 (H.deg v)
      rw [abs_le]; constructor <;> linarith
    have a2 : 1 ≤ h ^ (7 / 10 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    calc _ ≤ 2 * c := a1
      _ ≤ 2 * c + c ^ 2 := by linarith [sq_nonneg c]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) a2

/-- **Lemma 3.4.** Let `k ≍ N^κ` with `0 < κ < 1/3` (the paper uses `κ < 1/100`), let `F` be a graph of maximum degree
`O(k)`, and let `d_i = k + O(1)` with mean `h`. A uniform graph with the degree list `d` that avoids `F` is in
`𝒢_a(F, h)` outside probability `C N^{-K}`, for every fixed `a > 0` and every `K`. -/
theorem random_graph {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 3) (hc : 1 ≤ c) (ha : 0 < a) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℝ) (F : SimpleGraph V) (d : V → ℕ),
      0 < Fintype.card V → NearConstant κ c k F d →
      Prob.Finite.uProb (fun G : GraphState F d => ¬PassesTests (meanDeg d) a F G.1) ≤
        C / (Fintype.card V : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := random_graph_wide_tests (by positivity : 0 < κ / 2) (2 * c + c ^ 2) ha K
  obtain ⟨N₀, hN₀⟩ := NearConstant.wide hκ hκ1 hc
  refine ⟨C + ((N₀ : ℝ) ^ K + 1), by positivity, fun {V} _ _ k F d hN H => ?_⟩
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  rw [add_div]
  rcases le_total N₀ (Fintype.card V) with h1 | h1
  · exact (h F d (hN₀ k F d h1 H)).trans (le_add_of_nonneg_right (by positivity))
  · refine (uProb_le_one _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [one_le_div (by positivity)]
    have h2 : (Fintype.card V : ℝ) ^ K ≤ (N₀ : ℝ) ^ K := pow_le_pow_left₀ hN0.le (by exact_mod_cast h1) K
    linarith

/-- **Lemma 3.4, second part:** the neighbourhoods in `F` may be replaced by any family of at most `N^J` fixed sets of
size `O(k)`. -/
theorem random_graph_family {κ c a : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 3) (hc : 1 ≤ c) (ha : 0 < a) (K J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℝ) (F : SimpleGraph V) (d : V → ℕ),
      0 < Fintype.card V → NearConstant κ c k F d →
      ∀ {ι : Type} [Fintype ι] (W : ι → Finset V), Fintype.card ι ≤ Fintype.card V ^ J →
      (∀ i, ((W i).card : ℝ) ≤ c * k) →
      Prob.Finite.uProb (fun G : GraphState F d => ¬TdScaled.Tests (meanDeg d) a W G.1) ≤
        C / (Fintype.card V : ℝ) ^ K := by
  obtain ⟨C, hC, h⟩ := random_graph_wide (by positivity : 0 < κ / 2) (2 * c + c ^ 2) (c * (1 + c)) ha K J
  obtain ⟨N₀, hN₀⟩ := NearConstant.wide hκ hκ1 hc
  refine ⟨C + ((N₀ : ℝ) ^ K + 1), by positivity, fun {V} _ _ k F d hN H ι _ W hι hW => ?_⟩
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  rw [add_div]
  rcases le_total N₀ (Fintype.card V) with h1 | h1
  · have hR := hN₀ k F d h1 H
    refine (h F d hR W hι fun i => (hW i).trans ?_).trans (le_add_of_nonneg_right (by positivity))
    have h2 : 1 ≤ meanDeg d := (Real.one_le_rpow (by exact_mod_cast hN) (by positivity)).trans hR.lo
    have h3 := (abs_le.1 (abs_meanDeg_sub_le hN H.deg)).1
    have h4 : k ≤ (1 + c) * meanDeg d := by nlinarith
    calc c * k ≤ c * ((1 + c) * meanDeg d) := by gcongr
      _ = _ := by ring
  · refine (uProb_le_one _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    rw [one_le_div (by positivity)]
    have h2 : (Fintype.card V : ℝ) ^ K ≤ (N₀ : ℝ) ^ K := pow_le_pow_left₀ hN0.le (by exact_mod_cast h1) K
    linarith

end TdHost

/-! ### Axioms -/

/-- info: 'TdHost.Regime.wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.Regime.wide

/-- info: 'TdHost.WideRegime.scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.WideRegime.scale

/-- info: 'TdHost.norm_of_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.norm_of_tests

/-- info: 'TdHost.chain_count_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.chain_count_wide

/-- info: 'TdHost.chain_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.chain_count

/-- info: 'TdHost.chain_count_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.chain_count_paper

/-- info: 'TdHost.rooted_cycles_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.rooted_cycles_le

/-- info: 'TdHost.cycles_through_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.cycles_through_link

/-- info: 'TdHost.cycles_through_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.cycles_through_step

/-- info: 'TdHost.smoothing_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.smoothing_wide

/-- info: 'TdHost.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.smoothing

/-- info: 'TdHost.smoothing_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.smoothing_sdiff

/-- info: 'TdHost.smoothing_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.smoothing_ratio

/-- info: 'TdHost.smoothing_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.smoothing_pos

/-- info: 'TdHost.empty_strong_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.empty_strong_tests

/-- info: 'TdHost.strong_imp_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.strong_imp_tests

/-- info: 'TdHost.empty_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.empty_tests

/-- info: 'TdHost.empty_tests_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.empty_tests_ratio

/-- info: 'TdHost.random_graph_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.random_graph_wide

/-- info: 'TdHost.random_graph_wide_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.random_graph_wide_tests

/-- info: 'TdHost.random_graph_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.random_graph_delta

/-- info: 'TdHost.random_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.random_graph

/-- info: 'TdHost.random_graph_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.random_graph_family

/-- info: 'TdEmpty.row_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdEmpty.row_compare

end
