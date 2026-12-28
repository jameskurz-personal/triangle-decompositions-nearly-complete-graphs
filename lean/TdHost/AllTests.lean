module

public import TdHost.AllTests.Law
public import TdHost.Pinning

/-!
# Section 7. Almost all packings pass the tests

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

Section 7 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*, and the results of Sections 4
and 5 without hypotheses.

| Paper | Here (`namespace TdHost.AllTests`) |
| :-- | :-- |
| Theorem 4.1, Lemma 4.4, Corollaries 4.6, 4.7 | `local_law`, `crude_bound`, `one_pair`, `switch_law`, `switch_counts`, `switch_log` |
| Lemma 7.2 | `restricted_moments` |
| Lemma 7.3 | `bijection`; summed over the patterns: `dataEquiv` |
| Lemma 7.4 | `sampling` |
| Lemma 7.5 | `coloured_mean_pattern`, `coloured_event_pattern`, with `pairMoments` from Proposition 6.5 |
| (7.7) | `joint_rare` |
| Proposition 7.1 | `all_tests`, `all_tests_ratio`, `all_tests_large` |
| Corollary 7.6 | `switch_all`, `switch_all_ratio`, `switch_all_log`, `switch_input` |
| Theorem 4.1 on all of `Ω(F, d)` | `full_local_law` |
| Theorem 5.1 | `pinning_ratio`, `pinning_count`, `pinning_input` |
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.AllTests

open Finset StsV4.Local StsV4.Local.Prescription
open StsV4.Host (Range Setting Legal strip sw bumpTwo nbh addTwo_strip fresh_strip mem_host_two bumpTwo_apply)
open TdHost.LocalLaw (Window epsStar corError Mhat lawBound w)

/-! ### Corollary 7.6 -/

/-- A switching does not change the degrees of the forbidden graph. -/
lemma forbDeg_sw {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {p q r s : V} (hL : Legal F p q r s)
    (v : V) : forbDeg (sw F p q r s) v = forbDeg F v :=
  (StsV4.Host.SchemeBridge.forbDeg_eq _ v).trans
    ((hL.card_nbh v).trans (StsV4.Host.SchemeBridge.forbDeg_eq _ v).symm)

lemma InRange.sw {V : Type} [Fintype V] [DecidableEq V] {κ c : ℝ} {k : ℕ} {F : SimpleGraph V} {d : V → ℕ}
    {X : Finset V} (h : InRange κ c k F d X) {p q r s : V} (hL : Legal F p q r s) :
    InRange κ c k (sw F p q r s) d X :=
  ⟨h.range, ⟨fun v => (Nat.cast_le.2 (forbDeg_sw hL v).le).trans (h.setting.forb v), h.setting.deg⟩, h.few, h.flat⟩

/-- **Corollary 7.6 (Switching for all packings).** Let `F` and `d` be as in Proposition 7.1, and let `F'` arise from
`F` by the replacement of the edges `pq, rs` by the pairs `pr, qs`. Then
`| |Ω(F', d)| - |Ω(F, d)| | ≤ C (k / N) (|Ω(F', d)| + |Ω(F, d)|)`. Empty families are included. -/
theorem switch_all {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V) (p q r s : V), InRange κ c k F d X →
      Legal F p q r s →
      |((Omega (sw F p q r s) d).card : ℝ) - (Omega F d).card| ≤
        C * (k / Fintype.card V) * ((Omega (sw F p q r s) d).card + (Omega F d).card) := by
  obtain ⟨C, N₁, hC, h1⟩ := switch_counts hκ hκ1 hc
  obtain ⟨N₂, h2⟩ := all_tests_large hκ hκ1 hc one_pos 1
  obtain ⟨N₃, hN₃, h3⟩ := range_small hκ hκ1 hc 1 1 one_pos
  refine ⟨C + 1, max N₁ (max N₂ N₃), by positivity, fun {V} _ _ hN k F d X p q r s hH hL => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3⟩ := hN
  obtain ⟨hk, -, -, -, -⟩ := h3 k _ n3 hH.range
  have hN0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have g1 := h1 n1 k F d p q r s hH.range hH.setting hL
  have g2 := h2 n2 k F d X hH
  have g3 := h2 n2 k _ d X (hH.sw hL)
  have a1 : (Zcount 1 F d : ℝ) ≤ (Omega F d).card := Nat.cast_le.2 (Zcount_le 1 F d)
  have a2 : (Zcount 1 (sw F p q r s) d : ℝ) ≤ (Omega (sw F p q r s) d).card := Nat.cast_le.2 (Zcount_le 1 _ d)
  have hi : ((Fintype.card V : ℝ) ^ 1)⁻¹ ≤ k / Fintype.card V := by
    rw [pow_one, inv_eq_one_div]; gcongr
  set x : ℝ := ((Omega F d).card : ℝ) with hx
  set y : ℝ := ((Omega (sw F p q r s) d).card : ℝ) with hy
  set u : ℝ := (Zcount 1 F d : ℝ)
  set v : ℝ := (Zcount 1 (sw F p q r s) d : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have g2' := g2.trans (mul_le_mul_of_nonneg_right hi hx0)
  have g3' := g3.trans (mul_le_mul_of_nonneg_right hi hy0)
  have g4 : |v - u| ≤ C * (k / Fintype.card V) * (y + x) := g1.trans (by gcongr)
  have hq : 0 ≤ (k : ℝ) / Fintype.card V := by positivity
  have b1 := mul_nonneg hq hx0
  have b2 := mul_nonneg hq hy0
  rw [abs_le] at g4 ⊢
  constructor <;> linarith [g4.1, g4.2]

/-- **Corollary 7.6 as a ratio:** for large `N` one of the two families is empty only if both are, and otherwise
`| |Ω(F', d)| / |Ω(F, d)| - 1 | ≤ C k / N`. -/
theorem switch_all_ratio {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V) (p q r s : V), InRange κ c k F d X →
      Legal F p q r s →
      ((Omega (sw F p q r s) d).Nonempty ↔ (Omega F d).Nonempty) ∧
      ((Omega F d).Nonempty →
        |((Omega (sw F p q r s) d).card : ℝ) / (Omega F d).card - 1| ≤ C * (k / Fintype.card V)) := by
  obtain ⟨C, N₁, hC, h1⟩ := switch_all hκ hκ1 hc
  obtain ⟨N₂, -, h2⟩ := range_small hκ hκ1 hc 1 C (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨4 * C, max N₁ N₂, by positivity, fun {V} _ _ hN k F d X p q r s hH hL => ?_⟩
  obtain ⟨-, -, -, hs, -⟩ := h2 k _ ((le_max_right _ _).trans hN) hH.range
  have g := h1 ((le_max_left _ _).trans hN) k F d X p q r s hH hL
  set e := C * ((k : ℝ) / Fintype.card V) with he
  have he0 : 0 ≤ e := by positivity
  set x : ℝ := ((Omega F d).card : ℝ) with hx
  set y : ℝ := ((Omega (sw F p q r s) d).card : ℝ) with hy
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  obtain ⟨g1, g2⟩ := abs_le.1 g
  have b1 := mul_le_mul_of_nonneg_right hs (add_nonneg hy0 hx0)
  have b2 : x ≤ 3 * y := by linarith
  have b3 : y ≤ 3 * x := by linarith
  constructor
  · rw [← card_pos, ← card_pos]
    constructor
    · intro h
      have h' : 0 < y := Nat.cast_pos.2 h
      have : 0 < x := by linarith
      exact Nat.cast_pos.1 this
    · intro h
      have h' : 0 < x := Nat.cast_pos.2 h
      have : 0 < y := by linarith
      exact Nat.cast_pos.1 this
  · intro hne
    have hx1 : 0 < x := Nat.cast_pos.2 hne.card_pos
    rw [div_sub_one hx1.ne', abs_div, abs_of_pos hx1, div_le_iff₀ hx1]
    refine g.trans ?_
    calc e * (y + x) ≤ e * (3 * x + x) := by gcongr
      _ = _ := by rw [he]; ring

/-- The graph without the two edges, and the list with `1` added at the four points, are again in the range. -/
lemma InRange.strip {V : Type} [Fintype V] [DecidableEq V] {κ c : ℝ} {k : ℕ} {F : SimpleGraph V} {d : V → ℕ}
    {X : Finset V} (h : InRange κ c k F d X) (hk : 1 ≤ k) {p q r s : V} (hL : Legal F p q r s) :
    InRange κ (c + 4) k (strip F p q r s) (bumpTwo d p q r s) (X ∪ {p, q, r, s}) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨h.range.mono (by linarith), (setting_strip_bump h.setting hL).mono (by linarith), ?_, ?_⟩
  · have h1 : (X ∪ {p, q, r, s}).card ≤ X.card + 4 := (card_union_le _ _).trans (Nat.add_le_add_left card_le_four _)
    have h2 : ((X ∪ {p, q, r, s}).card : ℝ) ≤ X.card + 4 := by exact_mod_cast h1
    have h3 := h.few
    nlinarith [one_le_pow₀ hk1 (n := 2)]
  · have key : ∀ v ∉ X ∪ {p, q, r, s}, v ∉ X ∧ bumpTwo d p q r s v = d v := by
      intro v hv
      simp only [mem_union, mem_insert, mem_singleton, not_or] at hv
      refine ⟨hv.1, ?_⟩
      rw [bumpTwo_apply d (fresh_strip hL), ite_eq_right (by tauto), add_zero]
    intro u hu v hv
    rw [(key u hu).2, (key v hv).2, h.flat u (key u hu).1 v (key v hv).1]

/-- If `0 ≤ x - z ≤ e x` with `e ≤ 1/2`, then `0 ≤ log x - log z ≤ 2 e`. -/
lemma log_close {x z e : ℝ} (hx : 0 < x) (hz : z ≤ x) (he : e ≤ 1 / 2) (h : x - z ≤ e * x) :
    0 < z ∧ |Real.log x - Real.log z| ≤ 2 * e := by
  have h1 : (1 - e) * x ≤ z := by linarith
  have h2 : 0 < 1 - e := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) h1
  have h3 := Real.log_le_log hz0 hz
  have h4 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul h2.ne' hx.ne'] at h4
  have h5 := Real.one_sub_inv_le_log_of_pos h2
  have he0 : 0 ≤ e := by
    by_contra h6
    push Not at h6
    nlinarith
  have h6 : (1 - e)⁻¹ ≤ 1 + 2 * e := by
    rw [inv_le_iff_one_le_mul₀ h2]; nlinarith
  refine ⟨hz0, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **The switching ratio to second order for all packings:** if `Ω(F, d) ≠ ∅`, then the logarithm of
`|Ω(F', d)| / |Ω(F, d)|` is `-(t₃(F') - t₃(F)) / N` up to the error of Corollary 4.7 (ii). -/
theorem switch_all_log {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V) (p q r s : V), InRange κ c k F d X →
      Legal F p q r s → (Omega F d).Nonempty →
      |Real.log (((Omega (sw F p q r s) d).card : ℝ) / (Omega F d).card) -
          (-((t3 (sw F p q r s) : ℝ) - t3 F) / Fintype.card V)| ≤
        C * corError (strip F p q r s) (bumpTwo d p q r s) (2 * (c + 1)) := by
  obtain ⟨C, N₁, hC, h1⟩ := switch_log hκ hκ1 hc
  obtain ⟨N₂, h2⟩ := all_tests_large hκ hκ1 hc one_pos 2
  obtain ⟨N₃, hN₃, h3⟩ := range_small hκ hκ1 hc 1 1 one_pos
  obtain ⟨N₄, h4⟩ := all_tests_pos hκ hκ1 (show 1 ≤ c + 4 by linarith) one_pos
  obtain ⟨N₅, h5⟩ := setting_window hκ hκ1 (show 1 ≤ c + 1 by linarith)
  refine ⟨C + 4, max N₁ (max N₂ (max N₃ (max N₄ N₅))), by positivity,
    fun {V} _ _ hN k F d X p q r s hH hL hne => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  obtain ⟨-, hk, -, -, -⟩ := h3 k _ n3 hH.range
  have hN2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN₃.trans n3
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  -- a packing in `Ω(F, d)` is a packing in `Ω(F₀, d⁺)`
  have hne' : (Omega (strip F p q r s) (bumpTwo d p q r s)).Nonempty := by
    obtain ⟨P, hP⟩ := hne
    refine ⟨P, ((mem_host_two (fresh_strip hL)).1 ?_).1⟩
    rw [addTwo_strip hL]; exact hP
  have hz := h4 n4 k _ _ _ (hH.strip hk hL) hne'
  obtain ⟨z1, z2, z3⟩ := h1 n1 k F d p q r s hH.range hH.setting hL hz
  have hx : (0 : ℝ) < (Omega F d).card := by exact_mod_cast hne.card_pos
  have hy : (0 : ℝ) < (Omega (sw F p q r s) d).card := by exact_mod_cast z2.trans_le (Zcount_le 1 _ d)
  have hsm : ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  obtain ⟨-, l1⟩ := log_close hx (Nat.cast_le.2 (Zcount_le 1 F d)) hsm (h2 n2 k F d X hH)
  obtain ⟨-, l2⟩ := log_close hy (Nat.cast_le.2 (Zcount_le 1 _ d)) hsm (h2 n2 k _ d X (hH.sw hL))
  obtain ⟨hw, hh, -, -⟩ := h5 k _ _ n5 (hH.range.mono (by linarith)) (setting_strip_bump hH.setting hL)
  have hh1 : 1 ≤ meanDeg (bumpTwo d p q r s) := (Real.one_le_rpow (by linarith) (by positivity)).trans hw.lo
  have he : ((Fintype.card V : ℝ) ^ 2)⁻¹ ≤ corError (strip F p q r s) (bumpTwo d p q r s) (2 * (c + 1)) := by
    refine (LocalLaw.RealScale.inv_sq_le hh1 hw.one (strip F p q r s)).trans ?_
    rw [LocalLaw.corError_eq]
    exact le_add_of_nonneg_right (by positivity)
  have z1' : (0 : ℝ) < Zcount 1 F d := by exact_mod_cast z1
  have z2' : (0 : ℝ) < Zcount 1 (sw F p q r s) d := by exact_mod_cast z2
  rw [Real.log_div z2'.ne' z1'.ne'] at z3
  rw [Real.log_div hy.ne' hx.ne']
  rw [abs_le] at l1 l2 z3 ⊢
  constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, z3.1, z3.2]

/-- **Corollary 7.6 in the form of Section 9.** The constants `c > 0` and `A` are arbitrary, the list `d` is constant
outside `X`, and the four points only need the two edges and the two missing edges. -/
theorem switch_input : ∀ (κ c : ℝ), 0 < κ → κ < 1 / 100 → 0 < c → ∀ A : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℕ),
      N₀ ≤ Fintype.card V → ((Fintype.card V : ℝ) ^ κ / c ≤ k ∧ (k : ℝ) ≤ c * (Fintype.card V : ℝ) ^ κ) →
      ∀ (H H' : SimpleGraph V) (d : V → ℕ) (X : Finset V),
      maxForbDeg H ≤ A * k → maxForbDeg H' ≤ A * k →
      (∀ v, k ≤ d v + A ∧ d v ≤ k + A) → X.card ≤ A * k ^ 2 →
      (∀ u ∉ X, ∀ v ∉ X, d u = d v) →
      ∀ a b c e : V, H.Adj a b → H.Adj c e → a ≠ c → a ≠ e → b ≠ c → b ≠ e →
      ¬H.Adj a c → ¬H.Adj b e → H' = StsV4.Gap.repl H a b c e →
      |((Omega H' d).card : ℝ) - (Omega H d).card| ≤
        C * ((k : ℝ) / Fintype.card V) * ((Omega H d).card + ((Omega H' d).card : ℝ)) := by
  intro κ c hκ hκ1 hc A
  obtain ⟨C, N₀, hC, h⟩ := switch_all hκ hκ1 (show 1 ≤ max 1 (max c A) from le_max_left _ _)
  refine ⟨C, hC, N₀, fun {V} _ _ k hN hR H H' d X hF _ hd hX hflat p q r s h1 h2 h3 _ _ h4 h5 h6 h7 => ?_⟩
  set m : ℝ := max 1 (max c A) with hm
  have m1 : c ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : (A : ℝ) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hH : InRange κ m k H d X := by
    refine ⟨⟨?_, hR.2.trans (by gcongr)⟩, ⟨fun v => ?_, fun v => ?_⟩, ?_, hflat⟩
    · have h8 := (div_le_iff₀ hc).1 hR.1
      calc _ ≤ (k : ℝ) * c := h8
        _ ≤ m * k := by rw [mul_comm]; gcongr
    · have h8 : (forbDeg H v : ℝ) ≤ A * k := by exact_mod_cast (forbDeg_le_max H v).trans hF
      exact h8.trans (by gcongr)
    · obtain ⟨h8, h9⟩ := hd v
      have h8' : (k : ℝ) ≤ d v + A := by exact_mod_cast h8
      have h9' : (d v : ℝ) ≤ k + A := by exact_mod_cast h9
      rw [abs_le]; constructor <;> linarith
    · have h8 : (X.card : ℝ) ≤ A * k ^ 2 := by exact_mod_cast hX
      exact h8.trans (by gcongr)
  have hL : Legal H p q r s := Legal.of h1 h2 h3 h4 h5 h6
  have g := h hN k H d X p q r s hH hL
  have e : sw H p q r s = H' := h7.symm
  rw [e] at g
  rw [add_comm ((Omega H d).card : ℝ)]
  exact g

/-! ### The local law on all of `Ω(F, d)` -/

/-- **The full-space local law.** Let `F` and `d` be as in Proposition 7.1, and suppose that `Ω(F, d) ≠ ∅`. Under the
uniform law on **all** of `Ω(F, d)` every prescription of size at most `B` satisfies
`ℙ(S) = M̂(S) + O(w(S) ε_*)`, where `ε_* = X Δ / (h N) + (h / N)²` with the constant `X = 2 c`. For incompatible
prescriptions both sides are `0`. -/
theorem full_local_law {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (B : ℕ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (X : Finset V), InRange κ c k F d X → (Omega F d).Nonempty →
      ∀ S : Prescription V, S.size ≤ B →
        |StsV4.Local.prob F (Omega F d) S - Mhat F d S| ≤ C * (w F d S * epsStar F d (2 * c)) := by
  obtain ⟨N₁, h1⟩ := setting_window hκ hκ1 hc
  obtain ⟨N₂, h2⟩ := local_law (half_pos hκ) one_pos (4 * c) B
  obtain ⟨N₃, h3⟩ := all_tests_large hκ hκ1 hc one_pos (B + 2)
  obtain ⟨N₄, h4⟩ := all_tests_pos hκ hκ1 hc one_pos
  refine ⟨|lawBound (κ / 2) (4 * c) B| + 1, max N₁ (max N₂ (max N₃ (max N₄ 1))), by positivity,
    fun {V} _ _ hN k F d X hH hne S hS => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  by_cases hcomp : Compatible F S
  swap
  · rw [prob_of_not_compatible (Subset.refl _) hcomp, LocalLaw.Mhat_zero hcomp, w, ite_eq_right hcomp]; simp
  rw [w, ite_eq_left hcomp]
  obtain ⟨hw, -, -, -⟩ := h1 k F d n1 hH.range hH.setting
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast n5
  have hh1 : 1 ≤ meanDeg d := (Real.one_le_rpow hN1 (by positivity)).trans hw.lo
  have hz := h4 n4 k F d X hH hne
  have g1 := h2 n2 hw hz S hS
  have g2 := StsV4.Host.prob_sub_le F (calZ_subset 1 F d) (card_pos.1 hz) S
  have hc0 : (0 : ℝ) < (Omega F d).card := by exact_mod_cast hne.card_pos
  have g3 : (((Omega F d).card : ℝ) - (calZ 1 F d).card) / (Omega F d).card ≤ ((Fintype.card V : ℝ) ^ (B + 2))⁻¹ := by
    rw [div_le_iff₀ hc0]; exact h3 n3 k F d X hH
  have g4 : ((Fintype.card V : ℝ) ^ (B + 2))⁻¹ ≤ weight (meanDeg d) S * epsStar F d (2 * c) := by
    rw [pow_add, mul_inv]
    exact mul_le_mul (StsV4.Host.weight_ge hN1 hh1 B hS) (LocalLaw.RealScale.inv_sq_le hh1 hw.one F)
      (by positivity) (weight_nonneg (by linarith) S)
  have g5 : 0 ≤ weight (meanDeg d) S * epsStar F d (2 * c) := (by positivity : (0 : ℝ) ≤ _).trans g4
  calc |StsV4.Local.prob F (Omega F d) S - Mhat F d S| ≤ |StsV4.Local.prob F (Omega F d) S - StsV4.Local.prob F (calZ 1 F d) S| +
        |StsV4.Local.prob F (calZ 1 F d) S - Mhat F d S| := abs_sub_le _ _ _
    _ ≤ weight (meanDeg d) S * epsStar F d (2 * c) +
        |lawBound (κ / 2) (4 * c) B| * (weight (meanDeg d) S * epsStar F d (2 * c)) :=
        add_le_add (g2.trans (g3.trans g4)) (g1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) g5))
    _ = _ := by ring

/-! ### Section 5 without hypotheses -/

section Pinning

open TdHost.Pinning (EmptyTestsInput EmptyLocalLawInput Band)

/-- The window (5.1) is contained in the assumptions (3.1) for the empty graph. -/
lemma pinning_regime {κ ε c : ℝ} {D N : ℕ} {d : Fin N → ℕ} (hε : 0 < ε) (hc : 1 ≤ c) (hN : 1 ≤ N)
    (h : TdHost.Pinning.Window κ ε c D d) : Regime κ c (⊥ : SimpleGraph (Fin N)) d := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨by rw [Fintype.card_fin]; omega, ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [h.mean, Fintype.card_fin]; exact h.lo
  · rw [h.mean, Fintype.card_fin]
    exact h.hi.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  · rw [forbDeg_bot, Nat.cast_zero]
    exact mul_nonneg (by linarith) (meanDeg_nonneg d)
  · rw [h.mean, Fintype.card_fin]; exact h.win v

/-- **The first input of Section 5** is Lemma 3.3. -/
theorem empty_tests_input : EmptyTestsInput where
  tests := by
    intro κ ε c hκ hε hc K
    obtain ⟨C, hC, h⟩ := empty_tests_ratio hκ c one_pos K
    refine ⟨C, 1, hC.le, fun N hN D d hw hne => ?_⟩
    have g := (h d (pinning_regime hε hc hN hw) hne).1
    rw [Fintype.card_fin, div_eq_mul_inv C] at g
    linarith

/-- For the empty graph `M̂` is the approximate law of `StsV4`. -/
lemma Mhat_bot {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) (S : Prescription V) :
    Mhat ⊥ d S = hatMainTerm d S := by
  classical
  have h1 : LocalLaw.edges (⊥ : SimpleGraph V) = ∅ := by
    ext e
    induction e with | _ u v => simp [LocalLaw.mem_edges]
  have h2 : StsV4.Pinning.tri (∅ : Finset (Sym2 V)) = 0 := by
    rw [StsV4.Pinning.tri, card_eq_zero, filter_eq_empty_iff]
    intro b hb h
    obtain ⟨u, v, x, huv, -, -, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hb).2
    have he := h (show s(u, v) ∈ pairsOf {u, v, x} by simp [huv])
    simp at he
  have h3 : LocalLaw.correction ⊥ S = 0 := by
    rw [LocalLaw.correction, ← LocalLaw.tri_eq, h1, h2, union_empty, StsV4.Pinning.triangles_eq]
    simp
  rw [Mhat, LocalLaw.rawPsi, h3, add_zero, hatMainTerm]

/-- **The second input of Section 5** is Theorem 4.1 for the empty graph. -/
theorem empty_local_law_input : EmptyLocalLawInput where
  law := by
    intro κ ε c hκ hε hc
    obtain ⟨N₀, h⟩ := local_law hκ one_pos c 3
    refine ⟨|lawBound κ c 3|, max N₀ 3, abs_nonneg _, fun N hN D d hw hz S hS _ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hN
    have hR := pinning_regime hε hc (by omega) hw
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN.2
    have hh1 : 1 ≤ meanDeg d := by
      refine le_trans (Real.one_le_rpow ?_ hκ.le) hR.lo
      rw [Fintype.card_fin]; linarith
    have hlog : 1 ≤ Real.log (Fintype.card (Fin N)) := by
      rw [Fintype.card_fin, Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h1 : 1 ≤ √(meanDeg d * Real.log (Fintype.card (Fin N))) := Real.one_le_sqrt.2 (by nlinarith)
    have hW : Window κ c (⊥ : SimpleGraph (Fin N)) d (c * √(meanDeg d * Real.log (Fintype.card (Fin N)))) := by
      refine ⟨hR.lo, hR.hi, ?_, by nlinarith, hR.dev, le_rfl⟩
      rw [maxForbDeg_bot, Nat.cast_zero]
      exact mul_nonneg (by linarith) (meanDeg_nonneg d)
    have g := h (by rw [Fintype.card_fin]; exact hN.1) hW hz S hS
    have e : epsStar (⊥ : SimpleGraph (Fin N)) d (c * √(meanDeg d * Real.log (Fintype.card (Fin N)))) =
        (meanDeg d / N) ^ 2 := by
      rw [epsStar, maxForbDeg_bot, Nat.cast_zero, mul_zero, zero_div, zero_add, Fintype.card_fin]
    rw [Mhat_bot, e] at g
    exact g.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (weight_nonneg (by linarith) S) (by positivity)))

/-- **The local law on all of `Ω(∅, d)`** in the range of Section 5, for prescriptions of size at most three. -/
theorem empty_full_law {κ ε c : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Band κ ε c d → (Omega ⊥ d).Nonempty →
      ∀ S : Prescription (Fin N), S.size ≤ 3 → Compatible ⊥ S →
      |StsV4.Local.prob ⊥ (Omega ⊥ d) S - hatMainTerm d S| ≤ C * (weight (meanDeg d) S * (meanDeg d / N) ^ 2) :=
  TdHost.Pinning.full_law empty_tests_input empty_local_law_input hκ hε hc

/-- **Theorem 5.1 (pinning), without hypotheses:** existence, and the uniform relative error. -/
theorem pinning_ratio {κ ε c : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ ξ > (0 : ℝ), ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), TdHost.Pinning.Window κ ε c D d →
      (Omega ⊥ d).Nonempty ∧
      PalomarStsV4.degreeProb N (TdHost.Pinning.level N D) d =
        (Omega ⊥ d).card / (StsV4.partialStsCount N (TdHost.Pinning.level N D) : ℝ) ∧
      |PalomarStsV4.degreeProb N (TdHost.Pinning.level N D) d / TdHost.Pinning.pinFormula D d - 1| ≤ ξ :=
  TdHost.Pinning.theorem_5_1 empty_tests_input empty_local_law_input hκ hε hc

/-- **Theorem 5.1 as a formula for `|Ω(∅, d)|`, without hypotheses.** -/
theorem pinning_count {κ ε c : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ ξ > (0 : ℝ), ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), TdHost.Pinning.Window κ ε c D d →
      (Omega ⊥ d).Nonempty ∧ ∃ θ : ℝ, |θ| ≤ ξ ∧
      (Omega ⊥ d).card / (StsV4.partialStsCount N (TdHost.Pinning.level N D) : ℝ) =
        (1 + θ) * 2 ^ (N - 1) * (D.factorial / ((N : ℝ) ^ D * ∏ i, ((d i).factorial : ℝ))) *
          Real.exp (((D : ℝ) / N + 1) / 4 - degVar d / (4 * N) -
            degVar d ^ 2 / (4 * N ^ 2 * ((D : ℝ) / N) ^ 2)) :=
  TdHost.Pinning.pinning empty_tests_input empty_local_law_input hκ hε hc

/-- The input of Theorem 1.3 (a) from Section 5, without hypotheses. -/
theorem pinning_input : TdHost.PinningInput :=
  TdHost.Pinning.toPinningInput empty_tests_input empty_local_law_input

end Pinning

end TdHost.AllTests
end

/-! ### Axioms

The build fails if one of these theorems depends on anything but the three standard axioms. -/

/-- info: 'TdHost.AllTests.range_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.range_scale

/-- info: 'TdHost.AllTests.smoothing_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.smoothing_input

/-- info: 'TdHost.AllTests.local_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.local_law

/-- info: 'TdHost.AllTests.crude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.crude_bound

/-- info: 'TdHost.AllTests.one_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.one_pair

/-- info: 'TdHost.AllTests.switch_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_law

/-- info: 'TdHost.AllTests.switch_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_counts

/-- info: 'TdHost.AllTests.switch_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_log

/-- info: 'TdHost.AllTests.restricted_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.restricted_lipschitz

/-- info: 'TdHost.AllTests.restricted_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.restricted_moments

/-- info: 'TdHost.AllTests.restricted_moments_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.restricted_moments_small

/-- info: 'TdHost.AllTests.bijection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.bijection

/-- info: 'TdHost.AllTests.deletionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.deletionEquiv

/-- info: 'TdHost.AllTests.dataEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.dataEquiv

/-- info: 'TdHost.AllTests.pal_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pal_admissible

/-- info: 'TdHost.AllTests.tupleSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.tupleSystem

/-- info: 'TdHost.AllTests.pairMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pairMoments

/-- info: 'TdHost.AllTests.sampling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.sampling

/-- info: 'TdHost.AllTests.group_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.group_density

/-- info: 'TdHost.AllTests.coloured_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.coloured_mean

/-- info: 'TdHost.AllTests.coloured_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.coloured_event

/-- info: 'TdHost.AllTests.pattern_setup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pattern_setup

/-- info: 'TdHost.AllTests.coloured_mean_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.coloured_mean_pattern

/-- info: 'TdHost.AllTests.coloured_event_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.coloured_event_pattern

/-- info: 'TdHost.AllTests.gmean_restr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.gmean_restr

/-- info: 'TdHost.AllTests.failed_test_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.failed_test_survives

/-- info: 'TdHost.AllTests.joint_rare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.joint_rare

/-- info: 'TdHost.AllTests.all_tests_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.all_tests_large

/-- info: 'TdHost.AllTests.all_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.all_tests

/-- info: 'TdHost.AllTests.all_tests_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.all_tests_ratio

/-- info: 'TdHost.AllTests.all_tests_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.all_tests_pos

/-- info: 'TdHost.AllTests.switch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_all

/-- info: 'TdHost.AllTests.switch_all_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_all_ratio

/-- info: 'TdHost.AllTests.switch_all_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_all_log

/-- info: 'TdHost.AllTests.switch_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.switch_input

/-- info: 'TdHost.AllTests.full_local_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.full_local_law

/-- info: 'TdHost.AllTests.empty_tests_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.empty_tests_input

/-- info: 'TdHost.AllTests.empty_local_law_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.empty_local_law_input

/-- info: 'TdHost.AllTests.empty_full_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.empty_full_law

/-- info: 'TdHost.AllTests.pinning_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pinning_ratio

/-- info: 'TdHost.AllTests.pinning_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pinning_count

/-- info: 'TdHost.AllTests.pinning_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.AllTests.pinning_input

end
