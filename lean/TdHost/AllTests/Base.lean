module

public import TdHost.Tests
public import TdHost.LocalLaw
public import StsV4.Host.Coloured

/-!
# Section 7. The range, and Section 4 without hypotheses

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

* `range_scale`, `range_small`: consequences of `k ≍ N^κ` for `0 < κ < 1/100`.
* `smoothing_input`: Lemma 3.2 in the form used by Section 4.
* `local_law`, `crude_bound`, `one_pair`, `switch_law`: Theorem 4.1, Lemma 4.4, Corollary 4.6 and Corollary 4.7.
* `switch_counts`, `switch_log`: Corollary 4.7 in the range of Section 7.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.AllTests

open Finset StsV4.Local StsV4.Local.Prescription
open StsV4.Host (Range Setting Scale expo Legal strip sw bumpTwo)
open TdHost.LocalLaw (Window SmoothingInput epsStar corError Mhat freeProb pairCoeff lawBound power links
  switchConst logConst)
open TdHost.LocalLaw.RealScale (inputConst smoothPower)

/-! ### The range -/

/-- For large `N` the scale `t = k^{1/20}` is as large as we like, and `4 k^100 ≤ N`. -/
theorem range_scale {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ k N : ℕ, N₀ ≤ N → Range κ c k N →
      Scale (expo κ) ((k : ℝ) ^ (1 / 20 : ℝ)) k N ∧ T ≤ (k : ℝ) ^ (1 / 20 : ℝ) ∧ 4 * k ^ 100 ≤ N := by
  set T' := max (max T 1) c with hT'
  have hT1 : 1 ≤ T' := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : 0 < T' := by linarith
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  have htend' : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - κ * 100)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((htend.eventually_ge_atTop (c * T' ^ 20)).and
    (htend'.eventually_ge_atTop (4 * c ^ 100)))
  refine ⟨max N₁ 1, fun k N hN h => ?_⟩
  obtain ⟨h1, h1'⟩ := hN₁ N ((le_max_left _ _).trans hN)
  have hkT : T' ^ 20 ≤ k := le_of_mul_le_mul_left (h1.trans h.lo) (by linarith)
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hkT
  have hk1 : (1 : ℝ) ≤ k := (one_le_pow₀ hT1).trans hkT
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  have htk : t ^ 20 = k := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have ht0 : 0 < t := Real.rpow_pos_of_pos hk0 _
  have hTt : T' ≤ t := by
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) ht0.le ?_
    rw [htk]; exact hkT
  have hck : c ≤ k := by
    calc c ≤ T' := le_max_right _ _
      _ = T' ^ 1 := (pow_one _).symm
      _ ≤ T' ^ 20 := pow_le_pow_right₀ hT1 (by norm_num)
      _ ≤ k := hkT
  have hpow : 4 * (k : ℝ) ^ 100 ≤ N := by
    calc 4 * (k : ℝ) ^ 100 ≤ 4 * (c * (N : ℝ) ^ κ) ^ 100 := by gcongr; exact h.hi
      _ = 4 * c ^ 100 * (N : ℝ) ^ (κ * 100) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hN0.le, mul_assoc]; norm_num
      _ ≤ (N : ℝ) ^ (1 - κ * 100) * (N : ℝ) ^ (κ * 100) := by gcongr
      _ = N := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
  refine ⟨⟨hT1.trans hTt, htk, ?_, ?_⟩, ((le_max_left _ _).trans (le_max_left _ _)).trans hTt,
    by exact_mod_cast hpow⟩
  · calc t ^ 100 = (k : ℝ) ^ 5 := by rw [← htk, ← pow_mul]
      _ ≤ (k : ℝ) ^ 100 := pow_le_pow_right₀ hk1 (by norm_num)
      _ ≤ N := by linarith [show (0 : ℝ) ≤ (k : ℝ) ^ 100 by positivity]
  · have h2 : (N : ℝ) ^ κ ≤ (k : ℝ) ^ (2 : ℝ) := by
      refine h.lo.trans ?_
      rw [Real.rpow_two, sq]; gcongr
    have h3 : (N : ℝ) = ((N : ℝ) ^ κ) ^ (1 / κ) := by
      rw [← Real.rpow_mul hN0.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
    calc (N : ℝ) = ((N : ℝ) ^ κ) ^ (1 / κ) := h3
      _ ≤ ((k : ℝ) ^ (2 : ℝ)) ^ (1 / κ) := Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = (k : ℝ) ^ (2 / κ) := by rw [← Real.rpow_mul hk0.le]; congr 1; ring
      _ ≤ (k : ℝ) ^ ((expo κ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (Nat.le_ceil _)
      _ = t ^ (20 * expo κ) := by rw [Real.rpow_natCast, pow_mul, htk]

/-- In the range `k ≍ N^κ` the number `k` is large, and `k / N`, `k³ / N` are small. -/
theorem range_small {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) (T C : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ k N : ℕ, N₀ ≤ N → Range κ c k N →
      T ≤ k ∧ 1 ≤ k ∧ 4 * k ^ 100 ≤ N ∧ C * ((k : ℝ) / N) ≤ ε ∧ C * ((k : ℝ) ^ 3 / N) ≤ ε := by
  obtain ⟨N₀, h⟩ := range_scale hκ hκ1 hc (max T (max 1 (|C| / ε)))
  refine ⟨max N₀ 2, le_max_right _ _, fun k N hN hR => ?_⟩
  obtain ⟨hs, hT, hpow⟩ := h k N ((le_max_left _ _).trans hN) hR
  set t := (k : ℝ) ^ (1 / 20 : ℝ) with ht
  simp only [max_le_iff] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  have h0 : 0 < t := hs.pos
  have hNp := hs.N_pos
  have htk : t ≤ k := by rw [← hs.pow]; exact le_self_pow₀ h2 (by norm_num)
  have h4 : |C| / t ≤ ε := by rwa [div_le_iff₀ h0, mul_comm, ← div_le_iff₀ hε]
  have key : ∀ y : ℝ, 0 ≤ y → y * t ≤ N → C * (y / N) ≤ ε := by
    intro y hy h5
    refine le_trans ?_ h4
    have h6 : y / N ≤ 1 / t := by rw [div_le_div_iff₀ hNp h0]; linarith
    calc C * (y / N) ≤ |C| * (y / N) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1 / t) := by gcongr
      _ = _ := by ring
  refine ⟨h1.trans htk, by exact_mod_cast h2.trans htk, hpow, key _ (Nat.cast_nonneg _) ?_,
    key _ (by positivity) ?_⟩
  · refine le_trans ?_ hs.lo
    rw [← hs.pow]
    calc t ^ 20 * t = t ^ 21 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)
  · refine le_trans ?_ hs.lo
    rw [← hs.pow]
    calc (t ^ 20) ^ 3 * t = t ^ 61 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)

/-- The lists of Section 7 are in the ranges of Sections 3 and 4, with the constant deviation bound `2 c`. -/
theorem setting_window {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (k : ℕ) (F : SimpleGraph V) (d : V → ℕ), N₀ ≤ Fintype.card V →
      Range κ c k (Fintype.card V) → Setting c k F d →
      Window (κ / 2) (4 * c) F d (2 * c) ∧ (k : ℝ) / 2 ≤ meanDeg d ∧ meanDeg d ≤ 2 * k ∧
        |meanDeg d - k| ≤ c := by
  obtain ⟨N₀, hN₀, h⟩ := range_small hκ hκ1 hc (4 * c) 1 one_pos
  refine ⟨N₀, fun {V} _ k F d hN hR hS => ?_⟩
  obtain ⟨h1, -, hpow, -, -⟩ := h k _ hN hR
  have hk4 : (4 : ℝ) ≤ k := by linarith
  have hpow' : (k : ℝ) ^ 100 ≤ Fintype.card V := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans hpow
  have hNk : (k : ℝ) ≤ Fintype.card V := (le_self_pow₀ (by linarith) (by norm_num)).trans hpow'
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  have hm := abs_meanDeg_sub_le (by exact_mod_cast hN0) hS.deg
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  set h := meanDeg d with hh
  have hlo : (k : ℝ) / 2 ≤ h := by linarith
  have hhi : h ≤ 2 * k := by linarith
  have h2 : 2 ≤ h := by linarith
  have hlog : 1 ≤ Real.log (Fintype.card V) := by
    rw [Real.le_log_iff_exp_le hN0]; linarith [Real.exp_one_lt_d9]
  have hdev : ∀ v, |(d v : ℝ) - h| ≤ 2 * c := fun v => by
    obtain ⟨a1, a2⟩ := abs_le.1 (hS.deg v)
    rw [abs_le]; constructor <;> linarith
  refine ⟨⟨?_, ?_, ?_, by linarith, hdev, ?_⟩, hlo, hhi, hm⟩
  · have a1 : (Fintype.card V : ℝ) ^ (κ / 2) = √((Fintype.card V : ℝ) ^ κ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]; ring_nf
    refine le_trans ?_ hlo
    rw [a1]
    refine Real.sqrt_le_iff.2 ⟨by positivity, hR.lo.trans ?_⟩
    nlinarith
  · refine hhi.trans ?_
    have a1 : ((2 : ℝ) * k) ^ 3 ≤ Fintype.card V := by
      refine le_trans ?_ hpow'
      calc ((2 : ℝ) * k) ^ 3 ≤ ((k : ℝ) * k) ^ 3 := by gcongr; linarith
        _ = (k : ℝ) ^ 6 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (2 : ℝ) * k = ((2 * (k : ℝ)) ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) a1 (by norm_num)
  · have a1 : (maxForbDeg F : ℝ) ≤ c * k := by
      have a2 : maxForbDeg F ≤ ⌊c * k⌋₊ := maxForbDeg_le_iff.2 fun v => Nat.le_floor (hS.forb v)
      exact (Nat.cast_le.2 a2).trans (Nat.floor_le (by positivity))
    refine a1.trans ?_
    nlinarith
  · have a1 : 1 ≤ √(h * Real.log (Fintype.card V)) := Real.one_le_sqrt.2 (by nlinarith)
    nlinarith

/-! ### Section 4 without hypotheses -/

section LocalLaw

lemma window_regime {V : Type} [Fintype V] {κ c X : ℝ} {F : SimpleGraph V} {d : V → ℕ}
    (hN : 0 < Fintype.card V) (h : Window κ c F d X) : Regime κ c F d :=
  ⟨hN, h.lo, h.hi, fun v => (Nat.cast_le.2 (forbDeg_le_max F v)).trans h.forb,
    fun v => (h.dev v).trans h.cap⟩

/-- **Lemma 3.2 as the input of Section 4.** -/
theorem smoothing_input {κ₀ a a' : ℝ} (hκ : 0 < κ₀) (C₀ : ℝ) (ha : 0 < a) (haa : a ≤ a') (K : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ₀ C₀ F d X → SmoothingInput a a' F d K 1 := by
  obtain ⟨C, hC, H⟩ := TdHost.smoothing hκ C₀ ha haa (K + 1)
  refine ⟨max 1 ⌈C⌉₊, fun {V} _ _ F d X hn h => ?_⟩
  have h1 : 0 < Fintype.card V := (le_max_left _ _).trans hn
  have h2 : C ≤ Fintype.card V := (Nat.le_ceil C).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  exact SmoothingInput.of_smoothing haa hC h2 (H F d (window_regime h1 h)).2

/-- **Theorem 4.1** (the local law on `𝒵_a(F, d)`), without hypotheses. -/
theorem local_law {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → 0 < Zcount a F d → ∀ S : Prescription V, S.size ≤ B →
      |prob F (calZ a F d) S - Mhat F d S| ≤ lawBound κ c B * (weight (meanDeg d) S * epsStar F d X) := by
  obtain ⟨N₁, h1⟩ := LocalLaw.local_law hκ ha c B
  obtain ⟨N₂, h2⟩ := smoothing_input hκ c (half_pos ha) (half_le_self ha.le) (power κ B)
  exact ⟨max N₁ N₂, fun hn h => h1 ((le_max_left _ _).trans hn) h (h2 ((le_max_right _ _).trans hn) h)⟩

/-- **Lemma 4.4** (the crude bound), without hypotheses. -/
theorem crude_bound {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → 0 < Zcount a F d → ∀ S : Prescription V, S.size ≤ B →
      prob F (calZ a F d) S ≤ inputConst (max 1 c) B * weight (meanDeg d) S := by
  obtain ⟨N₁, h1⟩ := LocalLaw.crude_bound hκ ha c B
  obtain ⟨N₂, h2⟩ := smoothing_input hκ c (half_pos ha) (half_le_self ha.le) (smoothPower (links κ) B)
  exact ⟨max N₁ N₂, fun hn h => h1 ((le_max_left _ _).trans hn) h (h2 ((le_max_right _ _).trans hn) h)⟩

/-- **Corollary 4.6** (one pair), without hypotheses. -/
theorem one_pair {κ a : ℝ} (hκ : 0 < κ) (ha : 0 < a) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → 0 < Zcount a F d → ∀ i j, i ≠ j → ¬F.Adj i j →
      |freeProb a F d i j - (d i : ℝ) * d j / degSum d * (1 + pairCoeff F i j / Fintype.card V)| ≤
        (d i : ℝ) * d j / degSum d * ((4 * |lawBound κ c 1| + 7) * corError F d X) := by
  obtain ⟨N₁, h1⟩ := LocalLaw.one_pair hκ ha c
  obtain ⟨N₂, h2⟩ := smoothing_input hκ c (half_pos ha) (half_le_self ha.le) (power κ 1)
  exact ⟨max N₁ N₂, fun hn h => h1 ((le_max_left _ _).trans hn) h (h2 ((le_max_right _ _).trans hn) h)⟩

/-- **Corollary 4.7** (switching the forbidden graph on `𝒵_1`), without hypotheses. `F'` arises from `F` by the
replacement of the edges `pq, uv` by the pairs `pu, qv`. -/
theorem switch_law {κ : ℝ} (hκ : 0 < κ) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ}
      {p q u v : V}, N₀ ≤ Fintype.card V → Legal F p q u v →
      Window κ c (strip F p q u v) (bumpTwo d p q u v) X →
      |(Zcount 1 (sw F p q u v) d : ℝ) - Zcount 1 F d| ≤
        2 * switchConst κ c * (meanDeg (bumpTwo d p q u v) / Fintype.card V) *
          (Zcount 1 (sw F p q u v) d + (Zcount 1 F d : ℝ)) ∧
      (0 < Zcount 1 (strip F p q u v) (bumpTwo d p q u v) → 0 < Zcount 1 F d ∧ 0 < Zcount 1 (sw F p q u v) d ∧
        |Real.log ((Zcount 1 (sw F p q u v) d : ℝ) / Zcount 1 F d) -
          (-((t3 (sw F p q u v) : ℝ) - t3 F) / Fintype.card V)| ≤
          (2 * logConst κ c + 16) * corError (strip F p q u v) (bumpTwo d p q u v) X) := by
  obtain ⟨N₁, h1⟩ := LocalLaw.switch_law hκ c
  obtain ⟨N₂, h2⟩ := smoothing_input hκ c (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 2 by norm_num) 4
  obtain ⟨N₃, h3⟩ := smoothing_input hκ c (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    (power κ 2)
  refine ⟨max N₁ (max N₂ N₃), fun {V} _ _ F d X p q u v hn hl h => ?_⟩
  simp only [max_le_iff] at hn
  exact h1 hn.1 hl h (h2 hn.2.1 h) (h3 hn.2.2 h)

end LocalLaw

/-! ### Switching in the range of Section 7 -/

lemma setting_strip_bump {V : Type} [Fintype V] [DecidableEq V] {c : ℝ} {k : ℕ} {F : SimpleGraph V} {d : V → ℕ}
    {p q r s : V} (hS : Setting c k F d) (hL : Legal F p q r s) :
    Setting (c + 1) k (strip F p q r s) (bumpTwo d p q r s) :=
  StsV4.Host.setting_bumpTwo (StsV4.Host.setting_strip hS) (StsV4.Host.fresh_strip hL)

/-- **Corollary 4.7 (i) for `d_v = k + O(1)`:** a switching of `F` changes `Z_1(F, d)` by a factor `1 + O(k / N)`. -/
theorem switch_counts {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → Legal F p q r s →
      |(Zcount 1 (sw F p q r s) d : ℝ) - Zcount 1 F d| ≤
        C * (k / Fintype.card V) * (Zcount 1 (sw F p q r s) d + Zcount 1 F d) := by
  obtain ⟨N₁, h1⟩ := setting_window hκ hκ1 (show 1 ≤ c + 1 by linarith)
  obtain ⟨N₂, h2⟩ := switch_law (half_pos hκ) (4 * (c + 1))
  set S := switchConst (κ / 2) (4 * (c + 1)) with hSd
  have hS0 : 0 ≤ S := LocalLaw.switch_nonneg _ _
  refine ⟨4 * S, max N₁ N₂, by positivity, fun {V} _ _ hN k F d p q r s hR hS hL => ?_⟩
  obtain ⟨g1, -, g2, -⟩ := h1 k _ _ ((le_max_left _ _).trans hN) (hR.mono (by linarith)) (setting_strip_bump hS hL)
  refine (h2 ((le_max_right _ _).trans hN) hL g1).1.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc 2 * S * (meanDeg (bumpTwo d p q r s) / Fintype.card V) ≤ 2 * S * (2 * k / Fintype.card V) := by gcongr
    _ = _ := by ring

/-- **Corollary 4.7 (ii) for `d_v = k + O(1)`:** the logarithm of the ratio is `-(t₃(F') - t₃(F)) / N` up to
`O((k / N)² + 1 / N)`. -/
theorem switch_log {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 100) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (k : ℕ) (F : SimpleGraph V) (d : V → ℕ) (p q r s : V), Range κ c k (Fintype.card V) →
      Setting c k F d → Legal F p q r s → 0 < Zcount 1 (strip F p q r s) (bumpTwo d p q r s) →
      0 < Zcount 1 F d ∧ 0 < Zcount 1 (sw F p q r s) d ∧
      |Real.log ((Zcount 1 (sw F p q r s) d : ℝ) / Zcount 1 F d) -
          (-((t3 (sw F p q r s) : ℝ) - t3 F) / Fintype.card V)| ≤
        C * corError (strip F p q r s) (bumpTwo d p q r s) (2 * (c + 1)) := by
  obtain ⟨N₁, h1⟩ := setting_window hκ hκ1 (show 1 ≤ c + 1 by linarith)
  obtain ⟨N₂, h2⟩ := switch_law (half_pos hκ) (4 * (c + 1))
  have h0 : 0 ≤ logConst (κ / 2) (4 * (c + 1)) :=
    add_nonneg (by positivity) (LocalLaw.err_nonneg _ _)
  refine ⟨2 * logConst (κ / 2) (4 * (c + 1)) + 16, max N₁ N₂, by positivity,
    fun {V} _ _ hN k F d p q r s hR hS hL hz => ?_⟩
  obtain ⟨g1, -, -, -⟩ := h1 k _ _ ((le_max_left _ _).trans hN) (hR.mono (by linarith)) (setting_strip_bump hS hL)
  exact (h2 ((le_max_right _ _).trans hN) hL g1).2 hz

end TdHost.AllTests
end
end
