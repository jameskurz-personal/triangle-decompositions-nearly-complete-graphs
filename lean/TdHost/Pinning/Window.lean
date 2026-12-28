module

public import TdHost.Defs
public import StsV4.Pinning.Ratio
public import StsV4.Host.Law

/-!
# Section 5. The window and transfer to the full packing law

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open StsV4.Pinning.Concentration (Hyp card_of_mem_host freeDeg_bot)

variable {κ ε c : ℝ} {N D : ℕ}

/-- The scale and pointwise bounds with independent lower and upper exponents. -/
structure Band (κ ε c : ℝ) {N : ℕ} (d : Fin N → ℕ) : Prop where
  lo : (N : ℝ) ^ κ ≤ meanDeg d
  hi : meanDeg d ≤ (N : ℝ) ^ (1 / 3 - ε)
  win : ∀ i, |(d i : ℝ) - meanDeg d| ≤ c * √(meanDeg d * Real.log N)

/-- Equation (5.1), with D given explicitly and I = (N(N−1)−D)/6. -/
structure Window (κ ε c : ℝ) (D : ℕ) {N : ℕ} (d : Fin N → ℕ) : Prop where
  total : ∑ i, d i = D
  parity : ∀ i, d i % 2 = (N - 1) % 2
  six : 6 ∣ N * (N - 1) - D
  lo : (N : ℝ) ^ κ ≤ (D : ℝ) / N
  hi : (D : ℝ) / N ≤ (N : ℝ) ^ (1 / 3 - ε)
  win : ∀ i, |(d i : ℝ) - (D : ℝ) / N| ≤ c * √((D : ℝ) / N * Real.log N)

lemma Window.mean {d : Fin N → ℕ} (w : Window κ ε c D d) :
    meanDeg d = (D : ℝ) / N := by
  rw [meanDeg, Fintype.card_fin, degSum, ← Nat.cast_sum, w.total]

lemma Window.band {d : Fin N → ℕ} (w : Window κ ε c D d) : Band κ ε c d := by
  constructor
  · rw [w.mean]; exact w.lo
  · rw [w.mean]; exact w.hi
  · rw [w.mean]; exact w.win

lemma Band.window {d : Fin N → ℕ} (w : Band κ ε c d) (hne : (Omega ⊥ d).Nonempty) :
    Window κ ε c (∑ i, d i) d := by
  obtain ⟨P,hP⟩ := hne
  have hm : ((∑ i, d i : ℕ) : ℝ) / N = meanDeg d := by
    rw [meanDeg, Fintype.card_fin, degSum, Nat.cast_sum]
  refine ⟨rfl, fun i => ?_, ⟨P.card, ?_⟩, ?_, ?_, ?_⟩
  · have hp := StsV4.leaveDeg_add (mem_host.1 hP).1 i
    rw [Fintype.card_fin] at hp
    rw [← (mem_host.1 hP).2.2 i, freeDeg_bot]
    omega
  · have := card_of_mem_host hP
    omega
  · rw [hm]; exact w.lo
  · rw [hm]; exact w.hi
  · rw [hm]; exact w.win

/-- Equation (5.3). -/
abbrev Upsilon (d : Fin N → ℕ) := Ups d

/-- Lemma 3.3 at the single multiplier used in Section 5. -/
structure EmptyTestsInput : Prop where
  tests : ∀ {κ ε c : ℝ}, 0 < κ → 0 < ε → 1 ≤ c → ∀ K : ℕ,
    ∃ (A : ℝ) (N₀ : ℕ), 0 ≤ A ∧ ∀ N ≥ N₀, ∀ D (d : Fin N → ℕ),
      Window κ ε c D d → (Omega ⊥ d).Nonempty →
      1 - (Zcount 1 ⊥ d : ℝ) / (Omega ⊥ d).card ≤ A * ((N : ℝ) ^ K)⁻¹

/-- Theorem 4.1 at the empty host, for at most three prescribed objects. -/
structure EmptyLocalLawInput : Prop where
  law : ∀ {κ ε c : ℝ}, 0 < κ → 0 < ε → 1 ≤ c →
    ∃ (A : ℝ) (N₀ : ℕ), 0 ≤ A ∧ ∀ N ≥ N₀, ∀ D (d : Fin N → ℕ),
      Window κ ε c D d → 0 < Zcount 1 ⊥ d → ∀ S : Prescription (Fin N),
      S.size ≤ 3 → Compatible ⊥ S →
      |prob ⊥ (calZ 1 ⊥ d) S - hatMainTerm d S| ≤
        A * (weight (meanDeg d) S * (meanDeg d / N) ^ 2)

section
open Real

/-- Uniform scale separation at both ends of the interval. -/
lemma large (h0 : 0 < κ) (he : 0 < ε) (M : ℝ) (p : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h : ℝ, (N : ℝ) ^ κ ≤ h → h ≤ (N : ℝ) ^ (1 / 3 - ε) →
      M ≤ log N ∧ M * log N ^ p ≤ h ∧ M * h ^ 3 * log N ^ p ≤ N := by
  set M' := |M| + 1 with hM'
  have hM0 : 0 < M' := by positivity
  have hMM : M ≤ M' := (le_abs_self M).trans (by linarith)
  have small : ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in Filter.atTop,
      log N ^ p ≤ e * (N : ℝ) ^ r := by
    intro r hr e he
    have h2 := (isLittleO_log_rpow_rpow_atTop (p : ℝ) hr).bound he
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h2, Filter.eventually_ge_atTop 1] with N h3 h4
    have h5 : (1 : ℝ) ≤ N := by exact_mod_cast h4
    have h6 := Real.log_nonneg h5
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at h3
    exact h3
  have e1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop M)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (((e1.and (small κ h0 (1 / M') (by positivity))).and
    (small (1 - 3 * (1 / 3 - ε)) (by linarith) (1 / M') (by positivity))).and
      (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN h hlo hhi => ?_⟩
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast k4
  have hN0 : (0 : ℝ) < N := by linarith
  have hL := Real.log_nonneg hN1
  have hh0 : 0 ≤ h := le_trans (by positivity) hlo
  refine ⟨k1, ?_, ?_⟩
  · calc M * log N ^ p ≤ M' * (1 / M' * (N : ℝ) ^ κ) := by gcongr
      _ = (N : ℝ) ^ κ := by field_simp
      _ ≤ h := hlo
  · calc M * h ^ 3 * log N ^ p ≤ M' * ((N : ℝ) ^ (1 / 3 - ε)) ^ 3 *
          (1 / M' * (N : ℝ) ^ (1 - 3 * (1 / 3 - ε))) := by gcongr
      _ = ((N : ℝ) ^ (1 / 3 - ε)) ^ 3 * (N : ℝ) ^ (1 - 3 * (1 / 3 - ε)) := by field_simp
      _ = N := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
          have : (1 / 3 - ε) * ((3 : ℕ) : ℝ) + (1 - 3 * (1 / 3 - ε)) = 1 := by push_cast; ring
          rw [this, Real.rpow_one]

lemma hyp_of_band (h0 : 0 < κ) (he : 0 < ε)
    (hc : 1 ≤ c) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (d : Fin N → ℕ) (h : ℝ), (N : ℝ) ^ κ ≤ h →
      h ≤ (N : ℝ) ^ (1 / 3 - ε) → (∀ i, |(d i : ℝ) - h| ≤ c * √(h * log N)) → Hyp d h c := by
  obtain ⟨N₀, hN₀⟩ := large h0 he (c ^ 2) 1
  refine ⟨max N₀ 2, fun N hN d h hlo hhi hd => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hN₀ N ((le_max_left _ _).trans hN) h hlo hhi
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have hL : 1 ≤ log N := hc2.trans k1
  rw [pow_one] at k2 k3
  have hh : 1 ≤ h := by nlinarith
  refine ⟨(le_max_right _ _).trans hN, hc, hL, k2, ?_, hd⟩
  have h2 : h ^ 2 ≤ h ^ 3 := pow_le_pow_right₀ hh (by norm_num)
  have h3 : 1 * h ^ 3 * 1 ≤ c ^ 2 * h ^ 3 * log N := by gcongr
  linarith

end

/-- For large `N` the window is thin, and `h` is small compared with `N`. -/
lemma band_thin (h0 : 0 < κ) (he : 0 < ε) (hc : 1 ≤ c) (K : ℝ)
    (hK : 0 ≤ K) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 4 ≤ N ∧ ∀ d : Fin N → ℕ, Band κ ε c d →
      Hyp d (meanDeg d) c ∧ 2 * K * meanDeg d ≤ N ∧ (∀ v, meanDeg d / 2 + (3 : ℕ) ≤ d v) := by
  obtain ⟨N₁, hN₁⟩ := hyp_of_band h0 he hc
  obtain ⟨N₂, hN₂⟩ := large h0 he (16 * c ^ 2 + 2 * K + 12) 1
  refine ⟨max N₁ (max N₂ 4), fun N hN => ⟨((le_max_right _ _).trans (le_max_right _ _)).trans hN,
    fun d hW => ?_⟩⟩
  have H := hN₁ N ((le_max_left _ _).trans hN) d _ hW.lo hW.hi hW.win
  obtain ⟨-, k2, k3⟩ := hN₂ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) _ hW.lo hW.hi
  rw [pow_one] at k2 k3
  have hL := H.log1
  have hh := H.h1
  set h := meanDeg d
  set L := Real.log N
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  refine ⟨H, ?_, fun v => ?_⟩
  · have e1 : 2 * K * h ≤ (16 * c ^ 2 + 2 * K + 12) * h ^ 3 * L := by
      calc 2 * K * h = 2 * K * h ^ 1 * 1 := by ring
        _ ≤ (16 * c ^ 2 + 2 * K + 12) * h ^ 3 * L := by
            have g1 : h ^ 1 ≤ h ^ 3 := pow_le_pow_right₀ hh (by norm_num)
            have g2 : 2 * K ≤ 16 * c ^ 2 + 2 * K + 12 := by linarith
            gcongr
    linarith
  · have e1 : c * √(h * L) ≤ h / 4 := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : 16 * c ^ 2 * L ≤ h := by nlinarith
      nlinarith
    have e2 : 12 ≤ h := by nlinarith
    have e3 := (abs_le.1 (hW.win v)).1
    push_cast
    linarith

/-- A loss of N⁻⁶ is absorbed even at the smallest weight of a size-three prescription. -/
theorem full_law (T : EmptyTestsInput) (L : EmptyLocalLawInput)
    (h0 : 0 < κ) (he : 0 < ε) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N ≥ N₀, ∀ d : Fin N → ℕ, Band κ ε c d →
      (Omega ⊥ d).Nonempty → ∀ S : Prescription (Fin N), S.size ≤ 3 → Compatible ⊥ S →
      |prob ⊥ (Omega ⊥ d) S - hatMainTerm d S| ≤
        C * (weight (meanDeg d) S * (meanDeg d / N) ^ 2) := by
  obtain ⟨A,n₁,hA,t⟩ := T.tests h0 he hc 6
  obtain ⟨B,n₂,hB,l⟩ := L.law h0 he hc
  refine ⟨1+B, max (max n₁ n₂) ⌈A+2⌉₊, by positivity, ?_⟩
  intro N hn d w hne S hs hcomp
  simp only [ge_iff_le, max_le_iff] at hn
  have hn' := (Nat.le_ceil (A+2)).trans (Nat.cast_le.mpr hn.2)
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn0 : (0 : ℝ) < N := by linarith
  have hp : (0 : ℝ) < (Omega ⊥ d).card := by exact_mod_cast hne.card_pos
  have hh := (Real.one_le_rpow hn1 h0.le).trans w.lo
  have hbad := t N hn.1.1 _ d (w.window hne) hne
  have hsmall : A * ((N : ℝ)^6)⁻¹ < ((N : ℝ)^5)⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), pow_succ (N : ℝ) 5, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    linarith
  have hz : 0 < Zcount 1 ⊥ d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div, sub_zero] at hbad
    exact (hbad.trans_lt hsmall).not_ge (inv_le_one_of_one_le₀ (one_le_pow₀ hn1))
  have hl := l N hn.1.2 _ d (w.window hne) hz S hs hcomp
  have hq := StsV4.Host.prob_sub_le ⊥ (calZ_subset 1 ⊥ d) (card_pos.mp hz) S
  rw [sub_div, div_self hp.ne'] at hq
  have hw := StsV4.Host.weight_ge (V := Fin N) (by rwa [Fintype.card_fin]) hh 3 hs
  rw [Fintype.card_fin] at hw
  have hb : ((N : ℝ)^5)⁻¹ ≤ weight (meanDeg d) S * (meanDeg d / N)^2 := by
    calc _ = ((N : ℝ)^3)⁻¹ * (1 / (N : ℝ))^2 := by field_simp
         _ ≤ _ := by gcongr; exact weight_nonneg (by linarith) _
  rw [add_mul, one_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (hq.trans (hbad.trans (hsmall.le.trans hb))) hl)

#print axioms large
#print axioms band_thin
#print axioms full_law

end TdHost.Pinning
end
end
