module

public import TdHost.LocalLaw.Labels

/-!
# Quadratic forbidden-edge loss and the iteration interface

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}

open StsV4
variable {m : ℕ}

def centerConst (m : ℕ) (C : ℝ) : ℝ :=
  chainConst m * (C * (6 * C) ^ (m + 1)) * C +
    2 ^ (m + 1) * C * ((m + 1) * ((2 * m) ^ m * (m * (m * (m * m))))) * C

/-- The forbidden term is quadratic in the density bound. -/
theorem center_bound {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C θ ε : ℝ}
    (hf : CleanFactor F h f B C θ) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) (hθh : h⁻¹ ≤ θ ^ 4) (hε : 0 ≤ ε) (hθε : θ ^ (m - 8) ≤ C * ε)
    (hF : (maxForbDeg F : ℝ)^2 * ((Fintype.card V : ℝ)⁻¹)^2 ≤ C * ε)
    {S : Prescription V} {X : Finset V} {x a b : V} (hm : 0 < m) (hB : S.size + 2 * m + 1 ≤ B)
    (hS : S.Within X) (hx : x ∈ X) (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    |(Fintype.card V : ℝ) * sumUnr X (fun c : Links V m => centred h f S x a b c)| ≤
      centerConst m C * (weight h S * ε) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hw := weight_nonneg hh0.le S
  have hdom := hf.dominated hh0.le
  set Nr : ℝ := (Fintype.card V : ℝ) with hNr
  set c₁ : ℝ := 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hterm : ∀ c ∈ univ.filter (fun c : Links V m => Fresh X c),
      |Nr * centred h f S x a b c| ≤
        c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * θ ^ (m - 8)) +
        if c ∈ twice F m then 2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) else 0 := by
    intro c hc
    have hX := (mem_filter.1 hc).2
    have hpos1 : 0 ≤ c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * θ ^ (m - 8)) := by positivity
    by_cases hP : IsPacking (univ.image (linkBlock x c))
    · by_cases hcF : c ∈ twice F m
      · simp only [hcF, ite_true]
        have h1 := hdom.centred_le hC0 hh hhN (x := x) hm hB hS hX ha hb hab
        have h2 : h⁻¹ ^ (m - numLinks c) ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hh)
        have h3 : 2 ^ (m + 1) * (C * weight h S * (Nr⁻¹ ^ (2 * numLinks c) *
            h⁻¹ ^ (m - numLinks c))) ≤ 2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) := by
          calc _ ≤ 2 ^ (m + 1) * (C * weight h S * (Nr⁻¹ ^ (2 * numLinks c) * 1)) := by gcongr
            _ = _ := by ring
        linarith
      · simp only [hcF, ite_false, add_zero]
        obtain ⟨J,hJ,hcard,hfree⟩ := select_clean a b hcF
        have h1 := centred_subset_le hf hC hθ0 hθ1 hh hhN hm hB hS hX hx ha hb hab hP J hJ hfree
        · refine h1.trans ?_
          have h2 : h⁻¹ ^ (m - numLinks c) * θ ^ (J.card - 3) ≤ θ ^ (m - 8) := by
            have h3 := card_cleanSteps c
            calc _ ≤ (θ ^ 4) ^ (m - numLinks c) * θ ^ (J.card - 3) := by gcongr
              _ = θ ^ (4 * (m - numLinks c) + (J.card - 3)) := by
                  rw [← pow_mul, pow_add]
              _ ≤ _ := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
          calc _ = c₁ * weight h S * (Nr⁻¹ ^ (2 * numLinks c) *
                (h⁻¹ ^ (m - numLinks c) * θ ^ (J.card - 3))) := by rw [hc₁]; ring
            _ ≤ _ := by gcongr
    · have h2 : centred h f S x a b c = 0 := by
        refine sum_eq_zero fun K _ => ?_
        rw [word, hf.zero _ fun hc' => hP hc'.right.packing, mul_zero, mul_zero]
      rw [h2, mul_zero, abs_zero]
      split_ifs <;> positivity
  rw [sumUnr, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  have h1 := sum_links_le (m := m) hN (univ.filter fun c : Links V m => Fresh X c)
    (g := fun _ => θ ^ (m - 8)) (G := C * ε) (by positivity) fun _ _ => hθε
  have h2 : ∑ c ∈ univ.filter (fun c : Links V m => Fresh X c), (if c ∈ twice F m then
      2 ^ (m + 1) * C * weight h S * Nr⁻¹ ^ (2 * numLinks c) else 0) ≤
      2 ^ (m + 1) * C * weight h S * ((m + 1) * ((2 * m) ^ m * (m * (m * (m * m)))) * (C * ε)) := by
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (t := twice F m)
      (fun c hc => (mem_filter.1 hc).2) fun _ _ _ => by positivity).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_twice_le F (hh.trans hhN)).trans ?_
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  calc _ ≤ c₁ * weight h S * ((m + 1) * (2 * m) ^ m * (C * ε)) + _ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
    _ = _ := by rw [centerConst, chainConst, hc₁]; ring

open scoped Matrix.Norms.L2Operator

/-- The constant of `secondOrderHyp`. -/
def iterationConst (m : ℕ) (c : ℝ) : ℝ := c + (c * c + c) + centerConst m c + centerConst (m - 1) c

lemma centerConst_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) : 0 ≤ centerConst n c := by
  have := chainConst_nonneg n
  unfold centerConst
  positivity

/-- **The interface.** Let `M` be a main term for the uniform law on a nonempty family `𝒬 ⊆ Ω(F, d)`.
Suppose that
* `M` has the product structure at clean steps, satisfies the marginal relations up to `O(w ε)`, is
  invariant under exchanges, and `M(∅) = 1`;
* the degrees are `h (1 + O(η))`, and the degrees of `F` are `O(η N)` and `O(√ε N)`;
* the crude bound `ℙ(𝒮) = O(w(𝒮))` holds;
* all packings in `𝒬` outside a proportion `ν` satisfy `‖A / h - J / N‖ ≤ τ`, where `N τ^m = O(ε)`
  and `N^{2m+1} ν` is negligible;
* exchanges change `ℙ` by a negligible amount.

Then the hypotheses of the iteration hold. -/
theorem secondOrderHyp {F : SimpleGraph V} {d : V → ℕ} {M : Prescription V → ℝ} {m B : ℕ}
    {h c θ η ε τ ν : ℝ} {𝒬 𝒢 : Finset (Finset (Finset V))} (hm : 2 ≤ m) (hc : 1 ≤ c) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) (hη : h⁻¹ ≤ η) (hdens : h / Fintype.card V ≤ η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθh : h⁻¹ ≤ θ ^ 4) (hθε : θ ^ (m - 9) ≤ c * ε)
    (hdeg : ∀ v, |(d v : ℝ) - h| ≤ c * η * h)
    (hFη : ∀ v, (forbDeg F v : ℝ) ≤ c * η * Fintype.card V)
    (hFε : (maxForbDeg F : ℝ)^2 * ((Fintype.card V : ℝ)⁻¹)^2 ≤ c * ε)
    (hM : CleanFactor F h M B c θ) (hM0 : M ∅ = 1) (hMs : ∀ T T', SwapEquiv T T' → M T = M T')
    (hM1 : ∀ S : Prescription V, S.size ≤ B → ∀ i, |∑ j ∈ newNeighbours S i, M (S ∪ pair s(i, j)) -
      ((d i : ℝ) - S.fdeg i) * M S| ≤ c * (h * (weight h S * ε)))
    (hM2 : ∀ S : Prescription V, S.size ≤ B → ∀ i j, i ≠ j → s(i, j) ∉ S.pairs → ¬F.Adj i j →
      |∑ l ∈ newThirds S i j, M (S ∪ block {i, j, l}) - (M S - M (S ∪ pair s(i, j)))| ≤
        c * (weight h S * ε))
    (h𝒬 : 𝒬 ⊆ host F d) (hne : 𝒬.Nonempty)
    (hcrude : ∀ S : Prescription V, S.size ≤ B → prob F 𝒬 S ≤ c * weight h S)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτ : ∀ P ∈ 𝒬, P ∈ 𝒢 → ‖centredMatrix h F P‖ ≤ τ)
    (hτε : Fintype.card V * τ ^ m ≤ c * ε) (hν0 : 0 ≤ ν)
    (hν : ((𝒬 \ 𝒢).card : ℝ) ≤ ν * 𝒬.card)
    (hνε : ∀ S : Prescription V, S.size ≤ B →
      (Fintype.card V : ℝ) ^ (2 * m + 1) * ν ≤ c * (weight h S * ε))
    (hswap : ∀ T T' : Prescription V, SwapEquiv T T' → T.size ≤ B →
      |prob F 𝒬 T - prob F 𝒬 T'| ≤ c * (weight h T * ε)) :
    IterHyp (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V) d m B (iterationConst m c) η ε := by
  have hh0 : 0 < h := by linarith
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hη0 : 0 ≤ η := (inv_nonneg.2 hh0.le).trans hη
  have hmc := centerConst_nonneg (n := m) hc0
  have hmc' := centerConst_nonneg (n := m - 1) hc0
  have hle : c ≤ iterationConst m c := by
    have : 0 ≤ c * c + c := by positivity
    unfold iterationConst; linarith
  have hw : ∀ S : Prescription V, 0 ≤ weight h S := fun S => weight_nonneg hh0.le S
  have hdef : ∀ S, (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S = prob F 𝒬 S - M S := fun S => rfl
  refine ⟨⟨hc.trans hle, hh, hhN, hη, hdens, hη1, hε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm, ?_, ?_⟩
  · exact fun v => (hdeg v).trans (by gcongr)
  · exact fun v => (hFη v).trans (by gcongr)
  · intro S hS
    rw [hdef, prob_of_not_compatible h𝒬 hS, hM.zero S hS, sub_zero]
  · intro S hS i
    have h1 := hM1 S hS i
    have h2 := prob_marginal_free h𝒬 S i
    have h3 : ∑ j ∈ newNeighbours S i, (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ pair s(i, j)) -
        ((d i : ℝ) - S.fdeg i) * (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S =
        -(∑ j ∈ newNeighbours S i, M (S ∪ pair s(i, j)) - ((d i : ℝ) - S.fdeg i) * M S) := by
      simp only [hdef]
      rw [sum_sub_distrib, h2]; ring
    rw [h3, abs_neg]
    have := hw S
    exact h1.trans (by gcongr)
  · intro S hS i j hij hp hF
    have h1 := hM2 S hS i j hij hp hF
    have h2 := prob_marginal_block h𝒬 S hij hp hF
    have h3 : ∑ l ∈ newThirds S i j,
          (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ block {i, j, l}) -
        ((⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect S -
          (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).defect (S ∪ pair s(i, j))) =
        -(∑ l ∈ newThirds S i j, M (S ∪ block {i, j, l}) - (M S - M (S ∪ pair s(i, j)))) := by
      simp only [hdef]
      rw [sum_sub_distrib, h2]; ring
    rw [h3, abs_neg]
    have := hw S
    exact h1.trans (by gcongr)
  · intro n hn hnm hmn S X x a b hB _ _ _ _ _ _ _
    have hSB : S.size ≤ B := by omega
    have h1 := centred_prob_bound (n := n) h𝒬 hne hh hhN hτ0 hτ hν S X x a b
    have h2 : (Fintype.card V : ℝ) * τ ^ (n + 1) ≤ c * ε :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0 hτ1 hmn) hN.le).trans hτε
    have h3 : (Fintype.card V : ℝ) ^ (2 * n + 1) * ν ≤ c * (weight h S * ε) := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 (by omega)) hν0).trans (hνε S hSB)
    have h4 := hcrude S hSB
    have h5 := hw S
    calc _ ≤ _ := h1
      _ ≤ c * ε * (c * weight h S) + c * (weight h S * ε) :=
          add_le_add (mul_le_mul h2 h4 (prob_nonneg _ _ _) (by positivity)) h3
      _ = (c * c + c) * (weight h S * ε) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold iterationConst; linarith
  · intro n hn hnm hmn S X x a b hB hS hx ha hb _ _ hab
    have h1 := center_bound (m := n) hM hc hθ0 hθ1 hh hhN hθh hε
      ((pow_le_pow_of_le_one hθ0 hθ1 (by omega)).trans hθε) hFε hn hB hS hx ha hb hab
    have h5 := hw S
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h6 : 0 ≤ c * c + c := by positivity
    rcases Nat.lt_or_ge n m with h7 | h7
    · obtain rfl : n = m - 1 := by omega
      unfold iterationConst; linarith
    · obtain rfl : n = m := by omega
      unfold iterationConst; linarith
  · rw [hdef, prob_empty hne, hM0, sub_self]
  · intro T T' hT hTB
    rw [hdef, hdef, hMs T T' hT, sub_sub_sub_cancel_right]
    have := hw T
    exact (hswap T T' hT hTB).trans (by gcongr)

/-- **The conclusion of the interface.** Under the hypotheses of `secondOrderHyp` for prescriptions of
size at most `B + i (4 m + 10)`, and if `η^i ≤ ε`, the probabilities are `M(𝒮) + O(w(𝒮) ε)` for all
prescriptions of size at most `B`. -/
theorem iterateLaw {F : SimpleGraph V} {d : V → ℕ} {M : Prescription V → ℝ} {m B i : ℕ}
    {h c θ η ε : ℝ} {𝒬 : Finset (Finset (Finset V))} (hc : 1 ≤ c)
    (hM : CleanFactor F h M (B + i * (4 * m + 10)) c θ)
    (hcrude : ∀ S : Prescription V, S.size ≤ B + i * (4 * m + 10) → prob F 𝒬 S ≤ c * weight h S)
    (H : IterHyp (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V) d m (B + i * (4 * m + 10)) (iterationConst m c) η ε)
    (hi : η ^ i ≤ ε) {S : Prescription V} (hS : S.size ≤ B) :
    |prob F 𝒬 S - M S| ≤
      (i + 1) * iterConst m (iterationConst m c + 2 * c) i B * (weight h S * ε) := by
  have hc0 : 0 ≤ c := by linarith
  have hh : 0 ≤ h := zero_le_one.trans H.one_le_h
  have h1 : (⟨F, h, prob F 𝒬, M⟩ : ApproxLaw V).BoundedDefect (B + i * (4 * m + 10)) (c + c) 1 :=
    ApproxLaw.boundedDefect_of_crude
      (fun T hT => by rw [abs_of_nonneg (prob_nonneg _ _ _)]; exact hcrude T hT)
      (hM.dominated hh).bound
  have h2 : 0 ≤ iterationConst m c := zero_le_one.trans H.one_le_C
  exact local_law (H.mono (by linarith)) (h1.mono (by linarith) hh zero_le_one) hi hS

end TdHost.LocalLaw
end
end
