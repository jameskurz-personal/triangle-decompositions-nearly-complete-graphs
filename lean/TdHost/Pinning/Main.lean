module

public import TdHost.Pinning.Normalize
public import TdHost.Pinning.Poisson

/-!
# Section 5. General-level degree pinning

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open StsV4.Pinning.Theorem13

variable {κ ε c : ℝ} {N D : ℕ}

/-- Packing level corresponding to a total uncovered degree D. -/
def level (N D : ℕ) := (N * (N - 1) - D) / 6

/-- The main term of (5.2). -/
def pinFormula (D : ℕ) (d : Fin N → ℕ) : ℝ :=
  2 ^ (N - 1) * ((D.factorial : ℝ) / ((N : ℝ)^D * ∏ i, ((d i).factorial : ℝ))) *
    Real.exp ((meanDeg d + 1) / 4 - degVar d / (4 * N) -
      degVar d ^ 2 / (4 * N ^ 2 * meanDeg d ^ 2))

lemma pinFormula_eq {d : Fin N → ℕ} (hn : 1 ≤ N) :
    pinFormula D d = Ups d / ((2 * (N : ℝ)^D / (2^N * D.factorial)) *
      Real.exp (-(meanDeg d + 1) / 4)) := by
  have e : (2 : ℝ)^N = 2^(N-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [pinFormula, Ups, prod_inv_distrib, e,
    show (meanDeg d + 1) / 4 - degVar d / (4 * N) - degVar d ^ 2 / (4 * N ^ 2 * meanDeg d ^ 2) =
      -U d - (-(meanDeg d + 1) / 4) by unfold U; ring, Real.exp_sub]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The upper bound on the mean rules out truncation of the natural subtraction
for all large N, and the divisibility assumption recovers exactly the given D. -/
lemma window_level (hk : 0 < κ) (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), Window κ ε c D d →
      2 ≤ N ∧ 6 * level N D ≤ N * (N - 1) ∧ N * (N - 1) - 6 * level N D = D ∧
      Typical.h N (level N D) = (D : ℝ) / N ∧ Real.log N ≤ (D : ℝ) / N := by
  obtain ⟨n,h⟩ := large hk he 2 1
  refine ⟨max n 2,fun N hn D d w => ?_⟩
  have hn2 : 2 ≤ N := le_of_max_le_right hn
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn2
  have hp : (0 : ℝ) < N := by linarith
  obtain ⟨a,b,g⟩ := h N (le_of_max_le_left hn) _ w.lo w.hi
  rw [pow_one] at b g
  set H := (D : ℝ) / N
  have h1 : 1 ≤ H := by linarith
  have h2 : H ≤ H^3 := by simpa using (pow_le_pow_right₀ h1 (by decide : 1 ≤ 3))
  have h3 : 2 * H ≤ N := by
    refine le_trans ?_ g
    calc _ = 2 * H * 1 := by ring
         _ ≤ _ := by gcongr; linarith
  have hle : D ≤ N * (N-1) := by
    have hu : (D : ℝ) / N ≤ N - 1 := by linarith
    rw [div_le_iff₀' hp] at hu
    exact_mod_cast (show (D : ℝ) ≤ ((N * (N - 1) : ℕ) : ℝ) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; exact hu)
  have h6 : 6 * level N D = N * (N - 1) - D := Nat.mul_div_cancel' w.six
  have hi : 6 * level N D ≤ N * (N - 1) := by omega
  have hd : N * (N - 1) - 6 * level N D = D := by omega
  refine ⟨hn2,hi,hd,?_,by linarith⟩
  rw [eq_div_iff hp.ne', mul_comm, mul_h hn2 hi, hd]

lemma degreeProb_omega {l : ℕ} {d : Fin N → ℕ} (h6 : 6*l ≤ N*(N-1))
    (hd : d ∈ lists N l c) (hne : (Omega ⊥ d).Nonempty) :
    PalomarStsV4.degreeProb N l d = (Omega ⊥ d).card / (StsV4.partialStsCount N l : ℝ) := by
  rw [degreeProb_eq, ← card_host_eq h6 hd hne, StsV4.Partial.Rare.challenge_count,
    ← TdHost.partialStsCount_eq, TdHost.partialStsCount_eq_palomar]

lemma combine_errors {p t u z b a η : ℝ} (ht : 0 < t) (hz : 0 < z)
    (hη : 0 < η) (hs : η ≤ 1 / 16)
    (hp : |p * (t / u) - 1| ≤ η) (hv : |t / z / a - 1| ≤ η) (hb : |z / b - 1| ≤ η) :
    |p / (u / (b * a)) - 1| ≤ 12 * η := by
  have hprod : |t / z / a * (z / b) - 1| ≤ 3 * η := by
    rw [show t / z / a * (z / b) - 1 = (t / z / a - 1) * (z / b) + (z / b - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h2 : |z / b| ≤ 2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
    linarith [mul_le_mul hv h2 (abs_nonneg _) hη.le]
  have hq := quot_bound (ζ := 3 * η) (by linarith) (hp.trans (by linarith)) hprod
  have e : p / (u / (b * a)) = p * (t / u) / (t / z / a * (z / b)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp
  rw [e]
  linarith

/-- Theorem 5.1. For any relative tolerance, a single threshold suffices
simultaneously for all totals D and all lists in (5.1). -/
theorem theorem_5_1 (T : EmptyTestsInput) (L : EmptyLocalLawInput)
    (hk : 0 < κ) (he : 0 < ε) (hc : 0 < c) :
    ∀ ξ > (0 : ℝ), ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), Window κ ε c D d →
      (Omega ⊥ d).Nonempty ∧
      PalomarStsV4.degreeProb N (level N D) d =
        (Omega ⊥ d).card / (StsV4.partialStsCount N (level N D) : ℝ) ∧
      |PalomarStsV4.degreeProb N (level N D) d / pinFormula D d - 1| ≤ ξ := by
  intro ξ hξ
  set η := min (ξ / 12) (1 / 16)
  have hη : 0 < η := by positivity
  obtain ⟨c₀,_,h₀⟩ := normalized_window T L hk he
  let w := max c₀ (6 + c)
  have hw : 6 ≤ w := le_max_of_le_right (by linarith)
  have hw' : c ≤ w := le_max_of_le_right (by linarith)
  obtain ⟨n₁,h₁⟩ := h₀ w (le_max_left _ _) η hη
  obtain ⟨n₂,h₂⟩ := lemma_5_4 hk he hw η hη
  obtain ⟨n₃,h₃⟩ := window_level (c := c) hk he
  refine ⟨max n₁ (max n₂ (max n₃ ⌈2 / η⌉₊)),fun N hn D d hd => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hn
  obtain ⟨hn1,hn2,hn3,hn4⟩ := hn
  obtain ⟨hn,h6,hD,hm,hl⟩ := h₃ N hn3 D d hd
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let l := level N D
  have hlo : (N : ℝ)^κ ≤ Typical.h N l := by rw [show Typical.h N l = _ from hm]; exact hd.lo
  have hhi : Typical.h N l ≤ (N : ℝ)^(1/3-ε) := by rw [show Typical.h N l = _ from hm]; exact hd.hi
  have hlist : d ∈ lists N l w := by
    apply mem_lists.mpr
    refine ⟨⟨hd.total.trans hD.symm,hd.parity⟩,fun i => ?_⟩
    rw [show Typical.h N l = _ from hm]
    exact (hd.win i).trans (mul_le_mul_of_nonneg_right hw' (Real.sqrt_nonneg _))
  obtain ⟨hne,_,hp⟩ := h₁ N hn1 l hlo hhi d hlist
  refine ⟨hne,degreeProb_omega h6 hlist hne,?_⟩
  obtain ⟨hz,hv⟩ := h₂ N hn2 l hlo hhi
  change N * (N-1) - 6*l = D at hD
  rw [hD] at hz hv
  have hpar : D % 2 = ((N-1)%2*N)%2 := by
    rw [← hd.total, sum_nat_mod, sum_congr rfl fun i _ => hd.parity i]
    simp [mul_comm]
  have hb := (parity_estimate (by omega : 1 ≤ N) (Nat.mod_lt _ (by norm_num))
    hpar (show (D : ℝ) = N * ((D : ℝ) / N) by field_simp) hl).1
  have hsmall : 2 * (N : ℝ)⁻¹ ≤ η := by
    rw [mul_inv_le_iff₀ hn0, ← div_le_iff₀' hη]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn4)
  have ht : 0 < ∑ d ∈ lists N l w, Ups d :=
    sum_pos (fun i _ => Ups_pos i) ⟨d,hlist⟩
  rw [pinFormula_eq (by omega), (mean_of_lists hn h6 hlist).2]
  refine (combine_errors ht hz hη (min_le_right _ _) hp hv (hb.trans hsmall)).trans ?_
  linarith [show η ≤ ξ / 12 from min_le_left _ _]

/-- Equation (5.2) as an equality of the count ratio with a uniform relative error. -/
theorem pinning (T : EmptyTestsInput) (L : EmptyLocalLawInput)
    (hk : 0 < κ) (he : 0 < ε) (hc : 0 < c) :
    ∀ ξ > (0 : ℝ), ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), Window κ ε c D d →
      (Omega ⊥ d).Nonempty ∧ ∃ θ : ℝ, |θ| ≤ ξ ∧
      (Omega ⊥ d).card / (StsV4.partialStsCount N (level N D) : ℝ) =
        (1 + θ) * 2^(N-1) * (D.factorial / ((N : ℝ)^D * ∏ i, ((d i).factorial : ℝ))) *
          Real.exp (((D : ℝ)/N + 1)/4 - degVar d / (4*N) -
            degVar d^2 / (4 * N^2 * ((D : ℝ)/N)^2)) := by
  intro ξ hξ
  obtain ⟨n,t⟩ := theorem_5_1 T L hk he hc ξ hξ
  refine ⟨max n 1, fun N hn D d hd => ?_⟩
  obtain ⟨hne,hp,herr⟩ := t N (le_of_max_le_left hn) D d hd
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ N)
  have hpos : 0 < pinFormula D d := by
    have hp' : 0 < ∏ i, ((d i).factorial : ℝ) := prod_pos fun _ _ => by positivity
    unfold pinFormula
    positivity
  refine ⟨hne,_,herr,?_⟩
  rw [← hp, show ∀ x : ℝ, 1 + (x - 1) = x by intro x; ring, ← hd.mean]
  simpa only [pinFormula, mul_assoc] using
    (div_mul_cancel₀ (PalomarStsV4.degreeProb N (level N D) d) hpos.ne').symm

#print axioms degreeProb_omega
#print axioms combine_errors
#print axioms pinning
#print axioms pinFormula_eq
#print axioms window_level
#print axioms theorem_5_1

end TdHost.Pinning
end
end
