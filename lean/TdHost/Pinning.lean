module

public import TdHost.Pinning.Main
public import TdHost.Regular.Mean

/-!
# Section 5. The constant-list adapter for the regular mean

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost

/-- The input type consumed by mean_large and thm_1_3_a in Regular.Mean. -/
abbrev PinningInput := TdHost.Pinning

namespace Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open Filter Topology

lemma constant_window {n f : ℕ} {κ ε : ℝ} (hn : 1 ≤ n) (hd : DivReg n f)
    (hlo : (n : ℝ)^κ ≤ f) (hhi : (f : ℝ) ≤ (n : ℝ)^(1/3-ε)) :
    Window κ ε 1 (n*f) (fun _ : Fin n => f) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ((n*f : ℕ) : ℝ) / n = f := by rw [Nat.cast_mul]; field_simp
  refine ⟨by simp, fun _ => hd.1, ?_, by rw [hm]; exact hlo, by rw [hm]; exact hhi, ?_⟩
  · have := hd.2
    omega
  · intro i
    rw [hm, sub_self, abs_zero]
    positivity

lemma constant_ratio {n f : ℕ} (hn : 1 ≤ n) :
    PalomarStsV4.degreeProb n (level n (n*f)) (fun _ => f) /
        pinFormula (n*f) (fun _ : Fin n => f) = numerator n f / pinTerm n f := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : meanDeg (fun _ : Fin n => f) = f := by
    simp only [meanDeg, degSum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hv : degVar (fun _ : Fin n => f) = 0 := by simp [degVar, hm]
  have hl : level n (n*f) = Evaluation.level n f := rfl
  rw [hl, numerator_degreeProb, pinFormula, hm, hv, pinTerm]
  simp only [prod_const, card_univ, Fintype.card_fin, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Pass this proof as the second argument to TdHost.thm_1_3_a. -/
theorem toPinningInput (T : EmptyTestsInput) (L : EmptyLocalLawInput) : PinningInput where
  constant := by
    intro ι l n f κ ε hk he hn h
    apply Metric.tendsto_nhds.mpr
    intro ξ hξ
    obtain ⟨n₀,h₀⟩ := theorem_5_1 T L hk he one_pos (ξ/2) (by positivity)
    filter_upwards [h,hn.eventually (eventually_ge_atTop (max n₀ 1))] with i hi hi'
    have hni : 1 ≤ n i := le_of_max_le_right hi'
    have w := constant_window hni hi.1 hi.2.1 hi.2.2
    have t := (h₀ (n i) (le_of_max_le_left hi') _ _ w).2.2
    rw [constant_ratio hni] at t
    rw [Real.dist_eq]
    exact t.trans_lt (by linarith)

#print axioms constant_window
#print axioms constant_ratio
#print axioms toPinningInput

end Pinning
end TdHost
end
end
