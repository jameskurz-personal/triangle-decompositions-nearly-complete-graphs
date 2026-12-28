module

public import TdHost.LocalLaw.Marginals
public import TdHost.LocalLaw.Polynomial
public import TdHost.LocalLaw.Contraction
public import TdHost.LocalLaw.Toggles

/-!
# Contraction and iteration at the real mean degree

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


namespace RealScale

variable {R m : ℕ} {a c X t : ℝ}

def inputConst (c : ℝ) (B : ℕ) := max 1 (max c (max (c^2) (max (factorConst c B)
  (max (freeConst c B) (max (blockConst c B) (1025^(6*B)))))))

lemma inv_sq_le (hh : 1 ≤ meanDeg d) (hx : 1 ≤ X) (F : SimpleGraph V) :
    ((Fintype.card V : ℝ)^2)⁻¹ ≤ epsStar F d X := by
  refine le_trans ?_ (eps_le F hh hx)
  rw [← inv_pow,← one_div]; gcongr

lemma scale_rate (hs : Scale R t (meanDeg d) (Fintype.card V)) (hx : 1 ≤ X)
    (F : SimpleGraph V) {i : ℕ} (hi : 40*R ≤ i) : t⁻¹ ^ i ≤ epsStar F d X := by
  refine le_trans ?_ (inv_sq_le hs.one_le_k hx F)
  have hN := hs.N_pos
  rw [inv_pow]
  apply inv_anti₀ (by positivity)
  calc _ ≤ (t^(20*R))^2 := by gcongr; exact hs.hi
       _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hs.one_le (by omega)

set_option maxHeartbeats 900000 in
theorem hypotheses (hs : Scale R t (meanDeg d) (Fintype.card V))
    (hm : StsV4.Host.minLinks R ≤ m) (ha : 0 < a) (hc : 1 ≤ c)
    (hx : 1 ≤ X) (hf : (maxForbDeg F : ℝ) ≤ c * meanDeg d)
    (hsig : ∀ v, |sigma d v| ≤ X) (hX : X ≤ c * t^14)
    (hlog : 8 * a * Real.log (2 * Fintype.card V) ≤ t)
    (hz : 2 * (4 * (B : ℝ)) / a ≤ t)
    (sm : SmoothingInput (a/2) a F d (smoothPower m B) 1) (hne : (calZ a F d).Nonempty)
    (hcr : ∀ T : Prescription V, T.size ≤ B →
      prob F (calZ a F d) T ≤ 1025 ^ (6 * B) * weight (meanDeg d) T) :
    CleanFactor F (meanDeg d) (Mhat F d) B (inputConst c B) t⁻¹ ∧
    (∀ T : Prescription V, T.size ≤ B →
      prob F (calZ a F d) T ≤ inputConst c B * weight (meanDeg d) T) ∧
    IterHyp (law a F d) d m B (iterationConst m (inputConst c B)) t⁻¹ (epsStar F d X) := by
  set C := inputConst c B
  have g : inputConst c B ≤ C := le_rfl
  unfold inputConst at g
  simp only [max_le_iff] at g
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := g
  unfold StsV4.Host.minLinks at hm
  have ht := hs.pos
  have ht1 := hs.one_le
  have hh := hs.one_le_k
  have hh0 := hs.k_pos
  have hN := hs.N_pos
  have hN1 := hh.trans hs.k_le_N
  have hi : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have he := eps_nonneg F hh hx
  have hw := fun T : Prescription V => weight_nonneg hh0.le T
  have hg : ∀ v, |(d v : ℝ) - meanDeg d| ≤ c * t⁻¹ * meanDeg d := by
    intro v
    refine ((hsig v).trans hX).trans ?_
    rw [mul_assoc,← hs.pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_inv_mul_iff₀ ht,← pow_succ']
    exact pow_le_pow_right₀ ht1 (by norm_num)
  have hd : ∀ v, (d v : ℝ) ≤ (c+1)*meanDeg d := by
    intro v
    have h1 : c * t⁻¹ * meanDeg d ≤ c * 1 * meanDeg d := by gcongr
    linarith [(abs_le.1 (hg v)).2]
  have hM := cleanFactor_mono (cleanFactor_Mhat B hh hs.k_le_N hc (by positivity) hi hf hg)
    g4 (by positivity)
  have cr : ∀ T : Prescription V, T.size ≤ B → prob F (calZ a F d) T ≤ C * weight (meanDeg d) T :=
    fun T hT => (hcr T hT).trans (mul_le_mul_of_nonneg_right g7 (hw T))
  have hη : meanDeg d / Fintype.card V ≤ t⁻¹ := by
    rw [div_le_iff₀ hN,le_inv_mul_iff₀ ht,mul_comm]
    refine le_trans ?_ hs.k_mul_le
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ ht1 (by norm_num : 1 ≤ 40)) hh0.le
  have hcε := le_mul_of_one_le_left he g1
  refine ⟨hM,cr,secondOrderHyp (𝒢 := calZ a F d) (ν := 0) (τ := t⁻¹) (by omega)
    g1 hh hs.k_le_N ?_ hη hi he (by positivity) hi ?_ ?_ ?_ ?_ ?_ hM (Mhat_empty F d)
    (fun _ _ => swap_Mhat F d) ?_ ?_ (calZ_subset a F d) hne cr (by positivity) hi
    (fun _ hp _ => norm_bound hs ha hlog hp) ?_ le_rfl (by simp) ?_ ?_⟩
  · rw [← hs.pow]
    exact inv_anti₀ ht (by simpa using pow_le_pow_right₀ ht1 (by norm_num : 1 ≤ 20))
  · rw [← hs.pow,inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by norm_num))
  · exact (scale_rate hs hx F (by omega : 40*R ≤ m-9)).trans hcε
  · intro v; exact (hg v).trans (by gcongr)
  · intro v
    have h1 : (TdHost.forbDeg F v : ℝ) ≤ maxForbDeg F := Nat.cast_le.2 (forbDeg_le_max F v)
    rw [mul_assoc]
    exact (h1.trans hf).trans (mul_le_mul g2 ((div_le_iff₀ hN).1 hη) hh0.le (by positivity))
  · calc _ ≤ (c*meanDeg d)^2 * ((Fintype.card V : ℝ)⁻¹)^2 := by gcongr
         _ = c^2 * (meanDeg d / Fintype.card V)^2 := by ring
         _ ≤ _ := mul_le_mul g3 (eps_le F hh hx) (sq_nonneg _) (by positivity)
  · intro U hU i
    exact (marginal_free hc hh hf hx hd hsig hU i).trans
      (mul_le_mul_of_nonneg_right g5 (mul_nonneg hh0.le (mul_nonneg (hw U) he)))
  · intro U hU i j hij hp hF
    exact (marginal_block hc hh hf hx hd hU hij hp hF).trans
      (mul_le_mul_of_nonneg_right g6 (mul_nonneg (hw U) he))
  · refine le_trans ?_ hcε
    calc _ ≤ (t^(20*R)) * t⁻¹ ^ m := mul_le_mul_of_nonneg_right hs.hi (by positivity)
         _ = t⁻¹ ^ (m - 20*R) := by
           rw [inv_pow,inv_pow,show t^m = t^(20*R) * t^(m-20*R) by rw [← pow_add]; congr 1; omega]
           field_simp
         _ ≤ _ := scale_rate hs hx F (by omega)
  · intro U _
    rw [mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hw U) he)
  · intro U U' hU hB
    have h := (paired hs ha hz sm hU hB).2
    rw [one_mul] at h
    refine h.trans (le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (hw U) he) g1))
    calc _ ≤ ((Fintype.card V : ℝ)^(B+2))⁻¹ := inv_anti₀ (by positivity)
            (pow_le_pow_right₀ hN1 (by unfold smoothPower; omega))
         _ = ((Fintype.card V : ℝ)^B)⁻¹ * ((Fintype.card V : ℝ)^2)⁻¹ := by rw [pow_add,mul_inv]
         _ ≤ _ := mul_le_mul (StsV4.Host.weight_ge hN1 hh B hB) (inv_sq_le hh hx F)
            (by positivity) (hw U)

end RealScale

end TdHost.LocalLaw
end
end
