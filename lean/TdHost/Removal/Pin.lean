module

public import TdHost.Removal.Sandwich
public import TdHost.Pinning

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open StsV4.Host (one one_adj bump nbh mem_nbh)
open StsV4.Local (meanDeg degSum)
open LocalLaw (edges common pairCoeff freeProb)
variable {N k : ℕ} {G F : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N}

open LocalLaw
variable {κ c ε : ℝ} {D : ℕ}

lemma empty_window (hn : 3 ≤ N) (hk : 0 < κ) (he : 0 < ε) (hc : 1 ≤ c)
    (w : Pinning.Window κ ε c D d) :
    LocalLaw.Window κ c ⊥ d (c * √(meanDeg d * Real.log N)) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : 1 ≤ meanDeg d := (Real.one_le_rpow hN hk.le).trans w.band.lo
  have h2 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_d9.le.trans (by linarith [show (3:ℝ) ≤ N by exact_mod_cast hn])
  constructor
  · rw [Fintype.card_fin]; exact w.band.lo
  · rw [Fintype.card_fin]
    exact w.band.hi.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  · simp only [maxForbDeg_bot,Nat.cast_zero]; positivity
  · exact one_le_mul_of_one_le_of_one_le hc (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h1 h2))
  · exact w.band.win
  · rw [Fintype.card_fin]

theorem pin_tests : Pinning.EmptyTestsInput where
  tests := by
    intro κ ε c hk he hc K
    obtain ⟨A,hA,H⟩ := empty_tests_ratio hk c one_pos K
    refine ⟨A,3,hA.le,fun N hn D d w h => ?_⟩
    have t := (H d (regime (by omega) (empty_window hn hk he hc w)) h).1
    rw [Fintype.card_fin,div_eq_mul_inv A] at t
    linarith

lemma empty_correction (S : StsV4.Local.Prescription (Fin N)) :
    LocalLaw.correction ⊥ S = 0 := by
  have h : LocalLaw.edges (⊥ : SimpleGraph (Fin N)) = ∅ := card_eq_zero.mp zeroM
  simp [LocalLaw.correction,h,zeroT,StsV4.Pinning.triangles_eq]

theorem pin_law : Pinning.EmptyLocalLawInput where
  law := by
    intro κ ε c hk he hc
    obtain ⟨n,H⟩ := local_law hk one_pos c 3
    obtain ⟨m,T⟩ := smooth_input hk one_pos c (power κ 3)
    refine ⟨max 0 (lawBound κ c 3),max 3 (max n m),le_max_left _ _,?_⟩
    intro N hn D d w hz S hs hS
    simp only [ge_iff_le,max_le_iff] at hn
    have W := empty_window hn.1 hk he hc w
    have E := H (by rw [Fintype.card_fin]; exact hn.2.1) W (T hn.2.2 W) hz S hs
    have eq := Mhat_sub d hS
    rw [empty_correction,mul_zero,zero_div] at eq
    rw [sub_eq_zero.mp eq,epsStar,maxForbDeg_bot,Nat.cast_zero,mul_zero,zero_div,zero_add,
      Fintype.card_fin] at E
    exact E.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (StsV4.Local.weight_nonneg (meanDeg_nonneg d) _) (sq_nonneg _)))

theorem empty_positive (hk : 0 < κ) (he : 0 < ε) (hc : 1 ≤ c) {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ D (d : Fin N → ℕ), Pinning.Window κ ε c D d →
      (Omega ⊥ d).Nonempty ∧ 0 < Zcount a ⊥ d := by
  obtain ⟨n,H⟩ := Pinning.theorem_5_1 pin_tests pin_law hk he (by linarith : 0 < c) 1 one_pos
  obtain ⟨A,_,T⟩ := empty_tests_ratio hk c ha 1
  refine ⟨max n (max 3 (⌈A⌉₊ + 1)),?_⟩
  intro N hn D d w
  simp only [ge_iff_le,max_le_iff] at hn
  have h := (H N hn.1 D d w).1
  have h1 := (T d (regime (by omega) (empty_window hn.2.1 hk he hc w)) h).1
  rw [Fintype.card_fin,pow_one] at h1
  have h2 : A < N := (Nat.le_ceil A).trans_lt (Nat.cast_lt.mpr hn.2.2)
  have h3 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨h,Nat.pos_of_ne_zero fun e => ?_⟩
  rw [e,Nat.cast_zero,zero_div] at h1
  linarith [(div_lt_one h3).mpr h2]

end TdHost.Removal
end
end
