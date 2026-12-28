module

public import TdHost.LocalLaw.Uniform

/-!
# Specialization to chains and to a single pair

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


variable {κ c a X : ℝ}
open RealScale

def chainC (κ c : ℝ) (B : ℕ) := iterationConst (links κ) (inputConst (max 1 c) B)

/-- Proposition 4.5 with n links and n+1 free steps. -/
theorem contraction (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → SmoothingInput (a/2) a F d (smoothPower (links κ) B) 1 →
      0 < Zcount a F d → ∀ {C δ : ℝ}, chainC κ c B ≤ C → (law a F d).BoundedDefect B C δ →
      0 ≤ δ → ∀ {n : ℕ}, 0 < n → n ≤ links κ → links κ ≤ n+1 →
      ∀ {S : Prescription V} {Y : Finset V} {x u v : V} {L : ℝ}, S.size + 2*n+2 ≤ B → S.Within Y →
      x ∈ Y → u ∈ Y → v ∈ Y → x ≠ u → x ≠ v → u ≠ v → (Y.card : ℝ) + 2*n ≤ L →
      |(Fintype.card V : ℝ) / meanDeg d ^ (n+1) *
        sumInj Y (fun z : Links V n => (law a F d).defect (S ∪ chain x u v z ∅)) -
          (law a F d).defect S| ≤
        contrConst n C L B * (weight (meanDeg d) S * ((root d)⁻¹ * δ + epsStar F d X)) := by
  obtain ⟨N,hN⟩ := uniform_hyp hk ha c B
  refine ⟨N,?_⟩
  intro V _ _ F d X hn h sm hz C δ hc hD hδ n hn' h1 h2 S Y x u v L hB hS hx hu hv hxu hxv huv hL
  exact StsV4.Local.contraction (((hN hn h sm hz).2.2.1.mono hc).toContractionHyp)
    hD hδ hn' h1 h2 hB hS hx hu hv hxu hxv huv hL

lemma regular (hk : 0 < κ) (c L : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X →
        64 ≤ meanDeg d ∧ X ≤ meanDeg d / 4 ∧ L * meanDeg d ≤ Fintype.card V ∧
        meanDeg d ≤ Fintype.card V := by
  obtain ⟨N,hN⟩ := large_scale hk (max 64 (max (4 * max 1 c) L))
  refine ⟨N,?_⟩
  intro V _ _ F d X hn h
  obtain ⟨hs,ht,hX⟩ := hN hn h
  simp only [max_le_iff] at ht
  have h1 : root d ≤ meanDeg d := by
    rw [← hs.pow]; simpa using pow_le_pow_right₀ hs.one_le (by norm_num : 1 ≤ 20)
  have h2 : 4*X ≤ meanDeg d := by
    calc _ ≤ 4 * (max 1 c * root d ^ 14) := by gcongr
         _ ≤ root d * root d ^ 14 := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht.2.1 (pow_nonneg hs.pos.le _)
         _ ≤ meanDeg d := by rw [← pow_succ',← hs.pow]; exact pow_le_pow_right₀ hs.one_le (by norm_num)
  refine ⟨ht.1.trans h1,by linarith,?_,hs.k_le_N⟩
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (ht.2.2.trans (by
    simpa using pow_le_pow_right₀ hs.one_le (by norm_num : 1 ≤ 40))) hs.k_pos.le) hs.k_mul_le

lemma Window.lower (h : Window κ c F d X) (hh : 64 ≤ meanDeg d) (hx : X ≤ meanDeg d / 4) (v : V) :
    meanDeg d / 2 + 2 ≤ d v := by
  have h1 := (abs_le.1 (h.dev v)).1
  unfold sigma at h1
  linarith

lemma Window.upper (h : Window κ c F d X) (hx : X ≤ meanDeg d / 4) (v : V) :
    (d v : ℝ) ≤ (max 1 c+1) * meanDeg d := by
  have h1 := (abs_le.1 (h.dev v)).2
  unfold sigma at h1
  have h2 : 1 ≤ max 1 c := le_max_left _ _
  nlinarith [h.one]

lemma beta_small (hh : 1 ≤ meanDeg d) (hx : X ≤ meanDeg d) (hx1 : 1 ≤ X)
    (hs : ∀ v, |sigma d v| ≤ X) : |betaOf d| ≤ X := by
  have hN := card_pos_of hh
  rw [betaOf,degVar,degSum_eq hh,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _v : V, X^2 := by
          apply sum_le_sum
          intro v _
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs v) _
    _ = Fintype.card V * X^2 := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := by rw [sq,← mul_assoc,← mul_assoc,mul_comm X (Fintype.card V : ℝ)]; gcongr

def pairCoeff (F : SimpleGraph V) (i j : V) : ℝ :=
  1 + (TdHost.forbDeg F i : ℝ) + TdHost.forbDeg F j - meanForbDeg F - common F i j

lemma pair_compatible (hij : i ≠ j) (hf : ¬ F.Adj i j) : Compatible F (pair s(i,j)) := by
  have h := compatible_pair_host (compatible_empty F) hij (by simp [pairs_empty]) hf
  rw [union_comm',union_empty'] at h
  exact h

lemma pair_main (d : V → ℕ) (hij : i ≠ j) (hf : ¬ F.Adj i j) :
    mainTerm F d (pair s(i,j)) = (d i : ℝ) * d j / degSum d := by
  have h := mainTerm_union_free (d := d)
    (compatible_pair_host (compatible_empty F) hij (by simp [pairs_empty]) hf) (by simp)
  rw [union_comm',union_empty'] at h
  simpa [fdeg] using h

lemma pair_psi (hh : 1 ≤ meanDeg d) (hij : i ≠ j) (hf : ¬ F.Adj i j) :
    rawPsi F d (pair s(i,j)) = pairCoeff F i j +
      (sigma d i + (betaOf d + 1 - sigma d i)*(sigma d j - betaOf d)) / meanDeg d := by
  have hj : j ∉ (∅ : Prescription V).points := by simp [points]
  have h := psi_union_pair (compatible_empty ⊥) (zero_lt_one.trans_le hh).ne' hij hj
  have h1 := pair_change (S := ∅) hij (by simp [pairs_empty]) hf
  simp only [show (∅ : Prescription V) ∪ pair s(i,j) = pair s(i,j) by
    rw [union_comm',union_empty'], correction_empty,psi_empty,overlap,pairs_empty,empty_union] at h h1
  rw [rawPsi,h,h1,pairCoeff,common,freeGap,nbSum]
  simp [resid,sigma,fdeg,gdeg,pairs_empty,nb]
  ring

lemma corError_eq (F : SimpleGraph V) (d : V → ℕ) (X : ℝ) :
    corError F d X = epsStar F d X + X^2 / (meanDeg d * Fintype.card V) := by
  unfold corError epsStar; ring

lemma pair_psi_bound (h : Window κ c F d X) (hh : 1 ≤ meanDeg d) (hx : X ≤ meanDeg d)
    (hij : i ≠ j) (hf : ¬F.Adj i j) :
    |rawPsi F d (pair s(i,j)) - pairCoeff F i j| ≤ 7*X^2 / meanDeg d := by
  have hx1 := h.one
  have hb := beta_small hh hx hx1 h.dev
  rw [pair_psi hh hij hf,add_sub_cancel_left,abs_div,abs_of_pos (zero_lt_one.trans_le hh)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
  have h1 : |betaOf d + 1 - sigma d i| ≤ 3*X := by
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (betaOf d) 1,abs_one (α := ℝ),h.dev i]
  have h2 : |sigma d j - betaOf d| ≤ 2*X := by
    linarith [abs_sub (sigma d j) (betaOf d),h.dev j]
  rw [abs_mul]
  exact (add_le_add (h.dev i) (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))).trans (by nlinarith)

open Classical in
def freeProb (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) (i j : V) : ℝ :=
  ((calZ a F d).filter fun P => (freeLeave F P).Adj i j).card / (Zcount a F d : ℝ)

lemma freeProb_eq (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) (i j : V) :
    freeProb a F d i j = prob F (calZ a F d) (pair s(i,j)) := by
  classical
  rw [freeProb,prob,sum_ind_eq_card,Zcount]
  congr 3
  ext P
  simp [holds_pair,TdHost.freeLeave]

/-- Corollary 4.6. The degree-dependent residual is included in the relative error. -/
theorem one_pair (hk : 0 < κ) (ha : 0 < a) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → SmoothingInput (a/2) a F d (power κ 1) 1 →
      0 < Zcount a F d → ∀ i j, i ≠ j → ¬ F.Adj i j →
      |freeProb a F d i j - (d i : ℝ)*d j / degSum d * (1 + pairCoeff F i j / Fintype.card V)| ≤
        (d i : ℝ)*d j / degSum d * ((4 * |lawBound κ c 1| + 7) * corError F d X) := by
  obtain ⟨N,hN⟩ := local_law hk ha c 1
  obtain ⟨N',ht⟩ := regular hk c 1
  refine ⟨max N N',?_⟩
  intro V _ _ F d X hn h sm hz i j hij hf
  obtain ⟨hh,hx,_,_⟩ := ht ((le_max_right _ _).trans hn) h
  have hh1 : 1 ≤ meanDeg d := by linarith
  have hn0 := card_pos_of hh1
  have h1 := hN ((le_max_left _ _).trans hn) h sm hz (pair s(i,j)) (by simp)
  have h2 := StsV4.Host.mainTerm_ge (pair_compatible hij hf) (B := 1) (by simp) hh1
    (d := d) (fun v => by push_cast; linarith [h.lower hh hx v])
  have h3 := pair_psi_bound h hh1 (by linarith) hij hf
  have he := eps_nonneg F hh1 h.one
  have hw := weight_nonneg (zero_le_one.trans hh1) (pair s(i,j))
  rw [pair_main d hij hf,pow_one] at h2
  rw [Mhat,pair_main d hij hf] at h1
  rw [freeProb_eq,corError_eq]
  have hD : 0 < degSum d := by rw [degSum_eq hh1]; positivity
  set m := (d i : ℝ)*d j / degSum d
  have hm : 0 ≤ m := by positivity
  refine (abs_sub_le _ (m * (1 + rawPsi F d (pair s(i,j)) / Fintype.card V)) _).trans ?_
  rw [← mul_sub,add_sub_add_left_eq_sub,← sub_div,abs_mul,abs_of_nonneg hm,abs_div,abs_of_pos hn0]
  calc _ ≤ |lawBound κ c 1| * (4*m*epsStar F d X) + m * (7*X^2 / meanDeg d / Fintype.card V) :=
          add_le_add (h1.trans (mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)))
            (by gcongr)
    _ ≤ _ := by
      rw [show 7 * X ^ 2 / meanDeg d / Fintype.card V =
        7 * (X ^ 2 / (meanDeg d * Fintype.card V)) by ring]
      apply sub_nonneg.mp; ring_nf; positivity

end TdHost.LocalLaw
end
end
