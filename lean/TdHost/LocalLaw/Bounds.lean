module

public import TdHost.LocalLaw.Weights

/-!
# The size of the forbidden-graph correction

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


lemma nb_union (E G : Finset (Sym2 V)) (i : V) : nb (E ∪ G) i = nb E i ∪ nb G i := by
  ext v; simp [mem_nb]

lemma nb_le (E : Finset (Sym2 V)) (i : V) : (nb E i).card ≤ E.card := by
  rw [← card_filter_mem]; exact card_filter_le _ _

lemma tri_diff (F : SimpleGraph V) (E : Finset (Sym2 V))
    (hp : ∀ e ∈ E, ¬ e.IsDiag) :
    tri (edges F) ≤ tri (E ∪ edges F) ∧
    tri (E ∪ edges F) ≤ tri (edges F) + E.card * (E.card + maxForbDeg F) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    obtain ⟨h1,h2⟩ := ih (fun e h => hp e (mem_insert_of_mem h))
    rw [insert_union,card_insert_of_notMem he,Nat.succ_mul]
    have h3 := Nat.mul_le_mul_left E.card (show E.card + maxForbDeg F ≤
      E.card + 1 + maxForbDeg F by omega)
    induction e with | _ u v =>
    have huv : u ≠ v := by simpa using hp s(u,v) (mem_insert_self _ _)
    by_cases hm : s(u,v) ∈ E ∪ edges F
    · rw [insert_eq_of_mem hm]; omega
    rw [tri_insert huv hm]
    have h : (nb (E ∪ edges F) u ∩ nb (E ∪ edges F) v).card ≤ (nb (E ∪ edges F) u).card :=
      card_le_card inter_subset_left
    rw [nb_union] at h ⊢
    have hz := (card_union_le (nb E u) (nb (edges F) u)).trans
      (Nat.add_le_add (nb_le E u) ((nb_card F u).le.trans (forbDeg_le_max F u)))
    omega

def corrConst (c : ℝ) (B : ℕ) : ℝ :=
  4 * c * B + c * B + (3 * B) * (3 * B + c) + 27 * (B : ℝ)^3

lemma corr_nonneg {c : ℝ} (hc : 0 ≤ c) (B : ℕ) : 0 ≤ corrConst c B := by
  unfold corrConst; positivity

lemma corr_bound {c h : ℝ} (hh : 1 ≤ h) (hc : 0 ≤ c) (hF : (maxForbDeg F : ℝ) ≤ c * h)
    (hs : Compatible F S) (hB : S.size ≤ B) : |correction F S| ≤ corrConst c B * h := by
  have h0 := compatible_bot hs
  have h1 := sum_gdeg_le hB h0
  have h2 := sum_fdeg_le hB h0
  have h3 : (S.pairs.card : ℝ) ≤ 3 * B := by exact_mod_cast card_pairs_le hB h0
  have h4 : (S.size : ℝ) ≤ B := by exact_mod_cast hB
  have h5 : (triangles S : ℝ) ≤ 27 * (B : ℝ)^3 * h :=
    (triangles_le hB h0).trans (le_mul_of_one_le_right (by positivity) hh)
  have h6 := (meanForbDeg_le_max F).trans hF
  have h7 : meanForbDeg F * S.size ≤ c * h * B := by gcongr
  have h8 : 0 ≤ meanForbDeg F * S.size := mul_nonneg (meanForbDeg_nonneg _) (by positivity)
  have h9 : ∑ v, (TdHost.forbDeg F v : ℝ) * ((S.gdeg v : ℝ) + S.fdeg v) ≤ c * h * (6 * B + 2 * B) := by
    calc _ ≤ ∑ v, c * h * ((S.gdeg v : ℝ) + S.fdeg v) := by
          apply sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (forbDeg_le_max F v)).trans hF) (by positivity)
      _ ≤ _ := by rw [← mul_sum,sum_add_distrib]; gcongr
  have h10 : 0 ≤ ∑ v, (TdHost.forbDeg F v : ℝ) * ((S.gdeg v : ℝ) + S.fdeg v) := by positivity
  obtain ⟨h11,h12⟩ := tri_diff F _ (notDiag_of_pairs h0)
  rw [tri_eq] at h11 h12
  have ha : (t3 F : ℝ) ≤ tri (S.pairs ∪ edges F) := by exact_mod_cast h11
  have hb : (tri (S.pairs ∪ edges F) : ℝ) ≤ t3 F + (S.pairs.card : ℝ) * (S.pairs.card + (maxForbDeg F : ℝ)) :=
    by exact_mod_cast h12
  have h13 : (tri (S.pairs ∪ edges F) : ℝ) ≤ t3 F + (3 * B) * (3 * B * h + c * h) := by
    have h14 := h3.trans (le_mul_of_one_le_right (by positivity) hh)
    exact hb.trans (by gcongr)
  unfold correction corrConst
  rw [abs_le]
  have ht : (0 : ℝ) ≤ triangles S := by positivity
  constructor <;> linarith

def psiConst (c : ℝ) (B : ℕ) := cPsi (c+1) B + corrConst c B

lemma raw_bound {c : ℝ} (hh : 1 ≤ meanDeg d) (hc : 1 ≤ c)
    (hF : (maxForbDeg F : ℝ) ≤ c * meanDeg d)
    (hd : ∀ v, (d v : ℝ) ≤ (c+1) * meanDeg d) (hs : Compatible F S) (hB : S.size ≤ B) :
    |rawPsi F d S| ≤ psiConst c B * meanDeg d := by
  rw [rawPsi,psiConst,add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_psi_le hh (by linarith) hd hB (compatible_bot hs))
    (corr_bound hh (by linarith) hF hs hB))

end TdHost.LocalLaw
end
end
