module

public import TdHost.LocalLaw.SwitchCounts

/-!
# The signed triangle term in a four-vertex switch

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


open StsV4.Host
variable {p q u v : V} {κ c X : ℝ}

lemma two_size (F : SimpleGraph V) : ∀ {a b c e : V}, StsV4.Host.Fresh F a b c e → (twoPairs a b c e).free.card = 2 := by
    intro a b c e h
    rw [free_union, free_pair, free_pair, card_union_of_disjoint, card_singleton, card_singleton]
    exact disjoint_singleton.2 h.ne.symm
lemma two_fdeg (F : SimpleGraph V) : ∀ {a b c e : V}, StsV4.Host.Fresh F a b c e → ∀ v, (twoPairs a b c e).fdeg v =
      if v = a ∨ v = b ∨ v = c ∨ v = e then 1 else 0 := by
    intro a b c e h v
    have h1 : (twoPairs a b c e).free = {s(a, b), s(c, e)} := rfl
    obtain ⟨h2, h3, h4, h5, h6, h7, -, -⟩ := id h
    rw [fdeg, h1, filter_insert, filter_singleton]
    simp only [Sym2.mem_iff]
    by_cases ha : v = a
    · subst ha; simp [h4, h5]
    by_cases hb : v = b
    · subst hb; simp [h6, h7]
    by_cases hc : v = c ∨ v = e
    · simp [ha, hb, hc]
    · simp [ha, hb, hc]

lemma two_graph (hf : StsV4.Host.Fresh F p q u v) :
    (twoPairs p q u v).pairs ∪ edges F = edges (addTwo F p q u v) := by
  ext e
  induction e with | _ a b =>
  rw [mem_union,mem_edges,mem_edges,addTwo_adj hf]
  simp [twoPairs,pairs,blockPairs]
  tauto

lemma two_gdeg (p q u v w : V) : (twoPairs p q u v).gdeg w = (twoPairs p q u v).fdeg w := by
  simp [gdeg,fdeg,pairs,blockPairs,twoPairs]

lemma two_edge (hf : StsV4.Host.Fresh F p q u v) (hx : 1 ≤ X) (hd : ∀ w, |sigma d w| ≤ X) :
    |edgeSum (resid d (twoPairs p q u v)) (twoPairs p q u v).pairs| ≤ 8 * X^2 := by
  have hr : ∀ w, |resid d (twoPairs p q u v) w| ≤ 2*X := by
    intro w
    rw [show resid d (twoPairs p q u v) w = sigma d w - (twoPairs p q u v).fdeg w by
      unfold sigma resid; ring]
    refine (abs_sub _ _).trans ?_
    rw [two_fdeg F hf]
    split <;> norm_num <;> linarith [hd w]
  have h1 : (twoPairs p q u v).pairs = {s(p,q),s(u,v)} := by
    simp [pairs,blockPairs,twoPairs]
  rw [edgeSum,h1,sum_pair hf.ne.symm]
  refine (abs_add_le _ _).trans ?_
  simp only [Sym2.lift_mk,abs_mul]
  calc _ ≤ (2*X)*(2*X) + (2*X)*(2*X) := by gcongr <;> apply hr
       _ = _ := by ring

theorem switch_psi (h : StsV4.Host.Fresh F p q u v) (h' : StsV4.Host.Fresh F p u q v)
    (hh : 1 ≤ meanDeg d) (hx : 1 ≤ X) (hd : ∀ w, |sigma d w| ≤ X) :
    |rawPsi F d (twoPairs p u q v) - rawPsi F d (twoPairs p q u v) +
      ((t3 (addTwo F p u q v) : ℝ) - t3 (addTwo F p q u v))| ≤ 16 * X^2 / meanDeg d := by
  have he : ∀ w, (twoPairs p u q v).fdeg w = (twoPairs p q u v).fdeg w := by
    intro w
    rw [two_fdeg F h',two_fdeg F h]; congr 1; apply propext; tauto
  have hr : resid d (twoPairs p u q v) = resid d (twoPairs p q u v) := by
    funext w; simp only [resid,he]
  have eq : rawPsi F d (twoPairs p u q v) - rawPsi F d (twoPairs p q u v) +
      ((t3 (addTwo F p u q v) : ℝ) - t3 (addTwo F p q u v)) =
      (edgeSum (resid d (twoPairs p q u v)) (twoPairs p q u v).pairs -
        edgeSum (resid d (twoPairs p u q v)) (twoPairs p u q v).pairs) / meanDeg d := by
    simp only [rawPsi,psi,correction,size,two_graph h,two_graph h',tri_eq,two_gdeg,
      hr,he,two_size F h,two_size F h',blocks_union,blocks_pair]
    ring
  rw [eq,abs_div,abs_of_pos (zero_lt_one.trans_le hh)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  linarith [two_edge h hx hd,two_edge h' hx hd]

end TdHost.LocalLaw
end
end
