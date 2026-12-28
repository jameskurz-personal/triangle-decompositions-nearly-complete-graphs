module

public import TdHost.LocalLaw.Switch

/-!
# Section 4. A local law of second order with a forbidden graph

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


open RealScale

/-- Convert the count estimate in Lemma 3.2, including the empty case. -/
theorem SmoothingInput.of_counts {a a' C : ℝ} {K : ℕ} (haa : a ≤ a') (hc : 0 ≤ C)
    (h : (Zcount a' F d : ℝ) - Zcount a F d ≤ C / (Fintype.card V : ℝ)^K * Zcount a' F d) :
    SmoothingInput a a' F d K C := by
  refine ⟨?_⟩
  rw [card_sdiff_of_subset (calZ_mono haa F d),Nat.cast_sub (card_le_card (calZ_mono haa F d))]
  change ((Zcount a' F d : ℝ) - Zcount a F d) / Zcount a' F d ≤ _
  rcases Nat.eq_zero_or_pos (Zcount a' F d) with hz | hz
  · rw [hz,Nat.cast_zero,div_zero]; positivity
  rw [div_le_iff₀ (by exact_mod_cast hz : (0:ℝ) < Zcount a' F d),← div_eq_mul_inv]
  exact h

/-- Raise the exponent by one in Lemma 3.2 to absorb its constant at large N. -/
theorem SmoothingInput.of_smoothing {a a' C : ℝ} {K : ℕ} (haa : a ≤ a') (hc : 0 < C)
    (hn : C ≤ Fintype.card V)
    (h : (Zcount a' F d : ℝ) - Zcount a F d ≤ C / (Fintype.card V : ℝ)^(K+1) * Zcount a' F d) :
    SmoothingInput a a' F d K 1 :=
  (SmoothingInput.of_counts haa hc.le h).tighten (hc.trans_le hn) hn

/-- Equation (4.2), written with the vertex contributions inside a single sum. -/
theorem Psi_formula (d : V → ℕ) (hs : Compatible F S) :
    Psi F d S =
      (∑ v, (gammaOf d * ((S.fdeg v : ℝ)^2 - 2 * sigma d v * S.fdeg v) +
        ((S.gdeg v).choose 2 : ℝ) / 2 - S.gdeg v * resid d S v / 2 +
        TdHost.forbDeg F v * ((S.gdeg v : ℝ) + S.fdeg v) / 2)) -
      edgeSum (resid d S) S.pairs / meanDeg d + S.free.card / 2 +
      ((S.free.card : ℝ)^2 - S.free.card * betaOf d ^ 2) / meanDeg d +
      (3/2 - meanDeg d) * S.blocks.card -
      meanForbDeg F * ((S.free.card : ℝ) + S.blocks.card) -
      ((tri (S.pairs ∪ edges F) : ℝ) - t3 F) := by
  classical
  have h : (∑ v, resid d S v ^ 2) - degVar d =
      ∑ v, ((S.fdeg v : ℝ)^2 - 2 * sigma d v * S.fdeg v) := by
    rw [degVar,← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by unfold resid sigma; ring
  rw [Psi,ite_eq_left hs,rawPsi,psi,correction,size,Nat.cast_add,h]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum]
  ring

/-- Lemma 4.3 summed over marked configurations, indexed by their forward interiors.
For the two comparisons the swap witnesses are edge_comparison and BlockBase.swapEquiv.
Their marked bijections are markedEquiv and blockMarkedEquiv in StsV4.Local. -/
theorem paired_sums {R m K : ℕ} {C t a : ℝ}
    (hs : Scale R t (meanDeg d) (Fintype.card V)) (ha : 0 < a)
    (hz : 2 * (4 * ((S.size + 2*(2*m+3) : ℕ) : ℝ)) / a ≤ t)
    (sm : SmoothingInput (a/2) a F d K C) (hc : 0 ≤ C)
    (x u v : V) (Y : Finset V) (L : V → Finset (Interior V m))
    (W : V → Interior V m → Finset (Interior V m))
    (he : ∀ y ∈ Y, ∀ I ∈ L y, ∀ J ∈ W y I,
      SwapEquiv (S ∪ toggle x u v I ∪ toggle y v u J)
        (S ∪ toggle x v u I.rev ∪ toggle y u v J.rev)) :
    (∑ y ∈ Y, ∑ I ∈ L y, ∑ J ∈ W y I, Mhat F d (S ∪ toggle x u v I ∪ toggle y v u J)) =
      (∑ y ∈ Y, ∑ I ∈ L y, ∑ J ∈ W y I, Mhat F d (S ∪ toggle x v u I.rev ∪ toggle y u v J.rev)) ∧
    |(∑ y ∈ Y, ∑ I ∈ L y, ∑ J ∈ W y I, prob F (calZ a F d) (S ∪ toggle x u v I ∪ toggle y v u J)) -
      ∑ y ∈ Y, ∑ I ∈ L y, ∑ J ∈ W y I, prob F (calZ a F d) (S ∪ toggle x v u I.rev ∪ toggle y u v J.rev)| ≤
      (Fintype.card V : ℝ)^(4*m+3) * (C * ((Fintype.card V : ℝ)^K)⁻¹) := by
  constructor
  · exact sum_congr rfl fun y hy => sum_congr rfl fun I hi => sum_congr rfl fun J hj =>
      swap_Mhat F d (he y hy I hi J hj)
  set N := (Fintype.card V : ℝ)
  have hN := hs.N_pos
  have hi : ∀ U : Finset (Interior V m), (U.card : ℝ) ≤ N^(2*m+1) := by
    intro U
    have h1 : U.card ≤ Fintype.card V ^ (2*m+1) := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_add]
      congr 1; ring
    unfold N; exact_mod_cast h1
  have hy : (Y.card : ℝ) ≤ N := Nat.cast_le.2 (card_le_univ _)
  let e := C * (N^K)⁻¹
  have h0 : 0 ≤ e := by unfold e; positivity
  rw [show N^(4*m+3) * (C * (N^K)⁻¹) = N * (N^(2*m+1) * (N^(2*m+1) * e)) by unfold e; ring]
  rw [← sum_sub_distrib]
  refine (sum_bound (C := N^(2*m+1) * (N^(2*m+1) * e)) fun y hY => ?_).trans
    (mul_le_mul_of_nonneg_right hy (by positivity))
  rw [← sum_sub_distrib]
  refine (sum_bound (C := N^(2*m+1)*e) fun I hI => ?_).trans
    (mul_le_mul_of_nonneg_right (hi _) (by positivity))
  rw [← sum_sub_distrib]
  refine (sum_bound (C := e) fun J hJ => ?_).trans (mul_le_mul_of_nonneg_right (hi _) h0)
  refine (paired hs ha hz sm (he y hY I hI J hJ) ?_).2
  have h1 := size_union_le (S ∪ toggle x u v I) (toggle y v u J)
  have h2 := size_union_le S (toggle x u v I)
  have h3 := size_toggle_le x u v I
  have h4 := size_toggle_le y v u J
  omega

/-- Lemma 4.4, with an explicit size-dependent constant. -/
theorem crude_bound {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → SmoothingInput (a/2) a F d (smoothPower (links κ) B) 1 →
      0 < Zcount a F d → ∀ S : Prescription V, S.size ≤ B →
        prob F (calZ a F d) S ≤ inputConst (max 1 c) B * weight (meanDeg d) S := by
  obtain ⟨N,hN⟩ := uniform_hyp hk ha c B
  exact ⟨N,fun hn h sm hz => (hN hn h sm hz).2.1⟩

/-- info: 'TdHost.LocalLaw.SmoothingInput.of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.SmoothingInput.of_counts

/-- info: 'TdHost.LocalLaw.SmoothingInput.of_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.SmoothingInput.of_smoothing

/-- info: 'TdHost.LocalLaw.SmoothingInput.tighten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.SmoothingInput.tighten

/-- info: 'TdHost.LocalLaw.Mhat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.Mhat_eq

/-- info: 'TdHost.LocalLaw.Mhat_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.Mhat_empty

/-- info: 'TdHost.LocalLaw.Psi_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.Psi_formula

/-- info: 'TdHost.LocalLaw.swap_Mhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.swap_Mhat

/-- info: 'TdHost.LocalLaw.marginal_prob_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.marginal_prob_free

/-- info: 'TdHost.LocalLaw.marginal_prob_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.marginal_prob_block

/-- info: 'TdHost.LocalLaw.marginal_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.marginal_free

/-- info: 'TdHost.LocalLaw.marginal_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.marginal_block

/-- info: 'TdHost.LocalLaw.RealScale.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.RealScale.paired

/-- info: 'TdHost.LocalLaw.paired_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.paired_sums

/-- info: 'TdHost.LocalLaw.RealScale.crude_bound_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.RealScale.crude_bound_scale

/-- info: 'TdHost.LocalLaw.crude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.crude_bound

/-- info: 'TdHost.LocalLaw.centred_subset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.centred_subset_le

/-- info: 'TdHost.LocalLaw.two_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.two_labels

/-- info: 'TdHost.LocalLaw.sum_twice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.sum_twice_le

/-- info: 'TdHost.LocalLaw.center_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.center_bound

/-- info: 'TdHost.LocalLaw.exists_poly_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.exists_poly_raw

/-- info: 'TdHost.LocalLaw.cleanFactor_Mhat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.cleanFactor_Mhat

/-- info: 'TdHost.LocalLaw.secondOrderHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.secondOrderHyp

/-- info: 'TdHost.LocalLaw.RealScale.hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.RealScale.hypotheses

/-- info: 'TdHost.LocalLaw.contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.contraction

/-- info: 'TdHost.LocalLaw.iterateLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.iterateLaw

/-- info: 'TdHost.LocalLaw.uniform_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.uniform_hyp

/-- info: 'TdHost.LocalLaw.local_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.local_law

/-- info: 'TdHost.LocalLaw.freeProb_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.freeProb_eq

/-- info: 'TdHost.LocalLaw.pair_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.pair_psi

/-- info: 'TdHost.LocalLaw.one_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.one_pair

/-- info: 'TdHost.LocalLaw.RealScale.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.RealScale.sandwich

/-- info: 'TdHost.LocalLaw.RealScale.count_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.RealScale.count_estimate

/-- info: 'TdHost.LocalLaw.switch_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.switch_psi

/-- info: 'TdHost.LocalLaw.switch_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TdHost.LocalLaw.switch_law

/-- info: 'StsV4.Local.markedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StsV4.Local.markedEquiv

/-- info: 'StsV4.Local.blockMarkedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StsV4.Local.blockMarkedEquiv

/-- info: 'StsV4.Local.paired_toggles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StsV4.Local.paired_toggles

end TdHost.LocalLaw
end
end
