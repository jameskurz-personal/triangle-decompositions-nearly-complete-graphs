module

public import TdHost.LocalLaw.Weights

/-!
# Centered products on a subset of the clean steps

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

/-- The clean-step argument of StsV4.Local.centred_clean_le, allowing an arbitrary subset
of clean positions. This lets us omit just the positions that hit forbidden edges. -/
theorem centred_subset_le {F : SimpleGraph V} {h : ℝ} {f : Prescription V → ℝ} {B : ℕ} {C θ : ℝ}
    (hf : CleanFactor F h f B C θ) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hh : 1 ≤ h)
    (hhN : h ≤ Fintype.card V) {S : Prescription V} {X : Finset V} {x a b : V} {c : Links V m}
    (hm : 0 < m) (hB : S.size + 2 * m + 1 ≤ B) (hS : S.Within X) (hX : Fresh X c) (hx : x ∈ X)
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (hP : IsPacking (univ.image (linkBlock x c)))
    (J : Finset (Fin (m + 1))) (hJ : J ⊆ cleanSteps c)
    (hF : ∀ i ∈ J, ∀ u v, step a b c i = s(u, v) → ¬F.Adj u v) :
    |(Fintype.card V : ℝ) * centred h f S x a b c| ≤ 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1)) *
      (weight h S * (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c))) *
        θ ^ (J.card - 3) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V := by linarith
  have hh0 : 0 < h := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hw := weight_nonneg hh0.le S
  set st := step a b c with hst
  have hinj : ∀ i ∈ J, ∀ j, st i = st j → j = i := by
    intro i hi j hij
    refine (mem_cleanStep hP hX ha hb (hJ hi) (v := stepL a c i) (Sym2.mem_mk_left _ _)).2.1 j ?_
    rw [← hst, ← hij]; exact Sym2.mem_mk_left _ _
  have hcardJ : (J.image st).card = J.card :=
    card_image_of_injOn fun i hi j _ hij => (hinj i hi j hij).symm
  set W : ℝ := weight h S * (((Fintype.card V : ℝ)⁻¹) ^ (2 * numLinks c) * (h⁻¹) ^ (m - numLinks c))
    with hW
  have hW0 : 0 ≤ W := by positivity
  -- the sum over the choices at the clean steps
  have key : ∀ K₀ ∈ Jᶜ.powerset, |∑ R ∈ J.powerset, (Fintype.card V : ℝ) *
      ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R)))| ≤
      C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := by
    intro K₀ hK₀
    have hK₀' : ∀ i ∈ K₀, i ∉ J := fun i hi => mem_compl.1 (mem_powerset.1 hK₀ hi)
    set T₀ := S ∪ chain x a b c (K₀ ∪ J) with hT₀
    have hT : ∀ R ⊆ J, S ∪ chain x a b c (K₀ ∪ (J \ R)) = T₀.addFree (R.image st) := by
      intro R hR
      ext z
      · rfl
      · simp only [hT₀, chain, Prescription.addFree, free_union, mem_union, mem_image, mem_compl,
          mem_sdiff, not_or, not_and, not_not]
        constructor
        · rintro (h1 | ⟨i, ⟨h1, h2⟩, h3⟩)
          · exact Or.inl (Or.inl h1)
          · by_cases hi : i ∈ J
            · exact Or.inr ⟨i, h2 hi, h3⟩
            · exact Or.inl (Or.inr ⟨i, ⟨h1, hi⟩, h3⟩)
        · rintro ((h1 | ⟨i, ⟨h1, h2⟩, h3⟩) | ⟨i, h1, h3⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨i, ⟨h1, fun h4 => absurd h4 h2⟩, h3⟩
          · exact Or.inr ⟨i, ⟨fun h4 => hK₀' i h4 (hR h1), fun _ => h1⟩, h3⟩
    by_cases hc : Compatible F T₀
    swap
    · rw [sum_eq_zero, abs_zero]
      · positivity
      · intro R hR
        rw [word, hf.zero, mul_zero, mul_zero, mul_zero]
        rw [hT R (mem_powerset.1 hR)]
        exact fun h1 => hc (h1.mono (Subset.refl _) subset_union_left)
    -- the clean steps are detached
    have hdet : Detached F T₀ (J.image st) := by
      have hends : ∀ e ∈ J.image st, ∀ v ∈ e, ∃ i ∈ J, st i = e ∧ v ∉ X ∧
          (∀ j, v ∈ st j → j = i) ∧ ∃ k, Single c k ∧ v ∈ link c k := by
        intro e he v hv
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        exact ⟨i, hi, rfl, mem_cleanStep hP hX ha hb (hJ hi) hv⟩
      -- the two points of a clean step are in different links
      have hdiff : ∀ i ∈ J, ∀ j, ¬(stepL a c i ∈ link c j ∧ stepR b c i ∈ link c j) := by
        rintro i hi j ⟨h1, h2⟩
        obtain ⟨k, l, hk, hl, h3, h4⟩ := mem_cleanSteps.1 (hJ hi)
        have h5 : j = k := h3 j (link_eq_of_share hP h1
          (by rw [hk, stepL_succ]; exact Sym2.mem_mk_right _ _))
        have h6 : j = l := h4 j (link_eq_of_share hP h2
          (by rw [hl, stepR_castSucc]; exact Sym2.mem_mk_left _ _))
        rw [hk, ← h5, h6] at hl
        exact absurd (congrArg Fin.val hl) (by simp)
      have hmemlink : ∀ i ∈ J, (∃ j, stepL a c i ∈ link c j) := by
        intro i hi
        obtain ⟨k, l, hk, hl, h3, h4⟩ := mem_cleanSteps.1 (hJ hi)
        exact ⟨k, by rw [hk, stepL_succ]; exact Sym2.mem_mk_right _ _⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        rw [hst, step, Sym2.mk_isDiag_iff]
        intro h1
        obtain ⟨j, hj⟩ := hmemlink i hi
        exact hdiff i hi j ⟨hj, h1 ▸ hj⟩
      · intro u v huv
        obtain ⟨i, hi, h1⟩ := mem_image.1 huv
        exact hF i hi u v h1
      · intro e he h1
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        rw [hst, step] at h1
        obtain ⟨-, D, hD, h2, h3⟩ := mem_blockPairs.1 h1
        have hL := mem_cleanStep hP hX ha hb (hJ hi) (v := stepL a c i) (Sym2.mem_mk_left _ _)
        have hR := mem_cleanStep hP hX ha hb (hJ hi) (v := stepR b c i) (Sym2.mem_mk_right _ _)
        rcases mem_union.1 hD with hD | hD
        · exact hL.1 (hS.1 D hD _ h2)
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hD
          have h4 : ∀ v, v ∉ X → v ∈ linkBlock x c j → v ∈ link c j := by
            intro v hv hv'
            simp only [linkBlock, mem_insert, mem_singleton] at hv'
            rcases hv' with rfl | hv'
            · exact absurd hx hv
            · exact Sym2.mem_iff.2 hv'
          exact hdiff i hi j ⟨h4 _ hL.1 h2, h4 _ hR.1 h3⟩
      · intro e he v hv e' he' hv'
        obtain ⟨i, hi, -, h1, h2, -⟩ := hends e he v hv
        rcases mem_union.1 he' with he' | he'
        · exact h1 (hS.2 e' he' v hv')
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 he'
          rw [h2 j hv'] at hj
          exact mem_compl.1 hj (mem_union_right _ hi)
      · intro e he e' he' v hv hv'
        obtain ⟨i, hi, h3, h1, h2, -⟩ := hends e he v hv
        obtain ⟨j, hj, h4, -⟩ := hends e' he' v hv'
        rw [← h3, ← h4, h2 j (h4 ▸ hv')]
    have hKJ : (K₀ ∪ J).card = K₀.card + J.card :=
      card_union_of_disjoint (Finset.disjoint_left.2 hK₀')
    have hKJ' : K₀.card + J.card ≤ m + 1 := by
      rw [← hKJ]; simpa using card_le_univ (K₀ ∪ J)
    have hsize : T₀.size + (J.image st).card ≤ B := by
      have h1 := size_union_le S (chain x a b c (K₀ ∪ J))
      have h2 : (chain x a b c (K₀ ∪ J)).blocks.card ≤ m := card_image_le.trans (by simp)
      have h3 : (chain x a b c (K₀ ∪ J)).free.card ≤ m + 1 - (K₀.card + J.card) := by
        refine card_image_le.trans ?_
        rw [card_compl, hKJ, Fintype.card_fin]
      have h1' : (chain x a b c (K₀ ∪ J)).size = (chain x a b c (K₀ ∪ J)).blocks.card +
        (chain x a b c (K₀ ∪ J)).free.card := rfl
      rw [hcardJ, hT₀]
      omega
    obtain ⟨u, q, hq, hu, hqC, hfac⟩ := hf.factor T₀ (J.image st) hc hdet hsize
    -- rewrite the sum as a sum over the choices
    set pref : ℝ := (-1) ^ K₀.card * ((Fintype.card V : ℝ) * (((Fintype.card V : ℝ)⁻¹) ^ K₀.card *
      (h⁻¹) ^ (m + 1 - (K₀.card + J.card)))) * weight h T₀ with hpref
    have hterm : ∀ R ∈ J.powerset, (Fintype.card V : ℝ) *
        ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))) =
        pref * ((∏ e ∈ R.image st, u e) * (-(Fintype.card V : ℝ)⁻¹) ^ (J.image st \ R.image st).card *
          q (R.image st)) := by
      intro R hR
      have hRJ := mem_powerset.1 hR
      have h1 : (K₀ ∪ (J \ R)).card = K₀.card + (J \ R).card :=
        card_union_of_disjoint (Finset.disjoint_left.2 fun i hi h2 => hK₀' i hi (mem_sdiff.1 h2).1)
      have h2 : (R.image st).card = R.card :=
        card_image_of_injOn fun i hi j _ hij => (hinj i (hRJ hi) j hij).symm
      have h3 : (J.image st \ R.image st).card = (J \ R).card := by
        rw [card_sdiff_of_subset (image_subset_image hRJ), hcardJ, h2, card_sdiff_of_subset hRJ]
      have h4 := card_sdiff_add_card_eq_card hRJ
      have h5 : m + 1 - (K₀.card + (J \ R).card) = (m + 1 - (K₀.card + J.card)) + R.card := by omega
      have h6 : (h⁻¹) ^ R.card * h ^ R.card = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hh0.ne', one_pow]
      rw [word, hT R hRJ, hfac _ (image_subset_image hRJ), h1, h2, h3, h5, pow_add, pow_add, pow_add,
        hpref, neg_pow ((Fintype.card V : ℝ)⁻¹)]
      linear_combination ((Fintype.card V : ℝ) * (-1) ^ K₀.card * (-1) ^ (J \ R).card *
        ((Fintype.card V : ℝ)⁻¹) ^ K₀.card * ((Fintype.card V : ℝ)⁻¹) ^ (J \ R).card *
        (h⁻¹) ^ (m + 1 - (K₀.card + J.card)) * weight h T₀ * (∏ e ∈ R.image st, u e) *
        q (R.image st)) * h6
    have hsum : ∑ R ∈ J.powerset, (Fintype.card V : ℝ) *
        ((-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))) =
        pref * choiceSum u (Fintype.card V : ℝ)⁻¹ (J.image st) q := by
      rw [sum_congr rfl hterm, ← mul_sum, choiceSum, powerset_image, sum_image]
      intro R hR R' hR' hRR
      have h7 : ∀ R₁ R₂ : Finset (Fin (m + 1)), R₁ ⊆ J → R₁.image st = R₂.image st → R₁ ⊆ R₂ := by
        intro R₁ R₂ h8 h9 i hi
        have h10 : st i ∈ R₂.image st := h9 ▸ mem_image_of_mem _ hi
        obtain ⟨j, hj, hij⟩ := mem_image.1 h10
        rwa [← hinj i (h8 hi) j hij.symm]
      exact Subset.antisymm (h7 R R' (mem_powerset.1 hR) hRR)
        (h7 R' R (mem_powerset.1 hR') hRR.symm)
    have hNi : 0 ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 hN.le
    have hgain := abs_choiceSum_le (c := 2 * C) hNi hθ0 hθ1 (by positivity) (J.image st) 3 q C hq hqC
      (fun e he => by
        have h1 := hu e he
        have h2 : C * θ * (Fintype.card V : ℝ)⁻¹ ≤ C * (Fintype.card V : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hNi
          exact mul_le_of_le_one_right hC0 hθ1
        have h3 : (Fintype.card V : ℝ)⁻¹ ≤ C * (Fintype.card V : ℝ)⁻¹ :=
          le_mul_of_one_le_left hNi hC
        have h4 := abs_sub_abs_le_abs_sub (u e) (Fintype.card V : ℝ)⁻¹
        rw [abs_of_nonneg hNi] at h4
        linarith)
      (fun e he => (hu e he).trans (by
        have : 0 ≤ C * θ * (Fintype.card V : ℝ)⁻¹ := by positivity
        linarith))
    rw [hcardJ] at hgain
    rw [hsum, abs_mul]
    have hprefabs : |pref| * ((Fintype.card V : ℝ)⁻¹) ^ J.card ≤ W := by
      have h1 := word_weight_le hh hhN hm hS hX ha hb hab hP (K₀ ∪ J)
      rw [hKJ, pow_add] at h1
      rw [hpref, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (weight_nonneg hh0.le _), abs_of_nonneg (by positivity)]
      calc _ = _ := by ring
        _ ≤ _ := h1
    have h6C : (1 : ℝ) ≤ 6 * C := by linarith
    calc |pref| * |choiceSum u (Fintype.card V : ℝ)⁻¹ (J.image st) q|
        ≤ |pref| * (C * (3 * (2 * C) * (Fintype.card V : ℝ)⁻¹) ^ J.card * θ ^ (J.card - 3)) :=
          mul_le_mul_of_nonneg_left hgain (abs_nonneg _)
      _ = C * (6 * C) ^ J.card * (|pref| * ((Fintype.card V : ℝ)⁻¹) ^ J.card) *
            θ ^ (J.card - 3) := by rw [mul_pow (3 * (2 * C))]; ring
      _ ≤ C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := by
          have h7 : J.card ≤ m + 1 := by omega
          gcongr
  rw [centred, sum_split J, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ K₀ ∈ Jᶜ.powerset, |(Fintype.card V : ℝ) * ∑ R ∈ J.powerset,
      (-1) ^ (K₀ ∪ (J \ R)).card * word h f S x a b c (K₀ ∪ (J \ R))| ≤
      C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3) := fun K₀ hK₀ => by
    rw [mul_sum]; exact key K₀ hK₀
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul, card_powerset]
  have h2 : ((2 ^ (Jᶜ).card : ℕ) : ℝ) ≤ 2 ^ (m + 1) := by
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    simpa using card_le_univ Jᶜ
  calc _ ≤ 2 ^ (m + 1) * (C * (6 * C) ^ (m + 1) * W * θ ^ (J.card - 3)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

end TdHost.LocalLaw
end
end
