module

public import TdHost.LocalLaw.Bounds

/-!
# Polynomial dependence on detached free pairs

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}

theorem exists_poly_raw {F : SimpleGraph V} {T : Prescription V} {E : Finset (Sym2 V)}
    (hE : Detached F T E) : ∃ q ∈ Poly (Sym2 V) 3, ∀ R ⊆ E, q R = rawPsi F d (T.addFree R) := by
  -- indicators
  have hx : ∀ e : Sym2 V, (mono {e} : Finset (Sym2 V) → ℝ) ∈ Poly (Sym2 V) 1 := fun e =>
    mono_mem (by simp)
  have c0 : ∀ (r : ℝ) (k : ℕ), (fun _ => r) ∈ Poly (Sym2 V) k := fun r k => const_mem r k
  have hdf : Disjoint T.free E := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e with | _ u v =>
    exact hE.isolated _ he' u (Sym2.mem_mk_left _ _) _ he (Sym2.mem_mk_left _ _)
  have hdp : Disjoint T.pairs E := by
    rw [Finset.disjoint_left]
    intro e he he'
    rcases mem_pairs.1 he with h | h
    · exact Finset.disjoint_left.1 hdf h he'
    · exact hE.notMem e he' h
  -- the statistics as polynomials
  let nf : Finset (Sym2 V) → ℝ := fun R => T.free.card + ∑ e ∈ E, mono {e} R * 1
  let fv : V → Finset (Sym2 V) → ℝ := fun v R =>
    T.fdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
  let gv : V → Finset (Sym2 V) → ℝ := fun v R =>
    T.gdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
  let tr : Finset (Sym2 V) → Finset (Sym2 V) → ℝ := fun G R =>
    ∑ W ∈ (univ : Finset V).powersetCard 3, mono (pairsOf W \ G) R
  have p1 : ∀ f : Sym2 V → ℝ, (fun R => ∑ e ∈ E, mono {e} R * f e) ∈ Poly (Sym2 V) 1 := fun f =>
    poly_sum fun e _ => poly_mul (hx e) (c0 _ 0) le_rfl
  have pnf : nf ∈ Poly (Sym2 V) 1 := poly_add (c0 _ _) (p1 _)
  have pfv : ∀ v, fv v ∈ Poly (Sym2 V) 1 := fun v => poly_add (c0 _ _) (p1 _)
  have pgv : ∀ v, gv v ∈ Poly (Sym2 V) 1 := fun v => poly_add (c0 _ _) (p1 _)
  have ptr : ∀ G, tr G ∈ Poly (Sym2 V) 3 := fun G => poly_sum fun W hW => mono_mem
    ((card_le_card sdiff_subset).trans (card_pairsOf (mem_powersetCard.1 hW).2).le)
  obtain ⟨q,hq,hqe⟩ := exists_poly_psi (d := d) hE
  refine ⟨fun R => q R + ((∑ v, (TdHost.forbDeg F v : ℝ) * (gv v R + fv v R)) / 2 -
    meanForbDeg F * (T.blocks.card + nf R) -
    (tr (T.pairs ∪ edges F) R - t3 F - tr T.pairs R)), ?_, fun R hR => ?_⟩
  · exact poly_add hq (poly_sub (Poly.mono (by norm_num : 1 ≤ 3)
      (poly_sub (poly_div _ (poly_sum fun v _ => poly_const_mul _ (poly_add (pgv v) (pfv v))))
        (poly_const_mul _ (poly_add (c0 _ _) pnf))))
      (poly_sub (poly_sub (ptr _) (c0 _ _)) (ptr _)))
  ·
    have hdR : Disjoint T.free R := hdf.mono_right hR
    have hdpR : Disjoint T.pairs R := hdp.mono_right hR
    have hind : ∀ v, ((R.filter fun e => v ∈ e).card : ℝ) =
        ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0) := fun v => by
      rw [← sum_indicator hR, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    have e1 : ((T.addFree R).free.card : ℝ) = nf R := by
      show ((T.free ∪ R).card : ℝ) = T.free.card + ∑ e ∈ E, mono {e} R * 1
      rw [card_union_of_disjoint hdR, ← sum_indicator hR]
      push_cast; simp
    have e2 : ∀ v, ((T.addFree R).fdeg v : ℝ) = fv v R := fun v => by
      show (((T.free ∪ R).filter fun e => v ∈ e).card : ℝ) =
        T.fdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
      rw [← hind, filter_union,card_union_of_disjoint (disjoint_filter_filter hdR),Nat.cast_add]; rfl
    have e3 : ∀ v, ((T.addFree R).gdeg v : ℝ) = gv v R := fun v => by
      show ((T.addFree R).gdeg v : ℝ) = T.gdeg v + ∑ e ∈ E, mono {e} R * (if v ∈ e then 1 else 0)
      rw [← hind, gdeg, addFree_pairs, filter_union,
        card_union_of_disjoint (disjoint_filter_filter hdpR), gdeg]
      push_cast; ring
    have e4 : ∀ G, (tri (G ∪ R) : ℝ) = tr G R := by
      intro G
      show _ = ∑ W ∈ (univ : Finset V).powersetCard 3, mono (pairsOf W \ G) R
      rw [tri, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun W _ => ?_
      have h1 : pairsOf W ⊆ G ∪ R ↔ pairsOf W \ G ⊆ R := by
        constructor
        · intro h e he
          obtain ⟨he1, he2⟩ := mem_sdiff.1 he
          exact (mem_union.1 (h he1)).resolve_left he2
        · intro h e he
          by_cases he2 : e ∈ G
          · exact mem_union_left _ he2
          · exact mem_union_right _ (h (mem_sdiff.2 ⟨he, he2⟩))
      by_cases h2 : pairsOf W ⊆ G ∪ R
      · simp [mono, h2, h1.1 h2]
      · have h3 : ¬pairsOf W \ G ⊆ R := fun h => h2 (h1.2 h)
        simp only [mono, h2, h3, ite_false, Nat.cast_zero]
    have e6 : (T.addFree R).blocks = T.blocks := rfl
    dsimp only
    rw [rawPsi,hqe R hR,correction,size,e6,triangles_eq,addFree_pairs,
      union_right_comm T.pairs R (edges F),e4 (T.pairs ∪ edges F),e4 T.pairs,Nat.cast_add,e1]
    simp only [e2,e3]

noncomputable def factorConst (C : ℝ) (B : ℕ) : ℝ :=
  C * (C + 2) + (C + 1) ^ (2 * B) * (1 + psiConst C B)

/-- **`M̂` has the product structure at clean steps,** with the polynomial `1 + Ψ / N` of degree
three. -/
theorem cleanFactor_Mhat {C θ : ℝ} (B : ℕ) (hh : 1 ≤ meanDeg d)
    (hhN : meanDeg d ≤ Fintype.card V) (hC : 1 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hF : (maxForbDeg F : ℝ) ≤ C * meanDeg d)
    (hd : ∀ v, |(d v : ℝ) - meanDeg d| ≤ C * θ * meanDeg d) :
    CleanFactor F (meanDeg d) (Mhat F d) B (factorConst C B) θ where
  zero S hS := by rw [Mhat, mainTerm_of_not_compatible hS, zero_mul]
  factor T E hT hE hB := by
    have hh0 : 0 < meanDeg d := by linarith
    have hN : (0 : ℝ) < Fintype.card V := card_pos_of hh
    have hw : 0 < weight (meanDeg d) T := by unfold weight; positivity
    have hC0 : 0 ≤ C := by linarith
    have hK : 1 ≤ C + 1 := by linarith
    have hcP : 0 ≤ psiConst C B := add_nonneg (cPsi_nonneg hK) (corr_nonneg hC0 B)
    have hd' : ∀ v, (d v : ℝ) ≤ (C + 1) * meanDeg d := fun v => by
      have h1 := (abs_le.1 (hd v)).2
      have h2 : C * θ * meanDeg d ≤ C * 1 * meanDeg d := by gcongr
      linarith
    obtain ⟨q, hq, hqe⟩ := exists_poly_raw (d := d) hE
    refine ⟨fun e => (meanDeg d)⁻¹ * pairFactor d e, fun R => mainTerm F d T / weight (meanDeg d) T *
      (1 + q R / Fintype.card V), poly_const_mul _ (poly_add (const_mem _ _) (poly_div _ hq)),
      fun e _ => ?_, fun R hR => ?_, fun R hR => ?_⟩
    · refine (pair_factor_close hh0 hθ0 hθ1 hC0 hd hN e).trans ?_
      have : 0 ≤ (C + 1) ^ (2 * B) * (1 + psiConst C B) * θ * (Fintype.card V : ℝ)⁻¹ := by
        positivity
      unfold factorConst
      linarith
    · obtain ⟨h1, h2⟩ := mainTerm_le (F := F) hh0 hd' hK T
      have h3 : mainTerm F d T / weight (meanDeg d) T ≤ (C + 1) ^ (2 * B) := by
        rw [div_le_iff₀ hw]
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hw.le)
        exact pow_le_pow_right₀ hK (by omega)
      have h4 : |1 + q R / Fintype.card V| ≤ 1 + psiConst C B := by
        rw [hqe R hR]
        have h5 := raw_bound hh hC hF hd' (B := B) (S := T.addFree R) (hE.compatible hT hR) (by
          have h6 : (T.addFree R).free.card ≤ T.free.card + R.card := card_union_le _ _
          have h7 := card_le_card hR
          have h8 : (T.addFree R).size = T.blocks.card + (T.addFree R).free.card := rfl
          rw [size] at hB
          omega)
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_div, abs_of_pos hN]
        refine add_le_add le_rfl ((div_le_iff₀ hN).2 (h5.trans ?_))
        gcongr
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ (C + 1) ^ (2 * B) * (1 + psiConst C B) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ C * (C + 2) := by positivity
          unfold factorConst; linarith
    · rw [Mhat, mainTerm_addFree hT hE R hR, prod_mul_distrib, prod_const,
        ← mul_assoc (meanDeg d ^ _), ← mul_pow, mul_inv_cancel₀ hh0.ne', one_pow, one_mul,
        ← hqe R hR]
      field_simp


end TdHost.LocalLaw
end
end
