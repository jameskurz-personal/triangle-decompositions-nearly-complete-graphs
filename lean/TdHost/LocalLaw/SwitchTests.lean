module

public import TdHost.LocalLaw.Consequences
public import StsV4.Host.Switch
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Changing two forbidden pairs and the mean degree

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
open StsV4.Host

lemma Tests.change_fixed {ι : Type} {W W' : ι → Finset V} {R : ℕ} {k : ℝ} {t a δ : ℝ} {m : ℕ}
    (hs : Scale R t k (Fintype.card V)) {A : SimpleGraph V} (h : Tests k a W A)
    (hW : ∀ i, (W' i \ W i).card ≤ m) (hm : (m : ℝ) ≤ δ * t ^ 14) : Tests k (a + δ) W' A := by
  have hδ0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have h1 : δ * t ^ 14 < 0 := mul_neg_of_neg_of_pos hn (pow_pos hs.pos _)
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have h0 := h.mono hs.k_pos.le (show a ≤ a + δ by linarith)
  refine ⟨h0.rect, h0.rows, fun u i => ?_⟩
  have h1 := h.fixed u i
  rw [hs.rpow_row] at h1 ⊢
  have h2 : (nbh A u ∩ W' i).card ≤ (nbh A u ∩ W i).card + m := by
    refine le_trans (card_le_card (t := (nbh A u ∩ W i) ∪ (W' i \ W i)) fun x hx => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add_left (hW i) _))
    obtain ⟨h3, h4⟩ := mem_inter.1 hx
    by_cases h5 : x ∈ W i
    exacts [mem_union_left _ (mem_inter.2 ⟨h3, h5⟩), mem_union_right _ (mem_sdiff.2 ⟨h4, h5⟩)]
  have h3 : ((nbh A u ∩ W' i).card : ℝ) ≤ (nbh A u ∩ W i).card + m := by exact_mod_cast h2
  linarith

/-- **A bounded number of changes** in the graph and in the forbidden graph. -/
lemma tests_transfer {R : ℕ} {k : ℝ} {t a δ : ℝ} (hs : Scale R t k (Fintype.card V))
    {F F' A A' : SimpleGraph V} (h : Tests k a (nbh F) A) (E : Finset (Sym2 V))
    (hA : ∀ u v, s(u, v) ∉ E → (A'.Adj u v ↔ A.Adj u v))
    (hF : ∀ u v, s(u, v) ∉ E → F'.Adj u v → F.Adj u v) (hE : 4 * (E.card : ℝ) ≤ δ * t ^ 14) :
    Tests k (a + δ) (nbh F') A' := by
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  have h1 := Tests.perturb hs h (change_card hA) (δ := δ / 2) (by linarith)
  have h2 := h1.change_fixed hs (W' := nbh F') (m := E.card) (δ := δ / 2) (fun i => ?_) (by linarith)
  · rwa [add_assoc, add_halves] at h2
  · refine card_le_card_of_injOn (fun w => s(i, w)) (fun w hw => ?_)
      fun w _ w' _ h3 => Sym2.congr_right.1 h3
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hw
    by_contra h5
    exact h4 (mem_nbh.2 (hF _ _ h5 (mem_nbh.1 h3)))


lemma shift_test {k k' a : ℝ} {A : SimpleGraph V} (hn : (0 : ℝ) < Fintype.card V)
    (hk : 0 ≤ k) (hk' : 4096 ≤ k') (hgap : |k - k'| ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (H : Tests k a (nbh F) A) :
    Tests k' (a + 1/4) (nbh F) A := by
  have h1 : 1 ≤ k' := by linarith
  have h2 : 64 ≤ k' ^ (7/10 : ℝ) := by
    calc (64:ℝ) ≤ √k' := Real.le_sqrt_of_sq_le (by norm_num; linarith)
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have h3 : 64 ≤ k' ^ (9/10 : ℝ) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  have aux : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 64 ≤ k'^p → a * k^p + 1 ≤ (a + 1/4)*k'^p := by
    intro p hp hp' h
    have h4 : k^p ≤ k'^p + 1 := by
      calc k^p ≤ (k'+1)^p := Real.rpow_le_rpow hk (by linarith [(abs_le.1 hgap).2]) hp
        _ ≤ k'^p + 1^p := Real.rpow_add_le_add_rpow (by linarith) (by norm_num) hp hp'
        _ = _ := by rw [Real.one_rpow]
    linarith [mul_le_mul_of_nonneg_left h4 ha]
  have hrow : a*k^(7/10 : ℝ) ≤ (a+1/4)*k'^(7/10 : ℝ) := by
    linarith [aux (7/10) (by norm_num) (by norm_num) h2]
  refine ⟨fun S T => ?_,fun u v huv => (H.rows u v huv).trans hrow,fun u v => (H.fixed u v).trans hrow⟩
  set z := (S.card : ℝ)*T.card
  have hz : 0 ≤ z := by positivity
  have hz' : z / Fintype.card V ≤ √z := by
    have h4 : √z ≤ Fintype.card V := by
      have h5 : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
      have h6 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
      refine Real.sqrt_le_iff.2 ⟨hn.le,?_⟩
      unfold z; rw [sq]; gcongr
    rw [div_le_iff₀ hn]
    exact (Real.mul_self_sqrt hz).ge.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h4 : |k / Fintype.card V * z - k' / Fintype.card V * z| ≤ √z := by
    rw [← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hn,abs_of_nonneg hz]
    calc _ ≤ 1 / (Fintype.card V : ℝ) * z := by gcongr
      _ = z / Fintype.card V := by ring
      _ ≤ _ := hz'
  refine (abs_sub_le _ (k / Fintype.card V * z) _).trans ((add_le_add (H.rect S T) h4).trans ?_)
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right
    (aux (9/10) (by norm_num) (by norm_num) h3) (Real.sqrt_nonneg z)

variable {p q u v : V}

lemma bump_gap (d : V → ℕ) (hf : StsV4.Host.Fresh F p q u v) (hn : (0 : ℝ) < Fintype.card V) :
    |meanDeg (bumpTwo d p q u v) - meanDeg d| ≤ 1 := by
  rw [meanDeg,meanDeg,← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul,degSum,degSum,
    ← sum_sub_distrib]
  refine (sum_bound (C := 1) fun w _ => ?_).trans (by rw [card_univ,mul_one])
  have h1 := bumpTwo_le d hf w
  have h2 : (d w : ℝ) ≤ bumpTwo d p q u v w := by exact_mod_cast h1.1
  have h3 : (bumpTwo d p q u v w : ℝ) ≤ d w + (1:ℝ) := by exact_mod_cast h1.2
  rw [abs_le]; constructor <;> linarith

open Classical in
def marked (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :=
  (calZ a F d).filter fun P => Holds F P S

lemma sandwich {R : ℕ} {t : ℝ} (hf : StsV4.Host.Fresh F p q u v)
    (hs : Scale R t (meanDeg (bumpTwo d p q u v)) (Fintype.card V)) (ht : 4097 ≤ t) :
    marked (1/2) F (bumpTwo d p q u v) (twoPairs p q u v) ⊆ calZ 1 (addTwo F p q u v) d ∧
    calZ 1 (addTwo F p q u v) d ⊆ marked 2 F (bumpTwo d p q u v) (twoPairs p q u v) := by
  classical
  have ht' : t ≤ meanDeg (bumpTwo d p q u v) := by
    rw [← hs.pow]; simpa using pow_le_pow_right₀ hs.one_le (by norm_num : 1 ≤ 20)
  have hgap := bump_gap d hf hs.N_pos
  let E := ({s(p,q),s(u,v)} : Finset (Sym2 V))
  have hE : 4 * (E.card : ℝ) ≤ 1/4 * t^14 := by
    have he : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 from card_le_two)
    have h14 : t ≤ t^14 := by simpa using pow_le_pow_right₀ hs.one_le (by norm_num : 1 ≤ 14)
    linarith
  have hA : ∀ P : Finset (Finset V), ∀ x y, s(x,y) ∉ E →
      ((TdHost.freeLeave (addTwo F p q u v) P).Adj x y ↔ (TdHost.freeLeave F P).Adj x y) := by
    intro P x y h
    simp only [E,mem_insert,mem_singleton,not_or] at h
    rw [TdHost.freeLeave,freeLeave_two hf]
    simp [h,TdHost.freeLeave]
  constructor
  · intro P hp
    obtain ⟨hz,hp'⟩ := mem_filter.1 hp
    have hm := (mem_host_two hf).2 ⟨calZ_subset _ _ _ hz,hp'⟩
    have h1 := tests_transfer hs (tests_of_mem hz) E (hA P)
      (F' := addTwo F p q u v) (fun x y h h' => by
        simp only [E,mem_insert,mem_singleton,not_or] at h
        exact (addTwo_adj hf |>.mp h').resolve_right (not_or.2 h)) hE
    have h2 := shift_test hs.N_pos hs.k_pos.le (by linarith [(abs_le.1 hgap).2] : 4096 ≤ meanDeg d)
      hgap (by norm_num) (by norm_num) h1
    norm_num at h2
    exact mem_calZ.2 ⟨hm,fun _ _ h => h.2,h2.rect,h2.rows,h2.fixed⟩
  · intro P hp
    obtain ⟨hm,hp'⟩ := (mem_host_two hf).1 (calZ_subset _ _ _ hp)
    rw [abs_sub_comm] at hgap
    have h1 := shift_test hs.N_pos (meanDeg_nonneg d) (by linarith : 4096 ≤ meanDeg (bumpTwo d p q u v))
      hgap (by norm_num) (by norm_num) (tests_of_mem hp)
    have h2 := tests_transfer hs h1 E (fun x y h => (hA P x y h).symm)
      (F' := F) (fun x y _ h => (addTwo_adj hf).2 (Or.inl h)) hE
    have h3 := h2.mono hs.k_pos.le (by norm_num : (1:ℝ) + 1/4 + 1/4 ≤ 2)
    exact mem_filter.2 ⟨mem_calZ.2 ⟨hm,fun _ _ h => h.2,h3.rect,h3.rows,h3.fixed⟩,hp'⟩

end RealScale

end TdHost.LocalLaw
end
end
