module

public import TdHost.LocalLaw.SwitchTests

/-!
# From marked packings to restricted counts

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

variable {p q u v : V} {κ c X : ℝ}

lemma marked_card (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :
    ((marked a F d S).card : ℝ) = prob F (calZ a F d) S * Zcount a F d := by
  classical
  exact card_holds F (calZ a F d) S

lemma marked_gap {a b : ℝ} (hab : a ≤ b) (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :
    marked a F d S ⊆ marked b F d S ∧
    ((marked b F d S).card : ℝ) - (marked a F d S).card ≤ Zcount b F d - (Zcount a F d : ℝ) := by
  classical
  have sub := calZ_mono hab F d
  have hm : marked a F d S ⊆ marked b F d S :=
    fun _ h => mem_filter.2 ⟨sub (mem_filter.1 h).1,(mem_filter.1 h).2⟩
  have hs : marked b F d S \ marked a F d S ⊆ calZ b F d \ calZ a F d := by
    intro P h
    obtain ⟨h1,h2⟩ := mem_sdiff.1 h
    obtain ⟨h3,h4⟩ := mem_filter.1 h1
    exact mem_sdiff.2 ⟨h3,fun h => h2 (mem_filter.2 ⟨h,h4⟩)⟩
  have h := card_le_card hs
  rw [card_sdiff_of_subset hm,card_sdiff_of_subset sub] at h
  refine ⟨hm,?_⟩
  rw [Zcount,Zcount,← Nat.cast_sub (card_le_card hm),← Nat.cast_sub (card_le_card sub)]
  exact_mod_cast h

lemma smooth_gap (hn : (2:ℝ) ≤ Fintype.card V) (sm : SmoothingInput (1/2) 2 F d 4 1) :
    Zcount 2 F d - (Zcount (1/2) F d : ℝ) ≤
      2 * ((Fintype.card V : ℝ)^4)⁻¹ * Zcount 1 F d := by
  have hsub := calZ_mono (by norm_num : (1:ℝ)/2 ≤ 2) F d
  have hm : (Zcount (1/2) F d : ℝ) ≤ Zcount 1 F d :=
    Nat.cast_le.2 (Zcount_mono (by norm_num) F d)
  have h1 := sm.boundary
  rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),one_mul] at h1
  rcases Nat.eq_zero_or_pos (Zcount 2 F d) with h0 | h0
  · rw [h0,Nat.cast_zero,zero_sub]
    exact (neg_nonpos.2 (by positivity)).trans (by positivity)
  have hp : (0:ℝ) < Zcount 2 F d := by exact_mod_cast h0
  have h2 : (Zcount 2 F d : ℝ) - Zcount (1/2) F d ≤
      ((Fintype.card V : ℝ)^4)⁻¹ * Zcount 2 F d := (div_le_iff₀ hp).1 h1
  have h3 : ((Fintype.card V : ℝ)^4)⁻¹ ≤ 1/2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num) hn 4])
  have h4 : (Zcount 2 F d : ℝ) ≤ 2 * Zcount 1 F d := by
    linarith [mul_le_mul_of_nonneg_right h3 hp.le]
  exact h2.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (by ring)))

lemma count_gap {R : ℕ} {t : ℝ} (hf : StsV4.Host.Fresh F p q u v)
    (hs : Scale R t (meanDeg (bumpTwo d p q u v)) (Fintype.card V)) (ht : 4097 ≤ t)
    (sm : SmoothingInput (1/2) 2 F (bumpTwo d p q u v) 4 1) :
    |(Zcount 1 (addTwo F p q u v) d : ℝ) -
      prob F (calZ 1 F (bumpTwo d p q u v)) (twoPairs p q u v) * Zcount 1 F (bumpTwo d p q u v)| ≤
      2 * ((Fintype.card V : ℝ)^4)⁻¹ * Zcount 1 F (bumpTwo d p q u v) := by
  have hn : (2:ℝ) ≤ Fintype.card V := by
    have h1 : t ≤ meanDeg (bumpTwo d p q u v) := by
      rw [← hs.pow]; simpa using pow_le_pow_right₀ hs.one_le (by norm_num : 1 ≤ 20)
    linarith [hs.k_le_N]
  obtain ⟨h1,h2⟩ := sandwich hf hs ht
  have h3 := (marked_gap (by norm_num : (1:ℝ)/2 ≤ 1) F (bumpTwo d p q u v) (twoPairs p q u v)).1
  have h4 := (marked_gap (by norm_num : (1:ℝ) ≤ 2) F (bumpTwo d p q u v) (twoPairs p q u v)).1
  have h5 := (marked_gap (by norm_num : (1:ℝ)/2 ≤ 2) F (bumpTwo d p q u v)
    (twoPairs p q u v)).2.trans (smooth_gap hn sm)
  have cast : ∀ {U W : Finset (Finset (Finset V))}, U ⊆ W → (U.card : ℝ) ≤ W.card :=
    fun h => Nat.cast_le.2 (card_le_card h)
  rw [← marked_card,abs_le]
  unfold Zcount at *
  constructor <;> linarith only [h5,cast h1,cast h2,cast h3,cast h4]

def errConst (κ c : ℝ) := 16 * (2 + |lawBound κ c 2|)

lemma weight_eps (S : Prescription V) (hS : S.size ≤ 2)
    (hh : 1 ≤ meanDeg d) (hhN : meanDeg d ≤ Fintype.card V) (hx : 1 ≤ X) (F : SimpleGraph V) :
    ((Fintype.card V : ℝ)^4)⁻¹ ≤ weight (meanDeg d) S * epsStar F d X := by
  rw [show (4:ℕ) = 2+2 by decide,pow_add,mul_inv]
  exact mul_le_mul (weight_ge (hh.trans hhN) hh 2 hS) (inv_sq_le hh hx F) (by positivity)
    (weight_nonneg (by positivity) _)

def center (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :=
  mainTerm F d S * Zcount 1 F d

def estimate (κ c X : ℝ) (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) (z : ℝ) :=
  |z - center F d S * (1 + rawPsi F d S / Fintype.card V)| ≤
    center F d S * (errConst κ c * epsStar F d X)

set_option maxHeartbeats 700000 in
theorem count_estimate (hk : 0 < κ) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
      {d : V → ℕ} {X : ℝ} {p q u v : V}, N₀ ≤ Fintype.card V →
      StsV4.Host.Fresh F p q u v → ∀ d' : V → ℕ, d' = bumpTwo d p q u v →
      Window κ c F d' X → SmoothingInput (1/2) 2 F d' 4 1 →
      SmoothingInput (1/2) 1 F d' (power κ 2) 1 →
      estimate κ c X F d' (twoPairs p q u v) (Zcount 1 (addTwo F p q u v) d) := by
  obtain ⟨N,hN⟩ := local_law hk (by norm_num : (0:ℝ) < 1) c 2
  obtain ⟨N',ht⟩ := regular hk c 1
  obtain ⟨N'',hl⟩ := large_scale hk 4097
  refine ⟨max N (max N' N''),?_⟩
  intro V _ _ F d X p q u v hn hf d' hd h sm sm'
  simp only [max_le_iff] at hn
  obtain ⟨hh,hx,_,hhN⟩ := ht hn.2.1 h
  obtain ⟨hs,ht',_⟩ := hl hn.2.2 h
  have hgap := count_gap hf (d := d) (R := expo κ) (t := root d') (by rw [← hd]; exact hs) ht' (hd ▸ sm)
  rw [← hd] at hgap
  let S := twoPairs p q u v
  have hS : S.size ≤ 2 := twoPairs_size
  have hc := twoPairs_compatible hf
  have hm := mainTerm_ge hc hS hs.one_le_k (fun w => by simpa using h.lower hh hx w)
  norm_num at hm
  have hw := weight_eps S hS hs.one_le_k hhN h.one F
  have he := eps_nonneg F hs.one_le_k h.one
  have hw0 := weight_nonneg hs.k_pos.le S
  unfold estimate center
  rcases Nat.eq_zero_or_pos (Zcount 1 F d') with hz | hz
  · simpa [hz] using hgap
  have h1 := hN hn.1 h sm' hz S hS
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (Zcount 1 F d'))
  rw [← abs_of_nonneg (show (0:ℝ) ≤ Zcount 1 F d' by positivity)] at h2
  rw [← abs_mul,abs_of_nonneg (show (0:ℝ) ≤ Zcount 1 F d' by positivity),sub_mul] at h2
  rw [Mhat] at h2
  rw [mul_right_comm (mainTerm F d' (twoPairs p q u v))]
  refine (abs_sub_le _ _ _).trans ((add_le_add hgap h2).trans ?_)
  have h3 := hw.trans (mul_le_mul_of_nonneg_right hm he)
  have h4 := mul_le_mul (le_abs_self (lawBound κ c 2)) (mul_le_mul_of_nonneg_right hm he)
    (mul_nonneg hw0 he) (abs_nonneg _)
  rw [errConst]
  calc _ ≤ 2 * (16 * mainTerm F d' S * epsStar F d' X) * (Zcount 1 F d' : ℝ) +
        |lawBound κ c 2| * (16 * mainTerm F d' S * epsStar F d' X) * (Zcount 1 F d' : ℝ) :=
          add_le_add (by gcongr) (mul_le_mul_of_nonneg_right h4 (by positivity))
       _ = _ := by unfold S; ring

end RealScale

end TdHost.LocalLaw
end
end
