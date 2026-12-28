module

public import TdHost.Palettes.Basic

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

open Pairing Prob.Finite

section Supports
variable {I V J : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]

theorem p₁_independent {K : V → Finset J} (hc : Admissible K C)
    (hs : 8*slack (Fintype.card J) 0 ≤ (lowerSize V J C)) :
    0 < P₁ K ∧ |log (P₁ K) + intensity (support K)| ≤
      5*(2*(slack (Fintype.card J) 0 : ℝ)/(lowerSize V J C))*intensity (support K) := by
  rw [probability_one]
  have hp : (0:ℝ) < (lowerSize V J C) := by
    exact_mod_cast (show 0 < (lowerSize V J C) by unfold slack cost at hs; omega)
  apply independent
  · intro j
    calc
      _ = 2*(slack (Fintype.card J) 0 : ℝ)/(lowerSize V J C) * (lowerSize V J C) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast support_lower hc j) (by positivity)
  · refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hp]
    linarith [show 8*(slack (Fintype.card J) 0 : ℝ) ≤ (lowerSize V J C) by exact_mod_cast hs]
  · exact hc.even

lemma overlap_error {x y t m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (hx : m ≤ x) (hy : m ≤ y) (ht : 0 ≤ t) (tx : t ≤ x) (ty : t ≤ y)
    (ax : x ≤ t+b) (ay : y ≤ t+b) :
    t*(t-1)/2/(x*y) ≤ 1/2 ∧ 1/2-t*(t-1)/2/(x*y) ≤ (b+1)/m := by
  have xp := hm.trans_le hx
  have yp := hm.trans_le hy
  have a : x*y - t*(t-1) ≤ (b+1)*y + (b+1)*x := by
    nlinarith only [mul_le_mul_of_nonneg_right ax yp.le,
      mul_le_mul_of_nonneg_right ay ht,mul_le_mul_of_nonneg_left tx hb,tx,yp]
  constructor <;> field_simp
  · nlinarith [mul_le_mul tx ty ht xp.le]
  · linarith only [mul_le_mul_of_nonneg_right a hm.le,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ (b+1)*y by positivity),
      mul_le_mul_of_nonneg_right hy (show 0 ≤ (b+1)*x by positivity)]

lemma support_intensity {K : V → Finset J} (hc : Admissible K C) (hp : 0 < (lowerSize V J C)) :
    let k := (Fintype.card J : ℝ)
    intensity (support K) ≤ k*(k-1)/4 ∧
    k*(k-1)/4 - intensity (support K) ≤
      ((Fintype.card J).choose 2 : ℝ) * (((C:ℝ)*k+1)/(lowerSize V J C)) := by
  let k := (Fintype.card J : ℝ)
  let s := ordered (univ : Finset J)
  have cs : (s.card:ℝ) = (Fintype.card J).choose 2 := by rw [show s.card = _ from
    card_product_filter_lt (s := (univ : Finset J)),card_univ]
  have sum : ∑ _ ∈ s, (1:ℝ)/2 = k*(k-1)/4 := by
    rw [sum_const,nsmul_eq_mul,cs,Nat.cast_choose_two]
    unfold k
    ring
  have hl : (0:ℝ) < (lowerSize V J C) := by positivity
  have pair (i j : J) :
      let r := ((support K i ∩ support K j).card.choose 2 : ℝ) / ((support K i).card * ((support K j).card:ℝ))
      r ≤ 1/2 ∧ 1/2-r ≤ ((C:ℝ)*k+1)/(lowerSize V J C) := by
    let t := (support K i ∩ support K j).card
    have hi := card_union_add_card_inter (support K i) (support K j)
    have hu := card_le_univ (support K i ∪ support K j)
    have a := hc.deficit i
    have b := hc.deficit j
    dsimp only
    rw [Nat.cast_choose_two]
    apply overlap_error hl (by positivity)
    · exact_mod_cast support_lower hc i
    · exact_mod_cast support_lower hc j
    · positivity
    · exact_mod_cast card_le_card (inter_subset_left (s₁ := support K i) (s₂ := support K j))
    · exact_mod_cast card_le_card (inter_subset_right (s₁ := support K i) (s₂ := support K j))
    · unfold k; exact_mod_cast (show (support K i).card ≤ t + C * Fintype.card J by unfold t; omega)
    · unfold k; exact_mod_cast (show (support K j).card ≤ t + C * Fintype.card J by unfold t; omega)
  dsimp only
  unfold intensity
  rw [← show ∑ _ ∈ s, (1:ℝ)/2 = Fintype.card J*((Fintype.card J:ℝ)-1)/4 from sum]
  refine ⟨sum_le_sum (fun i _ => (pair i.1 i.2).1),?_⟩
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun i _ => (pair i.1 i.2).2)).trans_eq
  rw [sum_const,nsmul_eq_mul,← cs]

theorem p₁_estimate {K : V → Finset J} (hc : Admissible K C)
    (hs : 8*slack (Fintype.card J) 0 ≤ (lowerSize V J C)) :
    let k := (Fintype.card J:ℝ)
    0 < P₁ K ∧ |log (P₁ K) + k*(k-1)/4| ≤
      5*(2*(slack (Fintype.card J) 0 : ℝ)/(lowerSize V J C))*(k*(k-1)/4)
        + ((Fintype.card J).choose 2 : ℝ) * (((C:ℝ)*k+1)/(lowerSize V J C)) := by
  obtain ⟨hp,ht⟩ := p₁_independent hc hs
  obtain ⟨a,b⟩ := support_intensity hc (by unfold slack cost at hs; omega)
  refine ⟨hp,?_⟩
  have e := ht.trans (mul_le_mul_of_nonneg_left a (by positivity))
  obtain ⟨el,eu⟩ := abs_le.mp e
  rw [abs_le]
  constructor <;> linarith

end Supports

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I} {C : ℕ}

theorem p₀_bin (h : Admissible K C)
    (hs : allowance (Fintype.card I) (Fintype.card I) ≤ Palette.D K) :
    0 < P₀ K ∧
    |log (P₀ K) + loopCount K / Palette.D K + doubleCount K / (Palette.D K:ℝ)^2| ≤
      loopCount K * logCost (Palette.D K) (Fintype.card I) +
        doubleCount K * binError (Fintype.card I) (Palette.D K) := by
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let : LinearOrder (Stub K) := LinearOrder.lift' _ (Fintype.equivFin (Stub K)).injective
  let p : Stub K → V := Sigma.fst
  have hn : Fintype.card (Stub K) = Palette.D K := by simp [Stub,Fintype.card_sigma,D]
  have hv : Even (Fintype.card (Stub K)) := by rw [hn]; exact total_even h
  have hd (v : V) : (bin p v).card ≤ Fintype.card I :=
    (bin_size K v).trans_le (card_le_univ _)
  have hb := bin_probability hd (by rwa [hn]) hv
  have ep : P₀ K = binProb p := by
    unfold P₀ binProb
    exact congrArg (fun n : ℕ => (n:ℝ)/Nat.card (Matching (Stub K)))
      (Nat.card_congr ((Equiv.refl _).subtypeEquiv fun m => simple_iff m))
  have l : (loopSum p:ℝ) = loopCount K := by simp [loopSum,loopCount,p,bin_size]
  have g : ((doubles p).card:ℝ) = doubleCount K := by
    rw [double_total,l,doubleCount]
    simp [p,bin_size]
  rwa [hn,l,g,← ep] at hb

lemma degree_deficit (hc : Admissible K C) (hk : 0 < Fintype.card I) :
    let k := (Fintype.card I:ℝ)
    0 ≤ (k-1)/2 * Palette.D K - loopCount K ∧
    (k-1)/2 * Palette.D K - loopCount K ≤ C*k^3/2 := by
  let k := (Fintype.card I:ℝ)
  let d (v : V) := ((K v).card:ℝ)
  have hv (v : V) : d v ≤ k := by unfold d k; exact_mod_cast card_le_univ (K v)
  have h0 (v : V) : 0 ≤ d v := Nat.cast_nonneg _
  have h1 : (Palette.D K:ℝ) = ∑ v, d v := by simp [Palette.D,d]
  have e : (k-1)/2 * Palette.D K - loopCount K = ∑ v, d v*(k-d v)/2 := by
    rw [loopCount,h1,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [Nat.cast_choose_two]
    unfold d
    ring
  dsimp only
  rw [e]
  refine ⟨sum_nonneg (fun v _ => div_nonneg (mul_nonneg (h0 v) (sub_nonneg.mpr (hv v)))
    (by norm_num)),?_⟩
  apply (sum_le_sum (s := univ) (fun v _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hv v) (sub_nonneg.mpr (hv v)))
    (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [← sum_div,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← h1,balance K hk]
  have g : (Fintype.card V:ℝ) ≤ avg K + C*k := avg_deficit hc hk
  unfold k at *
  linarith [mul_le_mul_of_nonneg_right g (sq_nonneg (Fintype.card I:ℝ))]

theorem p₀_estimate (hc : Admissible K C)
    (hk : 1 ≤ Fintype.card I)
    (hs : allowance (Fintype.card I) (Fintype.card I) ≤ Palette.D K) :
    0 < P₀ K ∧ |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤
      zeroError C (Fintype.card I) (Palette.D K) (loopCount K) (doubleCount K) := by
  obtain ⟨a,b⟩ := p₀_bin hc hs
  have hn : (0:ℝ) < Palette.D K := by
    exact_mod_cast (show 0 < Palette.D K by unfold allowance at hs; omega)
  obtain ⟨g,h⟩ := degree_deficit hc hk
  refine ⟨a,zero_algebra (t := loopCount K) (by exact_mod_cast hk) hn
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) ?_ ?_ (diagonal_cost K).1 (diagonal_cost K).2 b⟩
  · rw [sub_nonneg,div_le_iff₀ hn]; linarith
  · field_simp
    linarith

open Moments in
theorem simplicity_zero_one {C : ℕ} (hc : Admissible K C) (hk : 10 ≤ Fintype.card I)
    (hL : (1000+C)*(Fintype.card I)^5 ≤ (lowerSize V I C)) :
    0 < P₀ K ∧ 0 < P₁ K ∧
    |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 ∧
    |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨h₁,h₀⟩ := large_support hk hL
  obtain ⟨a,ha⟩ := p₀_estimate hc (by omega) (by
    apply h₀.trans
    exact_mod_cast (show (Fintype.card I:ℝ) * (lowerSize V I C:ℝ) ≤ (D K:ℝ) by
      rw [balance K (by omega)]
      exact mul_le_mul_of_nonneg_left (avg_range hc (by omega)).1 (by positivity)))
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  let : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  have h' : @Admissible V I _ _ (fun x y => LinearOrder.toDecidableEq x y) K C := by
    convert hc using 1
  obtain ⟨b,hb⟩ := p₁_estimate h' h₁
  have kt : (10:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  obtain ⟨_,o⟩ := compare_errors kt (Nat.cast_nonneg (α := ℝ) C) (l := ((lowerSize V I C):ℝ))
    (by exact_mod_cast hL)
  have z := (compare_errors kt (Nat.cast_nonneg (α := ℝ) C) (l := avg K)
    (le_trans (by exact_mod_cast hL) (avg_range hc (by omega)).1)).1
  refine ⟨a,b,ha.trans ?_,hb.trans ?_⟩
  · have tle : loopCount K ≤ (Fintype.card I:ℝ) * Palette.D K := by
      have hd := Nat.cast_nonneg (α := ℝ) (Palette.D K)
      nlinarith [(degree_deficit hc (by omega)).1]
    have tq : doubleCount K ≤ ((Fintype.card I:ℝ)*Palette.D K)^2 :=
      (sub_nonneg.mp (diagonal_cost K).1).trans (pow_le_pow_left₀
        (show 0 ≤ loopCount K from sum_nonneg fun _ _ => Nat.cast_nonneg _) tle 2)
    unfold zeroError
    apply le_trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right tle (by unfold logCost; positivity))
      (mul_le_mul_of_nonneg_right tq (by unfold binError; positivity))) le_rfl) le_rfl)
    simp only [balance K (by omega),binError,logCost,allowance,slack,cost]
    push_cast
    exact z
  · rw [Nat.cast_choose_two]
    unfold slack cost
    push_cast
    exact o

end TdHost.Palettes
end
end
