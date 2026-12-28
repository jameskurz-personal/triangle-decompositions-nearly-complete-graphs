module

public import TdHost.Palettes.Local

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I} {C : ℕ}


open Integral

def entropy (K : V → Finset I) :=
  ∑ i, ((support K i).card:ℝ) * log ((support K i).card / avg K)

def varianceTerm (K : V → Finset I) :=
  (∑ i, (((support K i).card:ℝ) - avg K)^2) / (2 * avg K)

lemma center_sum (K : V → Finset I) (hk : 0 < Fintype.card I) :
    (∑ i, (((support K i).card:ℝ) - avg K)) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,
    ← total_support,← balance K hk,sub_self]

omit [DecidableEq I] in
lemma large_min (hk : 10 ≤ Fintype.card I) (hc : C ≤ Fintype.card I)
    (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    (Fintype.card I)^9 ≤ lowerSize V I C := by
  let k := Fintype.card I
  have a : C*k ≤ k^9 := by
    apply le_trans (Nat.mul_le_mul_right _ hc)
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have b : 2*k^9 ≤ k^100 := by
    apply le_trans (Nat.mul_le_mul_right _ (show 2 ≤ k by unfold k; omega))
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by unfold k; omega) (by decide)
  apply Nat.le_sub_of_add_le
  apply le_trans _ hr
  change k^9 + C*k ≤ k^100
  omega

lemma entropy_point {x l : ℝ} (hx : 0 < x) (hl : 0 < l) :
    0 ≤ x*log (x/l) - (x-l) ∧ x*log (x/l) - (x-l) ≤ (x-l)^2/l := by
  have a := log_le_sub_one_of_pos (div_pos hl hx)
  rw [← inv_div,log_inv,inv_div] at a
  have b := log_le_sub_one_of_pos (div_pos hx hl)
  rw [le_sub_iff_add_le,le_div_iff₀ hx] at a
  rw [le_sub_iff_add_le,le_div_iff₀ hl] at b
  constructor
  · linarith
  · rw [le_div_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_left b hx.le]

lemma entropy_bound (hc : Admissible K C) (hk : 0 < Fintype.card I)
    (hm : 0 < lowerSize V I C) :
    let k := (Fintype.card I:ℝ)
    0 ≤ entropy K ∧ entropy K ≤ k*((C:ℝ)*k)^2/avg K := by
  have hl : 0 < avg K := lt_of_lt_of_le (by positivity) (avg_range hc hk).1
  have hx (i : I) : (0:ℝ) < (support K i).card := by exact_mod_cast hm.trans_le (support_lower hc i)
  dsimp only
  rw [entropy,← sub_zero (∑ i, ((support K i).card:ℝ) * _),← center_sum K hk,← sum_sub_distrib]
  rw [center_sum K hk]
  refine ⟨sum_nonneg fun i _ => (entropy_point (hx i) hl).1,?_⟩
  rw [mul_div_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => (entropy_point (hx i) hl).2.trans ?_
  apply div_le_div_of_nonneg_right _ hl.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (spread_bound hc hk i) _

lemma taylor_entropy {x l b : ℝ} (hl : 0 < l) (hd : |x-l| ≤ b) (hb : 2*b ≤ l) :
    |x*log (x/l) - (x-l) - (x-l)^2/(2*l)| ≤ 4*b^3/l^2 := by
  let y := (l-x)/l
  have bp := (abs_nonneg _).trans hd
  have hy : |y| ≤ b/l := by
    rw [show y = _ from rfl,abs_div,abs_of_pos hl,abs_sub_comm]
    exact div_le_div_of_nonneg_right hd hl.le
  have hs : |y| ≤ 1/2 := hy.trans (by field_simp; linarith)
  have h := Real.abs_log_sub_add_sum_range_le (show |y| < 1 by linarith) 2
  simp only [sum_range_succ,sum_range_zero] at h
  norm_num at h
  have h1 : |log (1-y) + (y + y^2/2)| ≤ 2*|y|^3 := by
    rw [add_comm (log _)]
    apply h.trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ |y|^3 by positivity)]
  have hx : |x| ≤ 3*l/2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have e : x*log (x/l) - (x-l) - (x-l)^2/(2*l) =
      x*(log (1-y) + (y + y^2/2)) + l/2*y^3 := by
    rw [show 1-y = x/l by unfold y; field_simp; ring]
    unfold y
    field_simp
    ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < l/2)]
  apply (add_le_add (mul_le_mul hx h1 (abs_nonneg _) (by positivity)) le_rfl).trans
  calc
    _ ≤ 4*l*|y|^3 := by linarith [show 0 ≤ l * |y|^3 by positivity]
    _ ≤ 4*l*(b/l)^3 := by gcongr
    _ = _ := by field_simp

/-- The variance term in the unequal-support Stirling expansion, with cubic remainder. -/
theorem variance_expansion (hc : Admissible K C) (hk : 10 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let k := (Fintype.card I:ℝ)
    |entropy K - varianceTerm K| ≤ 4*(C:ℝ)^3*k^4/(avg K)^2 := by
  have kp : 0 < Fintype.card I := by omega
  have lm := (avg_range hc kp).1
  have b : 2*(C:ℝ)*Fintype.card I ≤ avg K := by
    apply le_trans _ lm
    have a : 2*C*Fintype.card I ≤ Fintype.card I ^ 9 := by
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 2 ≤ Fintype.card I) hC))
      rw [← sq,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    exact_mod_cast a.trans (large_min hk hC hr)
  have hl : 0 < avg K := lt_of_lt_of_le (by positivity : (0:ℝ) < (Fintype.card I:ℝ)^9)
    (le_trans (by exact_mod_cast large_min hk hC hr) lm)
  dsimp only
  rw [entropy,varianceTerm,← sub_zero (∑ i, ((support K i).card:ℝ) * _),
    ← center_sum K kp,← sum_sub_distrib,sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ =>
    taylor_entropy hl (spread_bound hc kp i) (by linarith))).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

/-- Sum the individual Stirling errors before cancelling with the total stub count. -/
theorem stirling_cancel (hc : Admissible K C) (hk : 0 < Fintype.card I)
    (hm : 0 < lowerSize V I C) :
    let k := Fintype.card I
    |log (F K) + saddle k (avg K) (D K) - 2*log (B₀ K) - correction k + entropy K| ≤
      1/(D K : ℝ) + 2*k*(1/(lowerSize V I C:ℝ)) := by
  have hl : 0 < avg K := lt_of_lt_of_le (by positivity) (avg_range hc hk).1
  have hd := d_pos K hk hl
  have ha := odd_stirling (total_even hc) hd
  let m (i : I) := (support K i).card
  have hp (i : I) : 0 < m i := hm.trans_le (support_lower hc i)
  have h (i : I) :
      |log ((m i-1).doubleFactorial:ℝ) -
        ((m i:ℝ)/2*(log (avg K)-1) + (m i:ℝ)*log (m i/avg K)/2 + log 2/2)| ≤
          1/(lowerSize V I C:ℝ) := by
    have p : (0:ℝ) < m i := by exact_mod_cast hp i
    rw [log_div p.ne' hl.ne',show (m i:ℝ)/2*(log (avg K)-1) +
      (m i:ℝ)*(log (m i)-log (avg K))/2 + log 2/2 =
      (m i:ℝ)/2*(log (m i)-1)+log 2/2 by ring]
    apply (odd_stirling (hc.even i) (hp i)).trans
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast support_lower hc i)
  have q := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h i))
  have e : log (B₀ K) = ∑ i, log ((m i-1).doubleFactorial:ℝ) := by
    rw [B₀,Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne')]
  have em : (∑ i, (m i:ℝ)) = D K := by rw [← Nat.cast_sum,total_support]
  rw [sum_sub_distrib,← e,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_div,em,
    ← sum_div,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at q
  rw [show log (D K) = log (Fintype.card I) + log (avg K) by
    rw [balance K hk,log_mul (by positivity) hl.ne']] at ha
  dsimp only
  rw [F,saddle,correction,entropy,abs_le]
  unfold m at q
  constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp ha).1,(abs_le.mp ha).2]

/-- The variance term is unchanged if one centers the deficits instead. -/
theorem variance_missing (K : V → Finset I) :
    varianceTerm K =
      (∑ i, ((missing K i:ℝ) - (Fintype.card V - avg K))^2) / (2 * avg K) := by
  unfold varianceTerm
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [missing,Nat.cast_sub (card_le_univ _),sub_sub_sub_cancel_left]
  ring

/-- Stirling cancellation retaining the quadratic correction, before it is
absorbed into the uniform error in the integral. -/
theorem stirling_variance (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let k := Fintype.card I
    |log (F K) + saddle k (avg K) (D K) - 2*log (B₀ K) - correction k + varianceTerm K| ≤
      1/(D K : ℝ) + 2*k*(1/(lowerSize V I C:ℝ)) + 4*(C:ℝ)^3*(k:ℝ)^4/(avg K)^2 := by
  have hm := large_min (by omega : 10 ≤ Fintype.card I) hC hr
  obtain ⟨a,b⟩ := abs_le.mp (stirling_cancel hc (by omega) (lt_of_lt_of_le (by positivity) hm))
  obtain ⟨p,q⟩ := abs_le.mp (variance_expansion hc (by omega) hC hr)
  dsimp only
  rw [abs_le]
  constructor <;> linarith

end TdHost.Palettes
end
end
