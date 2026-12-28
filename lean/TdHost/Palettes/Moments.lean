module

public import TdHost.Palettes.Cells
public import TdHost.Palettes.Stirling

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

open Integral Moments

lemma log_leading {k : ℕ} (hk : 3 ≤ k) (l : ℝ) (d : ℕ) :
    log (leading k l d) = saddle k l d + logMain k - correction k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have a : 0 < (k:ℝ)-1 := by linarith
  have b : 0 < (k:ℝ)-2 := by linarith
  rw [leading,determinant,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_inv,log_sqrt (by positivity),log_sqrt (by positivity),
    correction,logMain,Nat.cast_sub (by omega : 1 ≤ 2*k),Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ k)]
  push_cast
  ring


lemma error_budget {k m d l c : ℝ} (hk : 10 ≤ k) (hm : k^9 ≤ m)
    (hd : m ≤ d) (hl : m ≤ l) (hc : 0 ≤ c) (hc' : c ≤ k) :
    1/(2*k-1)^2 + (1/d + 2*k*(1/m)) + k*(c*k)^2/l ≤ 1/(k-1)^2 := by
  have hp : 0 < k := by linarith
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have kp : 0 < k-1 := by linarith
  have ap : 0 < 2*k-1 := by linarith
  calc
    _ ≤ 1/(2*k-1)^2 + (1/k^9 + 2*k*(1/k^9)) + k*(k*k)^2/k^9 := by
      have := hm.trans hd
      have := hm.trans hl
      gcongr
    _ ≤ _ := by
      field_simp
      obtain ⟨x,hx,e⟩ := exists_nonneg_add_of_le hk
      subst k
      rw [← sub_nonneg]
      ring_nf
      positivity

/-- Cancellation of the saddle, signed multiplicity and double-factorial constants. -/
theorem raw_estimate (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    |log (raw K) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  let k := Fintype.card I
  let M := leading k (avg K) (Palette.D K)
  have h : (152:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  have kp : 0 < k := by unfold k; omega
  have hL := large_min (by omega : 10 ≤ Fintype.card I) hc' hr
  have hl : 0 < lowerSize V I C := lt_of_lt_of_le (by positivity) hL
  have mp : 0 < M := mul_pos (lt_of_lt_of_le (by norm_num) (det_ge (by unfold k; omega))) (exp_pos _)
  have q : |(Z₂ K:ℝ)/A K * exp (-log M) - 1| ≤ 1/(2*(2*(k:ℝ))^2) := by
    rw [exp_neg,exp_log mp,← div_eq_mul_inv,div_sub_one mp.ne',abs_div,abs_of_pos mp,
      div_le_iff₀ mp,show 2*(2*(k:ℝ))^2 = 8*(k:ℝ)^2 by ring]
    exact laplace hc hk hc' hr
  obtain ⟨_,g⟩ := Cells.log_relative (by linarith) q
  have ha : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
  have hb : 0 < B₀ K := B₀_pos K
  have hf : 0 < F K := Nat.doubleFactorial_pos _
  have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨double_nonempty hc,inferInstance⟩
  have t := stirling_cancel hc (by omega) hl
  have g₀ : lowerSize V I C ≤ D K := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp kp
    rw [total_support]
    exact (support_lower hc i).trans (single_le_sum (f := fun i => (support K i).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have e := error_budget (by linarith : (10:ℝ) ≤ k) (m := (lowerSize V I C:ℝ))
    (d := (D K:ℝ)) (c := (C:ℝ)) (by exact_mod_cast hL) (by exact_mod_cast g₀)
    (avg_range hc kp).1 (by positivity) (by exact_mod_cast hc')
  obtain ⟨ea,eb⟩ := entropy_bound hc kp hl
  unfold M at g
  rw [log_leading (by unfold k; omega),log_div (by positivity) (by positivity)] at g
  dsimp only at t
  rw [raw,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  apply le_trans _ e
  unfold k at *
  rw [abs_le]
  constructor <;> linarith [ea,eb,(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp t).1,(abs_le.mp t).2]

/-- Lemma 6.2. The first estimate is relative and the second is on the log scale. -/
theorem gaussian_integral (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let k := Fintype.card I
    let M := leading k (avg K) (D K)
    |(Z₂ K:ℝ)/A K - M| ≤ 1/(8*(k:ℝ)^2)*M ∧
    |log (raw K) - logMain k| ≤ 1/((k:ℝ)-1)^2 :=
  ⟨laplace hc hk hC hr,raw_estimate hc hk hC hr⟩

def mainMean (K : V → Finset I) :=
  prefactor K * exp (((Fintype.card I:ℝ)-1)/4)

lemma prefactor_pos (K : V → Finset I) : 0 < prefactor K := by
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  have hb : (0:ℝ) < B₀ K := by
    exact_mod_cast (show 0 < B₀ K from B₀_pos K)
  have hf : (0:ℝ) < F K := by exact_mod_cast Nat.doubleFactorial_pos _
  unfold prefactor
  positivity

theorem mean_error (hc : Admissible K C) (hk : 10 ≤ Fintype.card I)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K)
    (hp : |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hq : |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |meanCol K / mainMean K - 1| ≤ 4/((Fintype.card I:ℝ)-1)^2 := by
  let k := (Fintype.card I:ℝ)
  have h : 10 ≤ k := by unfold k; exact_mod_cast hk
  have hk' : 0 < k-1 := by linarith
  let x := log (P₁ K) - log (P₀ K) - (k-1)/4
  have he : meanCol K / mainMean K = exp x := by
    unfold x
    rw [(moments_exact hc).1,mainMean,Real.exp_sub,Real.exp_sub,Real.exp_log h₁,
      Real.exp_log h₀,mul_div_mul_left _ _ (prefactor_pos K).ne']
  have hx : |x| ≤ 2/(k-1)^2 := by
    rw [show 2/(k-1)^2 = 2*(1/(k-1)^2) by ring]
    unfold x k
    obtain ⟨a,b⟩ := abs_le.mp hp
    obtain ⟨c,d⟩ := abs_le.mp hq
    rw [abs_le]
    constructor <;> linarith
  have hu : |x| ≤ 1 := hx.trans (by field_simp; nlinarith)
  rw [he]
  have e := Real.abs_exp_sub_one_sub_id_le hu
  have g : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
  have f := abs_sub_abs_le_abs_sub (exp x-1) x
  change _ ≤ 4/(k-1)^2
  rw [show 4/(k-1)^2 = 2*(2/(k-1)^2) by ring]
  linarith

theorem second_error (hc : Admissible K C) (hk : 10 ≤ Fintype.card I)
    (h₀ : 0 < P₀ K) (h₁ : 0 < P₁ K) (h₂ : 0 < P₂ K)
    (ha : |log (raw K) - logMain (Fintype.card I)| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hp : |log (P₀ K) + ((Fintype.card I:ℝ)^2-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hq : |log (P₁ K) + (Fintype.card I:ℝ)*(Fintype.card I-1)/4| ≤ 1/((Fintype.card I:ℝ)-1)^2)
    (hr : |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2) :
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 := by
  have h : (10:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have hraw : 0 < raw K := by
    have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨double_nonempty hc,inferInstance⟩
    have hf : 0 < F K := Nat.doubleFactorial_pos _
    have ha' : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
    have hb : 0 < B₀ K := B₀_pos K
    unfold raw
    positivity
  have e := ratio_error h (log_ratio_error (by linarith) ha hp hq hr)
  rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hraw,Real.exp_log h₀,Real.exp_log h₂,
    two_mul,Real.exp_add,Real.exp_log h₁,← sq] at e
  rw [(moments_exact hc).2,← mul_div_assoc,← mul_assoc]
  exact e

/-- Proposition 6.1 in a uniform finite form. -/
theorem palette_moments (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    |meanCol K / mainMean K - 1| ≤ 4/((Fintype.card I:ℝ)-1)^2 ∧
    |ratio K - (1+1/(6*((Fintype.card I:ℝ)-1)))| ≤ 7/((Fintype.card I:ℝ)-1)^2 := by
  obtain ⟨a,b,c,p,q,r⟩ := simplicity hc hk hc' hr
  exact ⟨mean_error hc (by omega) a b p q,
    second_error hc (by omega) a b c (raw_estimate hc hk hc' hr) p q r⟩

theorem mean_pos (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    0 < meanCol K := by
  obtain ⟨a,b,_⟩ := simplicity hc hk hC hr
  rw [(moments_exact hc).1]
  exact mul_pos (prefactor_pos K) (div_pos b a)

open Filter Topology

/-- The two uniform little-o statements for varying orders, colour counts and palettes. -/
theorem palette_limits {α : Type} {f : Filter α} {n k : α → ℕ}
    (P : ∀ i, Fin (n i) → Finset (Fin (k i))) (hk : Tendsto k f atTop)
    (hP : ∀ᶠ i in f, Admissible (P i) C ∧ k i ^ 100 ≤ n i) :
    Tendsto (fun i => meanCol (P i) / mainMean (P i)) f (𝓝 1) ∧
    Tendsto (fun i => ratio (P i)) f (𝓝 1) := by
  have h : Tendsto (fun i => (k i:ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hk
  have hm : Tendsto (fun i => (k i:ℝ)-1) f atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [h.eventually (eventually_ge_atTop (x+1))] with i hi
    linarith
  have hs : Tendsto (fun i => ((k i:ℝ)-1)^2) f atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [hm.eventually (eventually_ge_atTop x),
      hm.eventually (eventually_ge_atTop 1)] with i hi ha
    nlinarith
  have ev : ∀ᶠ i in f, |meanCol (P i) / mainMean (P i) - 1| ≤ 4/((k i:ℝ)-1)^2 ∧
      |ratio (P i) - (1+1/(6*((k i:ℝ)-1)))| ≤ 7/((k i:ℝ)-1)^2 := by
    filter_upwards [hP,hk.eventually (eventually_ge_atTop 152),
      hk.eventually (eventually_ge_atTop C)] with i hi a b
    simpa only [Fintype.card_fin] using
      palette_moments hi.1 (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
        (by simpa only [Fintype.card_fin] using hi.2)
  have m : Tendsto (fun i => (4:ℝ)/((k i:ℝ)-1)^2) f (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have t : Tendsto (fun i => (7:ℝ)/((k i:ℝ)-1)^2) f (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have c : Tendsto (fun i => (1:ℝ)/(6*((k i:ℝ)-1))) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hm.const_mul_atTop (by norm_num))
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [ev] with i hi
    rw [Real.dist_eq]
    exact hi.1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have tc := t.add c
    rw [zero_add] at tc
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tc
      (Eventually.of_forall fun _ => dist_nonneg)
    filter_upwards [ev,hm.eventually (eventually_ge_atTop 0)] with i hi hp
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(abs_le.mp hi.2).1,(abs_le.mp hi.2).2,
      show 0 ≤ (1:ℝ)/(6*((k i:ℝ)-1)) by positivity]

lemma leading_eq {k d : ℕ} {l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    leading k l d = scale k l ^ d * exp (-(d:ℝ)/2) * (√2)^(2*k-1) *
      (√(((k:ℝ)-1)/(k-2)))^((k-1)^2) := by
  have p : 0 < scale k l := by unfold scale; positivity
  have e : exp (saddle k l d) = scale k l ^ d * exp (-(d:ℝ)/2) := by
    rw [← exp_log p,← exp_natCast_mul,← exp_add,log_scale hk hl,saddle]
    congr 1
    ring
  have u : (2:ℝ)^(2*k-1) * (√2)⁻¹^(2*k-1) = (√2)^(2*k-1) := by
    rw [← mul_pow,← div_eq_mul_inv,div_eq_iff (by positivity) |>.mpr (Real.mul_self_sqrt
      (by norm_num : (0:ℝ) ≤ 2)).symm]
  rw [leading,determinant,e,← u]
  ring

/-- Both relative estimates in Lemma 6.2 with the powers written using square roots. -/
theorem integral_relative (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let k := Fintype.card I
    let t := √(avg K / k)
    let H := (√(((k:ℝ)-1)/(k-2)))^((k-1)^2)
    |(Z₂ K:ℝ)/A K / (t^(D K) * exp (-(D K:ℝ)/2) * (√2)^(2*k-1) * H) - 1| ≤
      1/(8*(k:ℝ)^2) ∧
    |raw K / H - 1| ≤ 2/((k:ℝ)-1)^2 := by
  let k := Fintype.card I
  have h : (152:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  have a : 0 < (k:ℝ)-1 := by linarith
  have b : 0 < (k:ℝ)-2 := by linarith
  let H := (√(((k:ℝ)-1)/(k-2)))^((k-1)^2)
  have hp : 0 < H := by unfold H; positivity
  have he : log H = logMain k := by
    rw [logMain,show log H = _ from log_pow _ _,log_sqrt (by positivity),
      Nat.cast_pow,Nat.cast_sub (by unfold k; omega : 1 ≤ k)]
    push_cast
    ring
  have kp : 0 < Fintype.card I := by omega
  have hm := large_min (by omega : 10 ≤ Fintype.card I) hC hr
  have hl : 0 < avg K := lt_of_lt_of_le (by positivity : (0:ℝ) < (Fintype.card I:ℝ)^9)
    (le_trans (by exact_mod_cast hm) (avg_range hc kp).1)
  have mp : 0 < leading k (avg K) (D K) :=
    mul_pos (lt_of_lt_of_le (by norm_num) (det_ge (by unfold k; omega))) (exp_pos _)
  constructor
  · change |(Z₂ K:ℝ)/A K / (scale k (avg K)^(D K) * _ * _ * _) - 1| ≤ _
    rw [← leading_eq kp hl,div_sub_one mp.ne',abs_div,abs_of_pos mp,div_le_iff₀ mp]
    exact laplace hc hk hC hr
  · have hz : 0 < Z₂ K := Nat.card_pos_iff.mpr ⟨double_nonempty hc,inferInstance⟩
    have hf : 0 < F K := Nat.doubleFactorial_pos _
    have ha : 0 < A K := prod_pos fun _ _ => Nat.factorial_pos _
    have hb := B₀_pos K
    have pos : 0 < raw K := by unfold raw; positivity
    have e := local_relative pos (y := logMain k) (by
      change 1/((k:ℝ)-1)^2 ≤ 1
      field_simp
      nlinarith) (raw_estimate hc hk hC hr)
    rw [← he,exp_log hp] at e
    change |raw K / H - 1| ≤ 2/((k:ℝ)-1)^2
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,show 2/((k:ℝ)-1)^2 =
      2*(1/((k:ℝ)-1)^2) by ring]
    exact e

end TdHost.Palettes
end
end
