module

public import TdHost.Reserve.Grouping

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Colour.Palette Colour.Integral Real
open Three.TwoReserves (fac fac_loss lost lost_plus lost_twice missing)
variable {V : Type} [Fintype V] {n k : ℕ} {P : V → Finset (Fin k)}

def logModel (P : V → Finset (Fin k)) :=
  (∑ v, fac (P v).card) - (D P:ℝ)/2 * log k + ((k:ℝ)-1)/2*log 2 + ((k:ℝ)-1)/4

/-- The entropy bound in Section 6 absorbs the entire support variation.
This form has no common-support assumption. -/
lemma log_model (a : Palettes.Admissible P 12) (hk : 152 ≤ k) (hn : k^100 ≤ Fintype.card V) :
    0 < meanCol P ∧ |log (meanCol P) - logModel P| ≤ 10/((k:ℝ)-1)^2 := by
  have h : (152:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < Fintype.card (Fin k) := by simp; omega
  have h₁ : 152 ≤ Fintype.card (Fin k) := by simpa
  have h₂ : 12 ≤ Fintype.card (Fin k) := by omega
  have h₃ : Fintype.card (Fin k)^100 ≤ Fintype.card V := by simpa
  have b := (Palettes.palette_moments a h₁ h₂ h₃).1
  rw [Fintype.card_fin] at b
  have m : 0 < Palettes.mainMean P := mul_pos (Palettes.prefactor_pos P) (exp_pos _)
  rw [div_sub_one m.ne',abs_div,abs_of_pos m,div_le_iff₀ m] at b
  obtain ⟨p,q⟩ := Three.TwoReserves.log_bound m (by positivity)
    (by rw [div_le_iff₀ (by nlinarith)]; nlinarith) b
  have u := Palettes.large_min (by omega : 10 ≤ Fintype.card (Fin k)) h₂ h₃
  have l : 0 < Palettes.lowerSize V (Fin k) 12 := lt_of_lt_of_le (by positivity) u
  have g : Palettes.lowerSize V (Fin k) 12 ≤ D P := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp kp
    rw [Palettes.total_support]
    exact (Palettes.support_lower a i).trans (single_le_sum (f := fun i => (support P i).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  have w := (Palettes.avg_range a kp).1
  have wp : 0 < Palettes.avg P := lt_of_lt_of_le (by positivity) w
  have z := Palettes.error_budget (by linarith : (10:ℝ) ≤ k)
    (m := (Palettes.lowerSize V (Fin k) 12:ℝ)) (d := (D P:ℝ)) (c := (12:ℝ))
    (by rw [Fintype.card_fin] at u; exact_mod_cast u) (by exact_mod_cast g) w (by norm_num) (by linarith)
  have t := Palettes.stirling_cancel a kp l
  obtain ⟨ea,eb⟩ := Palettes.entropy_bound a kp l
  have o := odd_stirling (Palettes.total_even a) (l.trans_le g)
  rw [show log (D P) = log (Fintype.card (Fin k)) + log (Palettes.avg P) by
    rw [Palettes.balance P kp,log_mul (by positivity) wp.ne']] at o
  have ap : 0 < A P := prod_pos fun _ _ => Nat.factorial_pos _
  have bp := Palettes.B₀_pos P
  have fp : 0 < Colour.Palette.F P := Nat.doubleFactorial_pos _
  have af : log (A P) = ∑ v, fac (P v).card := by
    rw [A,Nat.cast_prod,log_prod (fun v _ => by positivity)]
    rfl
  rw [Palettes.mainMean,log_mul (Palettes.prefactor_pos P).ne' (by positivity),log_exp,
    Palettes.prefactor,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),af] at q
  simp only [Fintype.card_fin,Palettes.saddle,correction,Colour.Palette.F,Nat.cast_ofNat] at t eb o q
  refine ⟨p,?_⟩
  rw [logModel,abs_le]
  have r : 0 ≤ 1/(2*(k:ℝ)-1)^2 := by positivity
  have j : 0 ≤ (k:ℝ)*(1/(Palettes.lowerSize V (Fin k) 12:ℝ)) := by positivity
  simp only [div_eq_mul_inv] at r j z eb q t o ⊢
  have s : 0 ≤ (k:ℝ) * (12*k)^2 * (Palettes.avg P)⁻¹ := by positivity
  have d : 0 ≤ (D P:ℝ)⁻¹ := by positivity
  constructor <;> linarith only [s,d,r,j,z,ea,eb,(abs_le.mp q).1,(abs_le.mp q).2,
    (abs_le.mp t).1,(abs_le.mp t).2,(abs_le.mp o).1,(abs_le.mp o).2]

variable {R S : Finset (Fin n)} {F : SimpleGraph (Fin n)} {τ : ReservePattern R}

def chosen (s : Fin k ↪ R) := univ.image fun i => (s i).val

lemma chosen_sub (s : Fin k ↪ R) : chosen s ⊆ R := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  exact (s i).property

lemma chosen_card (s : Fin k ↪ R) : (chosen s).card = k := by
  rw [chosen,card_image_of_injective _ (fun _ _ e => s.injective (Subtype.ext e)),
    card_univ,Fintype.card_fin]

lemma twice_missing (hc : Clean F τ) (s : Fin k ↪ R) :
    (univ.filter fun v => k-(K F τ s v).card = 2).card = k.choose 2 := by
  have e := lost_twice τ (chosen_sub s)
  rw [chosen_card] at e
  rw [← e]
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and]
  have a := lost_plus τ (chosen_sub s) v
  rw [chosen_card] at a
  by_cases ht : v ∈ Set.range τ
  · obtain ⟨q,rfl⟩ := ht
    have eq : (K F τ s (τ q)).map s = missing (chosen s) τ (τ q) := by
      ext r
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2.1⟩
      intro h
      obtain ⟨_,hr,hm⟩ := mem_filter.mp h
      obtain ⟨i,_,e⟩ := mem_image.mp hr
      have : s i = r := Subtype.ext e
      subst r
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hm,hc.avoid _ _⟩,rfl⟩
    rw [← eq,card_map] at a
    omega
  have b : lost (chosen s) τ v = ∅ :=
    filter_eq_empty_iff.mpr fun _ _ ⟨q,_,eq⟩ => ht ⟨q,eq⟩
  have m : (univ.filter fun i => F.Adj (s i) v).card ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => s.injective (hc.separate _ _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have eq : K F τ s v = univ.filter fun i => ¬F.Adj (s i) v := by
    ext i
    simp [K,show v ∈ palette τ (s i) from fun ⟨q,_,h⟩ => ht ⟨q,h⟩]
  have j := card_filter_add_card_filter_not (s := univ) (fun i => F.Adj (s i) v)
  rw [card_univ,Fintype.card_fin] at j
  rw [b,card_empty,eq]
  omega

lemma factorial_model (hc : Clean F τ) (s : Fin k ↪ R) (hk : 2 ≤ k) :
    let P := K F τ s
    logModel P = Fintype.card (Outside R)*fac k -
      (Fintype.card (Outside R)*(k:ℝ) - D P/2)*log k +
      (k.choose 2:ℝ)*(log k-log (k-1:ℕ)) + ((k:ℝ)-1)/2*log 2 + ((k:ℝ)-1)/4 := by
  let P := K F τ s
  have a (v) : (P v).card ≤ k := by simpa using card_le_univ (P v)
  have b (v) : k-(P v).card ≤ 2 := by have := degree_lower hc s v; unfold P; omega
  have e (v) := fac_loss hk (Nat.add_sub_of_le (a v)) (b v)
  change logModel P = _
  rw [logModel,sum_congr rfl fun v _ => e v,sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,← sum_mul,← sum_mul,sum_boole]
  simp_rw [Nat.cast_sub (a _)]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum]
  unfold P
  rw [twice_missing hc s]
  unfold D
  ring

/-- Step 5. The smaller pattern can use any enumeration of the same
last group provided the colours correspond pointwise. -/
theorem step5 {σ : ReservePattern S} (h : Clean F τ) (g : Clean F σ)
    (s : Fin k ↪ R) (u : Fin k ↪ S) (same : ∀ i, (s i).val = (u i).val)
    (r : R.card = 3*k) (a : S.card = k) (hd : PalomarTdHost.IsDivisible F)
    (hm : maxForbDeg F ≤ k) (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k) :
    |log (meanCol (K F σ u)) - log (meanCol (K F τ s)) - (2*k:ℝ)*log k.factorial| ≤
      20/((k:ℝ)-1)^2 := by
  have sizes (i) : (support (K F σ u) i).card = (support (K F τ s) i).card + 4*k := by
    have b := support_size h s i
    rw [same i] at b
    have := support_size g u i
    omega
  have sum : D (K F σ u) = D (K F τ s) + 4*k*k := by
    rw [Palettes.total_support,Palettes.total_support,sum_congr rfl fun i _ => sizes i,
      sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  have v := outside_card R
  have w := outside_card S
  have e : Fintype.card (Outside S) = Fintype.card (Outside R) + 2*k := by omega
  have x := (log_model (admissible h hd hm r.le s) hk (by omega)).2
  have y := (log_model (admissible g hd hm (by omega) u) hk (by omega)).2
  have eq : logModel (K F σ u) = logModel (K F τ s) + (2*k:ℝ)*log k.factorial := by
    rw [factorial_model g u (by omega),factorial_model h s (by omega),sum,e,fac]
    push_cast
    ring
  rw [eq] at y
  rw [abs_le]
  simp only [div_eq_mul_inv] at x y ⊢
  constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp y).2]

#print axioms log_model
#print axioms step5

end TdHost.Reserve
end
end
