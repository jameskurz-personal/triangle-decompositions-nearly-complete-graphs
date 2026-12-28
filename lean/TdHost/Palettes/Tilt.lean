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

open Integral Gauss.Moments Gauss.Permanent MeasureTheory ProbabilityTheory

def grid (k : ℕ) (L : ℝ) (d : I × I → ℕ) := fun p => √(d p : ℝ) / scale k L

theorem cells_bound (σ : Recolour K) {L : ℝ} (hk : 0 < Fintype.card I) (hl : 0 < L) :
    let k := Fintype.card I
    let d := fun p => (cell σ p).card
    ∏ p, pairs (d p) ≤ exp ((k:ℝ)^2 + saddle k L (D K)) * ∏ p, grid k L d p ^ d p := by
  let k := Fintype.card I
  let d := fun p => (cell σ p).card
  have hp : 0 < scale k L := by unfold scale k; positivity
  have e (p) : √(d p : ℝ) = scale k L * grid k L d p :=
    (mul_div_cancel₀ _ hp.ne').symm
  have hd : ∑ p, d p = D K := cell_sum σ
  dsimp only
  apply le_trans (prod_le_prod₀ (fun p _ => by unfold pairs; split <;> positivity)
    (fun p _ => pairs_bound (d p)))
  simp_rw [e,mul_pow]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_prod,
    ← exp_sum,prod_pow_eq_pow_sum,hd,sum_neg_distrib,← sum_div,← Nat.cast_sum,hd,
    ← Real.exp_natCast_mul]
  have ht : scale k L ^ D K = exp ((D K:ℝ)*log (scale k L)) := by
    rw [Real.exp_natCast_mul,Real.exp_log hp]
  rw [ht,log_scale hk hl,← exp_add,← mul_assoc,← exp_add]
  apply le_of_eq
  congr 2
  rw [saddle,Nat.cast_mul]
  ring


theorem grid_energy (σ : Recolour K)
    (hk : 0 < Fintype.card I) (hl : 0 < (avg K)) :
    let X := grid (Fintype.card I) (avg K) (fun p => (cell σ p).card)
    Gauss.Permanent.energy (Function.curry X) = (Fintype.card I:ℝ)^2 := by
  have e (p) : (grid (Fintype.card I) (avg K) (fun q => (cell σ q).card) p)^2 =
      (cell σ p).card / (((avg K):ℝ)/Fintype.card I) := by
    rw [grid,scale,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp only [Gauss.Permanent.energy,Function.curry_apply,e,← sum_div,← Nat.cast_sum,
    ← Fintype.sum_prod_type (fun p => (cell σ p).card),cell_sum σ,balance K hk]
  field_simp

theorem discrete_majorant
    (hk : 0 < Fintype.card I) (hl : 0 < (avg K)) (f : Statistic K) (z b : ℝ)
    (hh : ∀ X : I × I → ℝ, 0 ≤ X →
      Gauss.Permanent.energy (Function.curry X) = (Fintype.card I:ℝ)^2 →
      ∏ v, tilt f z X v ≤ exp b) :
    tiltedIntegral f z ≤
      exp ((Fintype.card I:ℝ)^2 * log ((Fintype.card V:ℝ)+1) + (Fintype.card I:ℝ)^2 +
        saddle (Fintype.card I) (avg K) (D K) + b) := by
  let k := Fintype.card I
  let c := exp ((k:ℝ)^2 + saddle k (avg K) (D K))
  let w (σ : Recolour K) := exp (z*∑ v, f v (σ v)) * ∏ p, pairs (cell σ p).card
  have h : tiltedIntegral f z * A K = ∑ σ : Recolour K, w σ := by
    rw [tilted_identity,Fintype.sum_sigma]
    refine sum_congr rfl fun σ _ => ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm]
    unfold w
    congr 1
    rw [← Nat.card_eq_fintype_card,separate_count]
    simp_rw [cell_size]
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  let T := I × I → Fin (Fintype.card V + 1)
  have bound (d : T) : ∑ σ : Recolour K with profile σ = d, w σ ≤ c*(exp b*A K) := by
    by_cases hd : ∃ σ : Recolour K, profile σ = d
    · obtain ⟨τ,rfl⟩ := hd
      let X := grid k (avg K) (fun p => (cell τ p).card)
      have hx : 0 ≤ X := fun p => div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
      have point (σ : Recolour K) (hs : profile σ = profile τ) : w σ ≤ c*monomial f z X σ := by
        have e : (fun p => (cell σ p).card) = fun p => (cell τ p).card :=
          funext fun p => congrArg Fin.val (congrFun hs p)
        have q := cells_bound σ hk hl
        dsimp only at q
        rw [e] at q
        unfold w monomial X
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left q (exp_pos _).le
      apply (sum_le_sum (fun σ hs => point σ (mem_filter.mp hs).2)).trans
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply le_trans _ (show ∑ σ, monomial f z X σ ≤ exp b*A K by
        rw [mono_sum]; exact mul_le_mul_of_nonneg_right
          (hh X hx (grid_energy τ hk hl)) ha.le)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun σ _ _ => mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => pow_nonneg (hx _) _))
    · simp only [not_exists] at hd
      rw [filter_eq_empty_iff.mpr (fun σ _ => hd σ),sum_empty]
      unfold c
      positivity
  rw [← mul_le_mul_iff_left₀ ha,h,← sum_fiberwise univ (profile (K := K)) w]
  apply (sum_le_sum (fun d _ => bound d)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have e : ((Fintype.card V:ℝ)+1)^(k*k) = exp ((k:ℝ)^2*log (Fintype.card V+1)) := by
    rw [sq,← Nat.cast_mul (α := ℝ) k k,exp_natCast_mul,exp_log (by positivity)]
  rw [e]
  unfold c k
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem tilted_upper (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < (avg K)) {z : ℝ} (hz : |z| ≤ 1/(8*(Fintype.card I:ℝ)^11))
    {f : Statistic K} (hf : ∀ v σ, |f v σ| ≤ 1)
    (hm : ∀ v, K v = univ → Prob.Finite.uExp (f v) = 0) :
    let k := (Fintype.card I:ℝ)
    tiltedIntegral f z ≤ exp (k^2 * log ((Fintype.card V:ℝ)+1) + k^2 +
      saddle (Fintype.card I) (avg K) (D K) + (Fintype.card V*(17*k^3*z^2)+3*C*k^2)) := by
  have k1 : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hz' : |z| ≤ 1 := by
    apply hz.trans
    rw [div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ k1 (n := 11)]
  apply discrete_majorant (by omega) hl
  intro X hn he
  let b := 17*(Fintype.card I:ℝ)^3*z^2
  have bp : 0 ≤ b := by unfold b; positivity
  let a := fun v => b + if K v ≠ univ then 3 else 0
  have e (v) : tilt f z X v ≤ exp (a v) := by
    rw [tilt_eq]
    by_cases h : K v = univ
    · have s : Fintype.card ↥(K v) = Fintype.card I := by rw [Fintype.card_coe,h,card_univ]
      have h₁ := tilt_bound (ι := ↥(K v)) (B := submat X (K v)) (by omega)
        (fun _ _ => hn _) (by rw [s,h,submat_full,he]) (by rwa [s]) (hf v) (hm v h)
      simpa [a,b,h,s] using h₁
    · have u := hc.degree v
      apply (tilted_minor (K v) (f v) (hf v) hz' hn he (by omega) (by omega)).trans
      rw [Real.exp_le_exp]
      simp [a,h,bp]
  apply (prod_le_prod₀ (fun v _ => ?_) (fun v _ => e v)).trans
  · rw [← Real.exp_sum,Real.exp_le_exp]
    unfold a
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul]
    have h : ((exceptional K).card : ℝ) ≤ C*(Fintype.card I:ℝ)^2 := by exact_mod_cast hc.few
    unfold exceptional at h
    unfold b
    linarith
  · unfold tilt
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (prod_nonneg fun _ _ => pow_nonneg (hn _) _)

end TdHost.Palettes
end
end
