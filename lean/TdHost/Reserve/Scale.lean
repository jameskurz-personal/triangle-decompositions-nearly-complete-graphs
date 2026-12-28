module

public import TdHost.Reserve.Compare

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Filter Real Topology Return
variable {κ c : ℝ} {n k N : ℕ}

lemma reduce_scale (hκ : 0 < κ) (hu : κ < 1/100) (hc : 0 < c)
    (s : Scale κ c n k) (a : N ≤ n) (b : n ≤ 2*N) : Scale κ (2*c) N k := by
  have d : (N:ℝ)^κ ≤ (n:ℝ)^κ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) hκ.le
  have e : (n:ℝ)^κ ≤ 2*(N:ℝ)^κ := calc
    _ ≤ (2*(N:ℝ))^κ := rpow_le_rpow (by positivity) (by exact_mod_cast b) hκ.le
    _ = (2:ℝ)^κ*(N:ℝ)^κ := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      gcongr
      exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith : κ ≤ 1)).trans_eq (rpow_one _)
  constructor
  · exact le_trans (by gcongr; linarith) s.1
  exact s.2.trans ((mul_le_mul_of_nonneg_left e hc.le).trans_eq (by ring))

lemma room (hκ : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Scale κ c n k →
      B ≤ k ∧ B ≤ n-3*k ∧ k^100 ≤ n-3*k ∧ n ≤ 2*(n-3*k) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := (tendsto_rpow_atTop hκ).comp t
  have b := (tendsto_rpow_atTop (by linarith : 0 < 1-κ*100)).comp t
  filter_upwards [a.eventually (eventually_ge_atTop ((max B 6:ℕ)*c)),
    b.eventually (eventually_ge_atTop (2*c^100)),eventually_ge_atTop 1] with n u v h
  intro k s
  have j : max B 6 ≤ k := by exact_mod_cast ((le_div_iff₀ hc).mpr u).trans s.1
  have p : 0 < (n:ℝ) := by positivity
  have r : 2*k^100 ≤ n := by
    have z : 2*(k:ℝ)^100 ≤ n := calc
      _ ≤ 2*(c*(n:ℝ)^κ)^100 := by gcongr; exact s.2
      _ = 2*c^100*(n:ℝ)^(κ*100) := by rw [mul_pow,← Real.rpow_mul_natCast p.le]; norm_num; ring
      _ ≤ (n:ℝ)^(1-κ*100)*(n:ℝ)^(κ*100) := mul_le_mul_of_nonneg_right v (by positivity)
      _ = _ := by rw [← Real.rpow_add p,sub_add_cancel,Real.rpow_one]
    exact_mod_cast z
  have q : k^2 ≤ k^100 := Nat.pow_le_pow_right (by omega) (by decide)
  have : 6*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma costs (hk : 660 ≤ k) (hn : k^100 ≤ n) :
    330*k^3 ≤ n ∧ 660*(k:ℝ)^4/n ≤ 660/(k:ℝ) ∧ 495*(k:ℝ)^4/n ≤ 660/(k:ℝ) := by
  have w : k^5 ≤ n := (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 5 ≤ 100)).trans hn
  have y : k^4 ≤ n := (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 4 ≤ 100)).trans hn
  have p : 0 < n := lt_of_lt_of_le (by positivity) w
  have b : 660*(k:ℝ)^4/n ≤ 660/(k:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (k:ℝ)^5 ≤ n by exact_mod_cast w]
  refine ⟨?_,b,le_trans ?_ b⟩
  · exact le_trans (Nat.mul_le_mul_right _ (by omega : 330 ≤ k)) (by rwa [← pow_succ'])
  gcongr
  norm_num

lemma err_limit : Tendsto err atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (m+2))] with k b
  change m+2 ≤ (k:ℝ) at b
  change m ≤ ((k:ℝ)-1)^2
  nlinarith [sq_nonneg ((k:ℝ)-1-1/2)]

#print axioms room

end TdHost.Reserve
end
end
