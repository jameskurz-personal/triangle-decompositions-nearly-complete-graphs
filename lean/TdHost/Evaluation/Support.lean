module

public import TdHost.Evaluation.Squares

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Real Filter Topology Colour.Palette Reserve

namespace Data
variable (x : Data)

abbrev L (i : Fin x.k) := (support x.P i).card
def term (i : Fin x.k) := log (x.L i-1).doubleFactorial -
  ((x.L i:ℝ)/2*(log x.N-1)+((x.L i:ℝ)-x.N)/2+log 2/2)

lemma term_bound (i : Fin x.k) : |x.term i| ≤ 4*(x.k:ℝ)^2/x.N := by
  have a : x.L i + 2*x.k + forbDeg x.F (x.s i) = x.n+1 := by
    have e := support_size x.clean x.s.toEmbedding i
    rw [x.rcard] at e
    exact e
  have f := (x.bound (x.s i)).trans x.Δle
  have b := x.plenty
  have c := x.nk
  have u := x.big
  have p : 0 < x.L i := by omega
  have j : (x.N:ℝ) ≤ 2*x.L i := by exact_mod_cast (show x.N ≤ 2*x.L i by omega)
  have g : |(x.L i:ℝ)-x.N| ≤ 2*x.k := by
    rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show x.L i ≤ 2*x.k+x.N ∧ x.N ≤ 2*x.k+x.L i by omega)
  have h := Colour.Integral.odd_stirling (x.aP.even i) p
  have e := Palettes.entropy_point (by positivity : 0 < (x.L i:ℝ)) x.Npos
  rw [log_div (by positivity) x.Npos.ne'] at e
  have y : (1:ℝ)/x.L i ≤ (2:ℝ)/x.N := by
    rw [div_le_div_iff₀ (by positivity) x.Npos];linarith
  have l := pow_le_pow_left₀ (abs_nonneg _) g 2
  rw [sq_abs] at l
  have z := div_le_div_of_nonneg_right l x.Npos.le
  have m : (2:ℝ)/x.N ≤ 2*(x.k:ℝ)^2/x.N := div_le_div_of_nonneg_right
    (by nlinarith [x.kR]) x.Npos.le
  change |log (x.L i-1).doubleFactorial - ((x.L i:ℝ)/2*(log (x.L i)-1)+log 2/2)| ≤ _ at h
  rw [term,abs_le]
  simp only [div_eq_mul_inv] at e h y m z ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,e.1,e.2,y,z,m]

lemma support_sum :
    supportErr x.P x.ρ = ∑ i, x.term i := by
  have e : (∑ i, (x.L i:ℝ)) = x.D₀ := by rw [← Nat.cast_sum];exact_mod_cast (Palettes.total_support x.P).symm
  have a : (x.D₀:ℝ)-x.k*(x.N:ℝ) = -(x.ρ:ℝ)-x.k*((x.k:ℝ)-1) := by
    linear_combination x.supports - (x.k:ℝ)*x.nR
  rw [supportErr,Palettes.B₀,Nat.cast_prod,log_prod (fun i _ => by positivity)]
  simp only [term,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul,← sum_div,e]
  unfold D₀ L N at *
  linear_combination a/2

theorem support_bound : |supportErr x.P x.ρ| ≤ 4*x.B := by
  rw [x.support_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun i _ => x.term_bound i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,B,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [x.k3]) x.Npos.le

lemma level_bound : x.N ≤ x.I ∧
    (x.N:ℝ)*x.h/6+x.I = PalomarStsV4.blockBound x.N := by
  have h : (x.D₁:ℝ) ≤ x.N*((x.N:ℝ)-7) := by
    rw [← x.balance]
    exact mul_le_mul_of_nonneg_left (by linarith [x.hhigh,x.kR,x.Nr]) x.Npos.le
  have v : x.D₁+7*x.N ≤ x.N*x.N := by
    exact_mod_cast (show (x.D₁:ℝ)+7*x.N ≤ x.N*(x.N:ℝ) by linarith)
  have y := x.Np
  have b : x.N*(x.N-1)+x.N = x.N*x.N := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel y]
  have t : 6*x.I = x.N*(x.N-1)-x.D₁ := Nat.mul_div_cancel' x.six
  refine ⟨by omega,?_⟩
  have e : x.D₁ + 6*x.I = x.N*(x.N-1) := by omega
  have q := congrArg (fun a : ℕ => (a:ℝ)) e
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub y,Nat.cast_one] at q
  rw [x.balance,PalomarStsV4.blockBound]
  linarith

#print axioms support_bound
#print axioms level_bound

end Data

end TdHost.Evaluation
end
end
