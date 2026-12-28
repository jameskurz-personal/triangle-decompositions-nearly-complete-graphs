module

public import TdHost.Evaluation.Expansion
public import TdHost.Evaluation.Triangles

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

structure Data where
  n : ℕ
  k : ℕ
  F : SimpleGraph (Fin n)
  p : Pattern F k
  div : PalomarTdHost.IsDivisible F
  big : 660 ≤ k
  size : k^100 ≤ n-k
  sparse : maxForbDeg F ≤ k

namespace Data
variable (x : Data)

abbrev R := x.p.1
abbrev s := x.p.2.1
abbrev τ := x.p.2.2.val
abbrev V := Outside x.R
abbrev N := Fintype.card x.V
abbrev P := K x.F x.τ x.s.toEmbedding
abbrev G := induced x.F x.R
abbrev d := listOf x.P
abbrev δ := delta x.G x.d
abbrev D₀ := D x.P
abbrev D₁ := ∑ v, x.δ v
abbrev h := Local.meanDeg x.δ
abbrev varD := Local.degVar x.δ
abbrev I := Pinning.level x.N x.D₁
abbrev ρ := rho x.F x.R
abbrev m := PalomarTdHost.edgeCount x.F
abbrev M := edges x.G
abbrev t := t3 x.F
abbrev Δ := DeltaPlus x.F
def a := ∑ v, (forbDeg x.F v:ℝ)^2
def goal := target x.n x.m x.a x.t
def value := summand x.p

lemma clean : Clean x.F x.τ := x.p.2.2.property
lemma rcard : x.R.card = x.k := named_size x.s
lemma nk : x.N + x.k = x.n := by rw [← x.rcard]; exact outside_card x.R
lemma sub : x.N = x.n-x.k := by have := x.nk; omega
lemma bigN : x.k^100 ≤ x.N := by rw [x.sub]; exact x.size
lemma roomN : 330*x.k^3 ≤ x.N := (costs x.big x.bigN).1
lemma plenty : 330*x.k ≤ x.N := (Nat.mul_le_mul_left 330
  (Nat.le_self_pow (by decide : 3 ≠ 0) x.k)).trans x.roomN
lemma kp : 0 < x.k := lt_of_lt_of_le (by decide) x.big
lemma Np : 0 < x.N := lt_of_lt_of_le (by have := x.kp; positivity) x.plenty
lemma np : 0 < x.n := by rw [← x.nk]; exact Nat.add_pos_left x.Np _
lemma nR : (x.N:ℝ) + x.k = x.n := by exact_mod_cast x.nk
lemma kR : (660:ℝ) ≤ x.k := by exact_mod_cast x.big
lemma Nr : 330*(x.k:ℝ) ≤ x.N := by exact_mod_cast x.plenty
lemma Npos : (0:ℝ) < x.N := by exact_mod_cast x.Np
lemma npos : (0:ℝ) < x.n := by exact_mod_cast x.np
lemma kpos : (0:ℝ) < x.k := by exact_mod_cast x.kp
lemma aP : Palettes.Admissible x.P 12 :=
  admissible x.clean x.div x.sparse (by rw [x.rcard];omega) _
lemma total : x.D₁ = x.D₀ + 2*x.M := total_delta x.G x.d
lemma lost : x.M + x.ρ = x.m := lost_edges x.clean
lemma totalR : (x.D₁:ℝ) = x.D₀ + 2*((x.m:ℝ)-x.ρ) := by
  have e : (x.M:ℝ) + x.ρ = x.m := by exact_mod_cast x.lost
  rw [x.total,← e]
  push_cast
  ring
lemma supports : (x.D₀:ℝ) + x.ρ = x.k*((x.n:ℝ)-2*x.k+1) := by
  have a : (x.D₀:ℝ) + 2*x.k*x.k + x.ρ = x.k*((x.n:ℝ)+1) := by
    exact_mod_cast total_support_size x.clean x.s
  linarith
lemma avg : x.h = (x.D₁:ℝ)/x.N := by rw [h,Local.meanDeg,Local.degSum,← Nat.cast_sum]
lemma balance : (x.N:ℝ)*x.h = x.D₁ := by rw [x.avg,mul_div_cancel₀ _ x.Npos.ne']
lemma six : 6 ∣ x.N*(x.N-1)-x.D₁ := level_six x.clean x.div x.sparse x.s
lemma Δle : x.Δ ≤ x.k := max_le x.sparse x.kp
lemma bound (v : Fin x.n) : forbDeg x.F v ≤ x.Δ :=
  (forbDeg_le_max _ _).trans (maxForbDeg_le_DeltaPlus _)
lemma Gbound (v : x.V) : forbDeg x.G v ≤ x.Δ := by
  have a := split_degree x.F v
  exact (Nat.le_add_left _ _).trans (a.le.trans (x.bound _))
lemma ρle : (x.ρ:ℝ) ≤ (x.k:ℝ)^2 := by
  have a := sum_le_sum (s := univ) fun v (_ : v ∈ (univ : Finset ↥x.R)) => (x.bound v).trans x.Δle
  rw [sum_const,card_univ,Fintype.card_coe,x.rcard,smul_eq_mul,← sq] at a
  exact_mod_cast a
lemma mle : 2*(x.m:ℝ) ≤ x.n*x.Δ := by
  have a := sum_le_sum (s := univ) fun v _ => x.bound v
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_forbDeg] at a
  exact_mod_cast a
lemma D₀lo : x.N*(x.k-2) ≤ x.D₀ := by
  have a := sum_le_sum (s := univ) fun v _ => degree_lower x.clean x.s.toEmbedding v
  rw [sum_const,card_univ,smul_eq_mul] at a
  exact a
lemma D₀pos : x.N ≤ x.D₀ := by
  have a := x.big
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < x.k-2)).trans x.D₀lo
lemma point (v : x.V) : (x.k:ℝ)-2 ≤ x.δ v ∧ (x.δ v:ℝ) ≤ x.k+(x.Δ:ℝ) := by
  have a : x.δ v + (if v ∈ X x.F x.τ then 2 else 0) = x.k + forbDeg x.F v := final_list x.clean x.s v
  have := x.bound v
  rw [sub_le_iff_le_add]
  exact_mod_cast (show x.k ≤ x.δ v + 2 ∧ x.δ v ≤ x.k+x.Δ by split at a <;> omega)
lemma h_bounds : (x.k:ℝ)-2 ≤ x.h ∧ x.h ≤ (x.k:ℝ)+x.Δ := by
  have a := sum_le_sum (s := univ) fun v _ => (x.point v).1
  have b := sum_le_sum (s := univ) fun v _ => (x.point v).2
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,mul_comm] at a b
  rw [x.avg,le_div_iff₀ x.Npos,div_le_iff₀ x.Npos]
  exact ⟨a,b⟩
lemma hlow : (x.k:ℝ)/2 ≤ x.h := by linarith [x.h_bounds.1,x.kR]
lemma hhigh : x.h ≤ 2*(x.k:ℝ) := by
  have a : (x.Δ:ℝ) ≤ x.k := by exact_mod_cast x.Δle
  linarith [x.h_bounds.2]
lemma deviation (v : x.V) : |(x.δ v:ℝ)-x.h| ≤ 3*x.Δ := by
  have b : (1:ℝ) ≤ x.Δ := by exact_mod_cast one_le_DeltaPlus x.F
  rw [abs_le]
  constructor <;> linarith [x.h_bounds.1,x.h_bounds.2,(x.point v).1,(x.point v).2]

#print axioms supports
#print axioms deviation

end Data

end TdHost.Evaluation
end
end
