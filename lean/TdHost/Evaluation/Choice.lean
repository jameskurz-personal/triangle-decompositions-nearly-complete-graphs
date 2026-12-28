module

public import TdHost.Evaluation.Uniform
public import TdHost.Evaluation.Count

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Filter Real Topology Reserve
open PalomarTdHost (IsDivisible maxDeg minDeg)
variable {n k q : ℕ} {α κ C : ℝ} {F : SimpleGraph (Fin n)}

def omegaFn (κ α : ℝ) (q N : ℕ) := (N:ℝ)^(κ-α*q)
def length (κ : ℝ) (n : ℕ) := ⌈(n:ℝ)^κ⌉₊

lemma length_scale (hn : 1 ≤ n) (hp : 0 < κ) : Scale κ 2 n (length κ n) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := one_le_rpow h hp.le
  unfold Scale length
  constructor
  · linarith [Nat.le_ceil ((n:ℝ)^κ)]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^κ)]

lemma omega_limit (h : α*q < κ) : Tendsto (omegaFn κ α q) atTop atTop :=
  (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop

def Eligible (α C : ℝ) (q : ℕ) (F : SimpleGraph (Fin n)) :=
  IsDivisible F ∧ (maxDeg F:ℝ) ≤ (n:ℝ)^α ∧
    (q = 3 ∨ (q = 2 ∧ (maxDeg F:ℝ)-minDeg F ≤ C))

lemma degree_cap (a : Eligible α C q F) (h : 0 ≤ α) (hn : 1 ≤ n) :
    (DeltaPlus F:ℝ) ≤ (n:ℝ)^α := by
  rw [DeltaPlus,Nat.cast_max,← maxDeg_eq,Nat.cast_one]
  exact max_le a.2.1 (one_le_rpow (by exact_mod_cast hn) h)

lemma sparse (a : Eligible α C q F) (h : 0 ≤ α) (hn : 1 ≤ n) (j : α*q < κ) :
    maxForbDeg F ≤ length κ n := by
  have b : α ≤ κ := by
    rcases a.2.2 with rfl|⟨rfl,_⟩ <;> norm_num at j <;> linarith
  have t := (degree_cap a h hn).trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) b)
  exact (maxForbDeg_le_DeltaPlus _).trans (by exact_mod_cast t.trans (Nat.le_ceil _))

namespace Data
variable (x : Data)

lemma spread (a : (maxDeg x.F:ℝ)-minDeg x.F ≤ C) (u v : x.V) :
    (forbDeg x.G u:ℝ)-forbDeg x.G v ≤ C+1 := by
  have d : forbDeg x.G u ≤ maxDeg x.F := by
    rw [maxDeg_eq]
    exact (Nat.le_add_left _ _).trans ((split_degree x.F u).le.trans (forbDeg_le_max _ _))
  have b : minDeg x.F ≤ forbDeg x.F v := by
    rw [forbDeg_eq_degree]
    exact SimpleGraph.minDegree_le_degree _ _
  have c : minDeg x.F ≤ 1+forbDeg x.G v :=
    b.trans ((split_degree x.F v).ge.trans (Nat.add_le_add_right (cross_card x.clean v) _))
  have r : (minDeg x.F:ℝ) ≤ 1+forbDeg x.G v := by exact_mod_cast c
  linarith [show (forbDeg x.G u:ℝ) ≤ maxDeg x.F by exact_mod_cast d]

lemma power (a : Eligible α C q x.F) (h : 0 ≤ α) (j : α*q < κ)
    (e : x.k = length κ x.n) :
    (x.Δ:ℝ)^q ≤ x.k / omegaFn κ α q x.N := by
  have p := x.Npos
  rw [omegaFn,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((x.n:ℝ)^α)^q*(x.n:ℝ)^(κ-α*q) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) (degree_cap a h x.np) q
      exact rpow_le_rpow x.Npos.le x.Nle (sub_nonneg.mpr j.le)
    _ = (x.n:ℝ)^κ := by rw [← Real.rpow_mul_natCast x.npos.le,← rpow_add x.npos,add_sub_cancel]
    _ ≤ x.k := by rw [e];exact Nat.le_ceil _

lemma conditions (a : Eligible α C q x.F) (h : 0 ≤ α) (j : α*q < κ)
    (hp : 0 < κ) (hu : κ < 1/100) (e : x.k = length κ x.n) :
    x.Conditions κ (C+1) (omegaFn κ α q) := by
  have b := x.power a h j e
  have u : DeltaPlus x.G ≤ x.Δ :=
    max_le (maxForbDeg_le_iff.mpr x.Gbound) (one_le_DeltaPlus _)
  have v : (x.Δ:ℝ)^2 ≤ x.k / omegaFn κ α q x.N := by
    apply le_trans _ b
    exact pow_le_pow_right₀ (by exact_mod_cast one_le_DeltaPlus x.F)
      (by rcases a.2.2 with rfl|⟨rfl,_⟩ <;> decide)
  have c : 0 < omegaFn κ α q x.N := by unfold omegaFn; have := x.Npos; positivity
  refine ⟨?_,?_,?_⟩
  · have sc := length_scale x.np hp
    rw [← e] at sc
    have g := reduce_scale hp hu (by norm_num : (0:ℝ) < 2) sc (N := x.N)
      (by have := x.nk;omega) (by have := x.nk;have := x.plenty;omega)
    rw [show (2:ℝ)*2 = 4 by norm_num] at g
    exact g
  · rw [E,div_le_div_iff₀ x.kpos c,one_mul]
    exact (le_div_iff₀ c).mp v
  rcases a.2.2 with rfl|⟨rfl,t⟩
  · exact Or.inl ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr u) 3).trans b)
  exact Or.inr ⟨(pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr u) 2).trans v,x.spread t⟩

#print axioms conditions
end Data

end TdHost.Evaluation
end
end
