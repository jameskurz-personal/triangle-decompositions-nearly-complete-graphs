module

public import TdHost.Evaluation.Data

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

def B := (x.k:ℝ)^4/x.N
def E := (x.Δ:ℝ)^2/x.k
def phiSq := ∑ v, (forbDeg x.G v:ℝ)^2
def shiftSq := ∑ v, ((x.δ v:ℝ)-x.k)^2
def mean := 2*(x.m:ℝ)/x.n

lemma monotone (i : ℕ) (hi : i ≤ 4) : (x.k:ℝ)^i ≤ (x.k:ℝ)^4 :=
  pow_le_pow_right₀ (by linarith [x.kR]) hi
lemma ΔR : (x.Δ:ℝ) ≤ x.k := by exact_mod_cast x.Δle
lemma k3 : (x.k:ℝ)^3 ≤ (x.k:ℝ)^4 := x.monotone 3 (by decide)
lemma k2 : (x.k:ℝ)^2 ≤ (x.k:ℝ)^4 := x.monotone 2 (by decide)
lemma mean_le : x.mean ≤ x.k :=
  (div_le_iff₀ x.npos).mpr (x.mle.trans (by rw [mul_comm (x.k:ℝ)]; gcongr; exact x.Δle))

lemma diff_div {u v A b : ℝ} (a : |u-v| ≤ A) (q : |v/x.n| ≤ b) :
    |u/x.N-v/x.n| ≤ (A+x.k*b)/x.N := by
  have e : u/x.N-v/x.n = ((u-v)+x.k*(v/x.n))/x.N := by
    have := x.npos
    have := x.Npos
    field_simp
    linear_combination -v*x.nR
  rw [e,abs_div,abs_of_pos x.Npos]
  apply div_le_div_of_nonneg_right _ x.Npos.le
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos x.kpos]
  exact add_le_add a (mul_le_mul_of_nonneg_left q x.kpos.le)

lemma mean_diff :
    |x.h-x.k-x.mean| ≤ 5*(x.k:ℝ)^2/x.N ∧
    |2*x.M/(x.N:ℝ)-x.mean| ≤ 5*(x.k:ℝ)^2/x.N := by
  have a : |2*(x.m:ℝ)/x.n| ≤ x.k := by rw [abs_of_nonneg (by positivity)];exact x.mean_le
  have b : (x.D₁:ℝ)-x.N*(x.k:ℝ)-2*x.m = -(x.k:ℝ)^2+x.k-3*x.ρ := by
    linear_combination x.totalR + x.supports - (x.k:ℝ)*x.nR
  have e : |(x.D₁:ℝ)-x.N*(x.k:ℝ)-2*x.m| ≤ 4*(x.k:ℝ)^2 := by
    rw [b,abs_le]
    constructor <;> nlinarith [x.ρle,x.kR]
  have f : |2*(x.M:ℝ)-2*x.m| ≤ 4*(x.k:ℝ)^2 := by
    rw [← x.lost,abs_le]
    push_cast
    constructor <;> linarith [x.ρle,show 0 ≤ (x.ρ:ℝ) by positivity]
  have g := x.diff_div e a
  rw [sub_div,mul_div_cancel_left₀ _ x.Npos.ne',← x.avg] at g
  rw [show 5*(x.k:ℝ)^2 = 4*(x.k:ℝ)^2+x.k*x.k by ring]
  exact ⟨g,x.diff_div f a⟩

lemma square_diff {u v : ℝ} (a : |u-v| ≤ 5*(x.k:ℝ)^2/x.N) (b : |u+v| ≤ 4*x.k) :
    |u^2-v^2| ≤ 20*x.B := by
  rw [sq_sub_sq,abs_mul]
  apply (mul_le_mul b a (abs_nonneg _) (by positivity)).trans
  unfold B
  calc
    _ = 20*((x.k:ℝ)^3/x.N) := by ring
    _ ≤ _ := by gcongr <;> linarith [x.kR]

lemma mean_squares :
    |(x.h-x.k)^2-x.mean^2| ≤ 20*x.B ∧ |(2*x.M/(x.N:ℝ))^2-x.mean^2| ≤ 20*x.B ∧
      |meanError x.n x.k x.m x.h| ≤ 20*x.B := by
  have p : 0 ≤ x.mean := by unfold mean; positivity
  have a : 2*x.M/(x.N:ℝ) ≤ x.h := by
    rw [x.avg,x.total,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨x.square_diff x.mean_diff.1 ?_,x.square_diff x.mean_diff.2 ?_,?_⟩
  · rw [abs_le]; constructor <;> linarith [x.hlow,x.hhigh,x.mean_le,x.kR]
  · rw [abs_le]; constructor <;> linarith [x.hhigh,x.mean_le,x.kR,
      show 0 ≤ 2*x.M/(x.N:ℝ) by positivity]
  have b := x.square_diff (u := x.h) (v := x.k+x.mean) (by rw [← sub_sub]; exact x.mean_diff.1)
    (by rw [abs_le];constructor <;> linarith [x.hhigh,x.hlow,x.mean_le,x.kR])
  unfold meanError
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 12)]
  exact le_trans (div_le_self (abs_nonneg _) (by norm_num)) b

lemma a_bound : |x.a/x.n| ≤ (x.k:ℝ)^2 := by
  have q := sum_le_sum (s := univ) fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg (forbDeg x.F v))
    (le_trans (Nat.cast_le.mpr (x.bound v)) x.ΔR) 2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at q
  rw [abs_of_nonneg (by unfold a; positivity)]
  exact (div_le_iff₀ x.npos).mpr q

lemma square_sum (g : x.V → ℝ) (u : ∀ v, |g v| ≤ x.k)
    (e : ∀ v, v ∉ X x.F x.τ → g v = forbDeg x.F v) :
    |(∑ v, g v^2)/x.N-x.a/x.n| ≤ 14*x.B := by
  have w := few x.τ x.clean x.sparse (by rw [x.rcard];omega)
  have h : (∑ r : x.R, (forbDeg x.F r:ℝ)^2) ≤ (x.k:ℝ)^3 := by
    have l := sum_le_sum (s := univ) fun r (_ : r ∈ (univ : Finset ↥x.R)) =>
      pow_le_pow_left₀ (Nat.cast_nonneg (forbDeg x.F r)) ((Nat.cast_le.mpr (x.bound r)).trans x.ΔR) 2
    rwa [sum_const,card_univ,Fintype.card_coe,x.rcard,nsmul_eq_mul,← pow_succ'] at l
  have j : |(∑ v, g v^2) - ∑ v : x.V, (forbDeg x.F v:ℝ)^2| ≤ 12*(x.k:ℝ)^4 := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ v : x.V, if v ∈ X x.F x.τ then (x.k:ℝ)^2 else 0 := by
        apply sum_le_sum
        intro v _
        split
        · have l := pow_le_pow_left₀ (abs_nonneg _) (u v) 2
          rw [sq_abs] at l
          rw [abs_le]
          have q := pow_le_pow_left₀ (Nat.cast_nonneg (forbDeg x.F v)) ((Nat.cast_le.mpr (x.bound v)).trans x.ΔR) 2
          constructor <;> linarith [sq_nonneg (g v),sq_nonneg (forbDeg x.F v:ℝ)]
        next b => simp [e v b]
      _ ≤ _ := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (show ((X x.F x.τ).card:ℝ) ≤ 12*(x.k:ℝ)^2 by exact_mod_cast w)
          (by positivity : 0 ≤ (x.k:ℝ)^2)).trans_eq (by ring)
  have l : (∑ r : x.R, (forbDeg x.F r:ℝ)^2) + (∑ v : x.V, (forbDeg x.F v:ℝ)^2) = x.a := by
    unfold a
    convert Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ x.R)
      (fun v => (forbDeg x.F v:ℝ)^2) using 1; congr!
  have t : |(∑ v, g v^2) - x.a| ≤ 13*(x.k:ℝ)^4 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp j).1,(abs_le.mp j).2,h,l,x.k3,
      show 0 ≤ (∑ r : x.R, (forbDeg x.F r:ℝ)^2) by positivity]
  apply (x.diff_div t x.a_bound).trans
  unfold B
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [x.k3]) x.Npos.le

end Data

end TdHost.Evaluation
end
end
