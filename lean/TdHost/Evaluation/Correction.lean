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

lemma phi_bound : |x.phiSq/x.N-x.a/x.n| ≤ 14*x.B := by
  apply x.square_sum (fun v => (forbDeg x.G v:ℝ))
  · intro v
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (x.Gbound v).trans x.Δle
  intro v hv
  have b : cross x.F v = ∅ := filter_eq_empty_iff.mpr fun r _ hr =>
    hv (mem_union_right _ (mem_biUnion.mpr ⟨r,mem_univ _,mem_filter.mpr ⟨mem_univ _,hr⟩⟩))
  have e := split_degree x.F v
  rw [b,card_empty,zero_add] at e
  exact_mod_cast e

lemma shift_bound : |x.shiftSq/x.N-x.a/x.n| ≤ 14*x.B := by
  apply x.square_sum (fun v => (x.δ v:ℝ)-x.k)
  · intro v
    rw [abs_le]
    constructor <;> linarith [(x.point v).1,(x.point v).2,x.ΔR,x.kR]
  intro v hv
  have e := final_list x.clean x.s v
  rw [ite_eq_right hv,add_zero] at e
  have a : (x.δ v:ℝ) = x.k+(forbDeg x.F v:ℝ) := by exact_mod_cast e
  linarith

lemma centered : x.varD/x.N = x.shiftSq/x.N - (x.h-x.k)^2 := by
  have id (v : x.V) : ((x.δ v:ℝ)-x.h)^2 =
      ((x.δ v:ℝ)-x.k)^2 - (x.h-x.k)^2 - 2*(x.h-x.k)*((x.δ v:ℝ)-x.h) := by ring
  have a : x.varD = x.shiftSq - x.N*(x.h-x.k)^2 := by
    change ∑ v, ((x.δ v:ℝ)-x.h)^2 = _
    rw [sum_congr rfl fun v _ => id v,sum_sub_distrib,sum_sub_distrib,sum_const,← mul_sum,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum]
    change x.shiftSq - x.N*(x.h-x.k)^2 - 2*(x.h-x.k)*((x.D₁:ℝ)-x.N*x.h) = _
    rw [x.balance,sub_self,mul_zero,sub_zero]
  rw [a,sub_div,mul_div_cancel_left₀ _ x.Npos.ne']

lemma quartic : x.varD^2/(4*x.N^2*x.h^2) ≤ 81*x.E^2 := by
  have b := sum_le_sum (s := univ) fun v _ => pow_le_pow_left₀ (abs_nonneg _) (x.deviation v) 2
  simp only [sq_abs,sum_const,card_univ,nsmul_eq_mul] at b
  have t : 0 ≤ x.varD := by unfold varD Local.degVar; positivity
  have h : 0 < x.h := lt_of_lt_of_le (by have := x.kpos;positivity) x.hlow
  have z : x.varD/(2*x.N*x.h) ≤ 9*x.E := by
    rw [div_le_iff₀ (by have := x.Npos; positivity)]
    apply le_trans b
    unfold E
    calc
      _ = 9*((x.Δ:ℝ)^2/x.k)*(2*x.N*((x.k:ℝ)/2)) := by have := x.kpos; field_simp;ring
      _ ≤ _ := by gcongr; exact x.hlow
  have j := pow_le_pow_left₀ (by positivity) z 2
  rw [div_pow,show (2*x.N*x.h)^2 = 4*x.N^2*x.h^2 by ring] at j
  exact j.trans_eq (by ring)

lemma triangles : |(t3 x.G:ℝ)/x.N - x.t/x.n| ≤ 2*x.B := by
  obtain ⟨a,b⟩ := triangle_loss x.sparse x.rcard
  have j : |(t3 x.G:ℝ)-x.t| ≤ (x.k:ℝ)^3 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast a)),neg_sub,sub_le_iff_le_add,pow_succ',add_comm]
    exact_mod_cast b
  have q : |(x.t:ℝ)/x.n| ≤ (x.k:ℝ)^2 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ x.npos,mul_comm]
    exact_mod_cast triangle_total x.sparse
  apply (x.diff_div j q).trans
  rw [B,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [x.k3]) x.Npos.le

lemma wedges : (x.M:ℝ) + ∑ v, ((forbDeg x.G v).choose 2:ℝ) = x.phiSq/2 := by
  have a (v : x.V) : (forbDeg x.G v:ℝ)^2 =
      (forbDeg x.G v:ℝ)+2*((forbDeg x.G v).choose 2:ℝ) := by
    suffices ∀ d : ℕ, d^2 = d+2*d.choose 2 by exact_mod_cast this (forbDeg x.G v)
    intro d
    rw [twice_choose]
    cases d <;> simp; ring
  rw [phiSq,sum_congr rfl fun v _ => a v,sum_add_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,sum_forbDeg]
  push_cast
  unfold M edges
  ring

def corrErr := correction x.G x.d - (1/(4*(x.n:ℝ))*x.a - x.t/x.n)

lemma corr_eq : x.corrErr =
    (x.phiSq/x.N - x.a/x.n)/2 - (x.shiftSq/x.N-x.a/x.n)/4 +
    ((x.h-x.k)^2-x.mean^2)/4 - ((2*x.M/(x.N:ℝ))^2-x.mean^2)/4 -
    ((t3 x.G:ℝ)/x.N-x.t/x.n) - x.varD^2/(4*x.N^2*x.h^2) := by
  have w := x.wedges
  unfold M at w
  rw [corrErr,correction,removalExponent,w]
  change 1/(x.N:ℝ)*(x.phiSq/2-(x.M:ℝ)^2/x.N-t3 x.G) - x.varD/(4*x.N) -
    x.varD^2/(4*x.N^2*x.h^2) - _ = _
  rw [show x.varD/(4*x.N) = (x.varD/x.N)/4 by ring,x.centered]
  ring

theorem last_line : |x.corrErr| ≤ 23*x.B + 81*x.E^2 := by
  rw [x.corr_eq,abs_le]
  obtain ⟨a,b⟩ := abs_le.mp x.phi_bound
  obtain ⟨c,d⟩ := abs_le.mp x.shift_bound
  obtain ⟨e,f⟩ := abs_le.mp x.mean_squares.1
  obtain ⟨g,h⟩ := abs_le.mp x.mean_squares.2.1
  obtain ⟨i,j⟩ := abs_le.mp x.triangles
  have u : 0 ≤ x.B := by unfold B;positivity
  have v : 0 ≤ x.varD^2/(4*x.N^2*x.h^2) := by positivity
  constructor <;> linarith only [a,b,c,d,e,f,g,h,i,j,u,v,x.quartic]

#print axioms last_line

end Data

end TdHost.Evaluation
end
end
