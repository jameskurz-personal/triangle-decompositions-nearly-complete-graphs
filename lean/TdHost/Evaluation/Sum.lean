module

public import TdHost.Evaluation.Limits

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

open Ledger
def residual := packingResidual x.N x.h x.I + prefactorErr x.D₀ x.D₁ +
  supportErr x.P x.ρ + x.corrErr + lambdaError x.n x.k x.m - meanError x.n x.k x.m x.h

lemma Dp : 0 < x.D₀ := x.Np.trans_le x.D₀pos
lemma Dp' : 0 < x.D₁ := by rw [x.total]; exact Nat.add_pos_left x.Dp _

lemma packed_limit {l : Filter Data} (hk : Tendsto k l atTop) :
    Tendsto (fun x => packingResidual x.N x.h x.I) l (𝓝 0) := by
  have b : Tendsto (fun x : Data => (x.N:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp (N_limit hk)
  have c : Tendsto h l atTop := by
    apply tendsto_atTop_mono hlow
    exact (tendsto_natCast_atTop_atTop.comp hk).atTop_div_const (by norm_num : (0:ℝ) < 2)
  apply packingResidual_limit b c (tendsto_atTop_mono (fun x => x.level_bound.1) (N_limit hk))
  apply squeeze_zero _ _ (show Tendsto (fun x : Data => 8*x.B) l (𝓝 0) by simpa using (B_limit hk).const_mul 8)
  · intro x
    have p : 0 ≤ x.h := (by have := x.kpos;positivity : 0 ≤ (x.k:ℝ)/2).trans x.hlow
    positivity
  intro x
  have p : 0 ≤ x.h := (by have := x.kpos;positivity : 0 ≤ (x.k:ℝ)/2).trans x.hlow
  rw [B,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ x.Npos.le
  linarith only [pow_le_pow_left₀ p x.hhigh 3,x.k3]

theorem residual_limit {l : Filter Data} (hk : Tendsto k l atTop) (he : Tendsto E l (𝓝 0)) :
    Tendsto residual l (𝓝 0) := by
  have b := B_limit hk
  have a := to_zero last_line (l := l)
    (by simpa using (b.const_mul 23).add ((he.pow 2).const_mul 81))
  have p := to_zero support_bound (l := l) (by simpa using b.const_mul 4)
  have m := to_zero (fun x => x.mean_squares.2.2) (l := l) (by simpa using b.const_mul 20)
  unfold residual
  simpa only [zero_add,sub_zero] using (((((packed_limit hk).add (pref_limit hk he)).add p).add a).add
    (lambda_limit hk)).sub m

lemma col_pos : 0 < collected x.G x.P := by
  have b := Palettes.B₀_pos x.P
  have p := x.Np
  have a (u : ℕ) : 0 < u.doubleFactorial := Nat.doubleFactorial_pos _
  have v := a (x.D₁-1)
  have w := a x.D₀
  have t := a (x.D₀-1)
  change 0 < (2:ℝ)^(x.N-1) * (x.D₁-1).doubleFactorial / (x.N:ℝ)^x.D₁ *
    (x.D₀.doubleFactorial / ((x.D₀-1).doubleFactorial:ℝ)) * Palettes.B₀ x.P * exp _
  positivity

lemma cancel_log :
    (x.k.choose 2:ℝ)*log x.N + base x.N x.h + (log (Palettes.B₀ x.P) + (x.k:ℝ)/4 - x.h^2/4 +
      correction x.G x.d) =
    x.goal + supportErr x.P x.ρ + x.corrErr + lambdaError x.n x.k x.m - meanError x.n x.k x.m x.h := by
  have j : (x.k.choose 2:ℝ) = x.k*((x.k:ℝ)-1)/2 := by
    have e := congrArg (fun u : ℕ => (u:ℝ)) (twice_choose x.k)
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub x.kp,Nat.cast_one] at e
    linarith
  have z := table x.n x.k x.m x.ρ x.h x.a x.t x.D₀ x.supports
  dsimp only at z
  rw [show (x.n:ℝ)-x.k = x.N by linarith [x.nR],← x.totalR] at z
  rw [j,base,x.balance,goal,supportErr,corrErr]
  unfold N D₀ at *
  linarith only [z]

def ratio := x.value * (x.N:ℝ)^x.k.choose 2 / exp x.goal

theorem eval_eq {u v w θ : ℝ} (hp : 0 < StsV4.partialStsCount x.N x.I)
    (a : x.value = (1+u)*(1+v)*(1+w)*StsV4.partialStsCount x.N x.I * collected x.G x.P)
    (b : log (StsV4.partialStsCount x.N x.I) + extra x.N x.h =
        base x.N x.h + packingResidual x.N x.h x.I + θ) :
    x.ratio = (1+u)*(1+v)*(1+w)*exp (x.residual+θ) := by
  have l : log (collected x.G x.P) - extra x.N x.h = log (Palettes.B₀ x.P) + (x.k:ℝ)/4 -
      x.h^2/4 + correction x.G x.d + prefactorErr x.D₀ x.D₁ :=
    log_collected x.G x.P x.Np x.Dp (Palettes.total_even x.aP)
  have e : ((StsV4.partialStsCount x.N x.I:ℝ)*collected x.G x.P)*(x.N:ℝ)^x.k.choose 2 /
      exp x.goal = exp (x.residual+θ) := by
    have p := x.col_pos
    have q := x.Npos
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) p.ne',log_pow,log_exp,log_exp,residual]
    linarith only [x.cancel_log,l,b]
  rw [ratio,a,← e]
  ring

#print axioms residual_limit
#print axioms eval_eq

end Data

end TdHost.Evaluation
end
end
