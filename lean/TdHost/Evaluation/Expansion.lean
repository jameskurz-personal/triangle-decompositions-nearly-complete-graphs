module

public import TdHost.Evaluation.Packing

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Real Ledger Colour.Palette Filter Topology

def oddErr (d : ℕ) := remainder d - remainder (d/2)
def ratioErr (d : ℕ) := 2*remainder (d/2) - remainder d

lemma odd_expansion {d : ℕ} (hd : 0 < d) (he : Even d) :
    log (d-1).doubleFactorial = (d:ℝ)/2 * (log d-1) + log 2/2 + oddErr d := by
  obtain ⟨j,rfl⟩ := he
  rw [← two_mul,log_odd _ (by omega),oddErr,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

lemma ratio_expansion {d : ℕ} (hd : 0 < d) (he : Even d) :
    log d.doubleFactorial - log (d-1).doubleFactorial =
      (log (π*d)-log 2)/2 + ratioErr d := by
  obtain ⟨j,rfl⟩ := he
  rw [← two_mul,log_even _ (by omega),log_odd _ (by omega),ratioErr,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  ring

theorem double_errors {ι : Type} {l : Filter ι} {d : ι → ℕ} (hd : Tendsto d l atTop) :
    Tendsto (fun i => oddErr (d i)) l (𝓝 0) ∧ Tendsto (fun i => ratioErr (d i)) l (𝓝 0) := by
  have a : Tendsto (fun i => d i / 2) l atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [hd.eventually (eventually_ge_atTop (2*m))] with i hi
    omega
  have b := remainder_limit.comp hd
  have c := remainder_limit.comp a
  exact ⟨by simpa [oddErr,Function.comp_def] using b.sub c,
    by simpa [ratioErr,Function.comp_def] using (c.const_mul 2).sub b⟩

variable {k : ℕ} {V : Type} [Fintype V]

def supportErr (P : V → Finset (Fin k)) (ρ : ℝ) : ℝ :=
  log (Palettes.B₀ P) - ((D P:ℝ)/2 * (log (Fintype.card V)-1) - ρ/2 -
    (k:ℝ)*(k-1)/2 + k/2*log 2)

def prefactorErr (D₀ D₁ : ℕ) : ℝ :=
  oddErr D₁ + ratioErr D₀ + (log D₀ - log D₁)/2

set_option maxHeartbeats 1500000 in
theorem log_collected (G : SimpleGraph V) (P : V → Finset (Fin k))
    (hn : 0 < (Fintype.card V)) (hp : 0 < D P) (he : Even (D P)) :
    let d := listOf P
    let D₁ := ∑ v, delta G d v
    let h := Local.meanDeg (delta G d)
    log (collected G P) - extra (Fintype.card V) h = log (Palettes.B₀ P) + (k:ℝ)/4 - h^2/4 +
      correction G d + prefactorErr (D P) D₁ := by
  let d := listOf P
  let D₁ := ∑ v, delta G d v
  have ad : D₁ = D P + 2*edges G := total_delta G d
  have p : 0 < D₁ := by omega
  have e : Even D₁ := by rw [ad]; exact he.add (even_two_mul _)
  have hd : ((Fintype.card V):ℝ) * Local.meanDeg (delta G d) = D₁ := by
    rw [Local.meanDeg,mul_div_cancel₀ _ (by positivity),Local.degSum,
      ← Nat.cast_sum]
  have n' : (0:ℝ) < (Fintype.card V) := by positivity
  have b : (0:ℝ) < Palettes.B₀ P := by exact_mod_cast Palettes.B₀_pos P
  have a (u : ℕ) : (0:ℝ) < u.doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  dsimp only [collected,extra,prefactorErr]
  rw [log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) b.ne',
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (a _).ne',log_div (a _).ne' (a _).ne',log_pow,log_pow,
    ratio_expansion hp he,odd_expansion p e,Nat.cast_sub hn,Nat.cast_one,hd,
    log_mul pi_pos.ne' (by positivity : (D P:ℝ) ≠ 0),log_mul pi_pos.ne' (by positivity : (D₁:ℝ) ≠ 0)]
  unfold D₁ d
  ring

def lambdaError (n k m : ℝ) :=
  (n*(n-1)/6-m/3)*(log (n-k)-log n) + n*k/6-k/6+k^2/12-k*m/(3*n)

def meanError (n k m h : ℝ) := (h^2 - (k+2*m/n)^2)/12

def target (n m a t : ℝ) := mainLog n - m/3*log n + 1/(4*n)*a - m^2/(3*n^2) - t/n

/- Table 2. Every reserve monomial cancels, including both occurrences
of the reserve degree sum and the mixed term km/n. -/
set_option maxHeartbeats 1500000 in
theorem table (n k m ρ h a t D₀ : ℝ) (hd : D₀ + ρ = k*(n-2*k+1)) :
    let N := n-k
    let μ := k*(k-1)/2
    let D₁ := D₀ + 2*(m-ρ)
    μ*log N + (mainLog N - D₁/6*log N + h^2/6) +
      (D₀/2*(log N-1) - ρ/2 - μ + k/2*log 2) + k/4 - h^2/4 +
      (1/(4*n)*a - t/n) =
      target n m a t + lambdaError n k m - meanError n k m h := by
  dsimp only [target,lambdaError,meanError,mainLog]
  rw [show D₀ = k*(n-2*k+1)-ρ by linarith]
  ring

theorem target_exp {n : ℕ} (F : SimpleGraph (Fin n)) :
    exp (target n (PalomarTdHost.edgeCount F) (∑ v, (PalomarTdHost.vdeg F v:ℝ)^2)
      (PalomarTdHost.t3 F)) =
    PalomarTdHost.calA F * exp (-(PalomarTdHost.t3 F:ℝ)/n) := by
  rw [PalomarTdHost.calA,← exp_add]
  congr 1
  unfold target mainLog PalomarTdHost.mainL PalomarTdHost.cLin PalomarTdHost.cZero
  rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem constant_factor :
    exp PalomarTdHost.cZero = √(3/2) * exp (19/72) := by
  rw [PalomarTdHost.cZero,exp_add,mul_comm,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num),
    mul_comm (1/2:ℝ)]

#print axioms log_collected
#print axioms table
#print axioms target_exp
#print axioms constant_factor

end TdHost.Evaluation
end
end
