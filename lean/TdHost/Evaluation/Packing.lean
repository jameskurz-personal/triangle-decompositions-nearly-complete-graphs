module

public import TdHost.Evaluation.Factors

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Real Filter Topology Ledger SecondOrder
open PalomarStsV4 (blockBound partialFormula)

/-- Real-valued extension of partial_eq. A nonconstant degree list
need not have integral mean degree. -/
lemma partial_real {n I : ℕ} {f : ℝ} (hn : (2:ℝ) < n) (hf : (0:ℝ) < f)
    (eq : (n:ℝ)*f/6 + I = blockBound n) :
    partialFormula n I = exp (pack n f I) := by
  let B := blockBound n
  let z := (n:ℝ)*f/6
  change z + I = B at eq
  have hz : 0 < z := by unfold z; positivity
  have hi : (I:ℝ) < B := by linarith
  have hb : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) I]
  have hq : (I:ℝ)/B < 1 := (div_lt_one hb).mpr hi
  have ht : (n.choose 3:ℝ) = B*((n:ℝ)-2) := by
    rw [Partial.Loop.choose_three (by exact_mod_cast hn)]
    unfold B blockBound
    ring
  have hw : fallLog z I = log (Gamma (B+1)) - log (Gamma (B-I+1)) := by
    rw [← Analysis.Telescoping.log_falling _ hi, ← sum_range_reflect (fun i => log (B-i))]
    apply sum_congr rfl
    intro i h
    rw [Nat.cast_sub (by have := mem_range.mp h; omega),Nat.cast_sub
      (by have := mem_range.mp h; omega),Nat.cast_one]
    congr 1
    linarith
  have hp := Gamma_pos_of_pos (show 0 < B+1 by positivity)
  have hm := Gamma_pos_of_pos (show 0 < B-I+1 by linarith)
  have ht' : 0 < B*((n:ℝ)-2) := mul_pos hb (by linarith)
  have hi' : (0:ℝ) < I.factorial := by positivity
  change 1 / (I.factorial:ℝ) * (n.choose 3:ℝ)^I *
    (Gamma (B+1) / (Gamma (B-I+1)*B^I))^3 *
    exp (((n:ℝ)+1)*PalomarStsV4.fFun (I/B)+PalomarStsV4.gFun (I/B)) = _
  rw [Interop.f_eq,Interop.g_eq (by positivity) hq,ht]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div one_ne_zero hi'.ne',log_one,log_pow,log_pow,log_div hp.ne' (by positivity),
    log_mul hm.ne' (by positivity),log_pow,pack]
  dsimp only
  unfold z at hw
  rw [hw]
  unfold B blockBound
  ring

def packingResidual (N H : ℝ) (I : ℕ) :=
  err N H - remainder I - 3*ratioError (N*H/6) I

/-- (10.6) and the first table, retaining the errors from Stirling,
the Gamma ratio and the analytic expansion separately. -/
theorem packing_log {κ : ℝ} (hk : 0 < κ) (hu : κ < 1) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (H : ℝ) (I : ℕ),
      2 < (N:ℝ) → (N:ℝ)^κ ≤ H → 0 < (I:ℝ) →
      (N:ℝ)*H/6+I = blockBound N →
      0 < StsV4.partialStsCount N I ∧
      ∃ θ : ℝ, |θ| ≤ C * (log N / N) ∧
      log (StsV4.partialStsCount N I) + extra N H =
        base N H + packingResidual N H I + θ := by
  obtain ⟨C,m,b⟩ := Inputs.partial_count hk hu
  refine ⟨C,m,fun N hn H I hN hH hi eq => ?_⟩
  have hn' : 0 < (N:ℝ) := by linarith
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have i : (I:ℝ) < blockBound N := by nlinarith
  have p : 1-(I:ℝ)/blockBound N = H/((N:ℝ)-1) := by
    unfold blockBound at *
    have : 0 < (N:ℝ)-1 := by linarith
    field_simp
    linarith
  have g : (N:ℝ)^κ ≤ N*(1-I/blockBound N) := by
    rw [p,← mul_div_assoc,le_div_iff₀ (by linarith : 0 < (N:ℝ)-1)]
    nlinarith [Real.rpow_pos_of_pos hn' κ]
  obtain ⟨θ,hθ,a⟩ := b N hn I i g
  have e : (StsV4.partialStsCount N I:ℝ) = exp (pack N H I + θ) := by
    rw [a,exp_add (pack N H I),← partial_real hN hh eq,partialFormula,exp_add _ θ,← mul_assoc]
  constructor
  · exact_mod_cast (show (0:ℝ) < StsV4.partialStsCount N I by rw [e]; positivity)
  refine ⟨θ,hθ,?_⟩
  rw [e,log_exp,pack_reduced hN hh hi eq,packingResidual]
  linarith only [cancellation N H I hN hh hi eq]

variable {ι : Type} {l : Filter ι} {N H : ι → ℝ} {I : ι → ℕ}

theorem packingResidual_limit (hn : Tendsto N l atTop) (hh : Tendsto H l atTop)
    (hi : Tendsto I l atTop) (hs : Tendsto (fun i => H i^3/N i) l (𝓝 0)) :
    Tendsto (fun i => packingResidual (N i) (H i) (I i)) l (𝓝 0) := by
  have pos := (hn.eventually (eventually_gt_atTop 2)).and (hh.eventually (eventually_gt_atTop 2))
  have y : Tendsto (fun i => 1/H i) l (𝓝 0) := tendsto_const_nhds.div_atTop hh
  have v : Tendsto (fun i => H i^3/(N i-1)) l (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun i => 2*(H i^3/N i)) l (𝓝 0)
      by simpa using hs.const_mul 2)
    · filter_upwards [pos] with i ⟨a,b⟩
      exact div_nonneg (by positivity) (by linarith)
    filter_upwards [pos] with i ⟨a,b⟩
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left a.le (by positivity : 0 ≤ H i^3)]
  have p : Tendsto (fun i => H i/(N i-1)) l (𝓝 0) := by
    have a := v.mul (y.pow 2)
    rw [zero_mul] at a
    apply a.congr'
    filter_upwards [pos] with i ⟨a,b⟩
    have : 0 < N i-1 := by linarith
    field_simp
  have w : Tendsto (fun i => (N i-1)^2*(H i/(N i-1))^3) l (𝓝 0) := by
    apply v.congr'
    filter_upwards [pos] with i ⟨a,b⟩
    have : 0 < N i-1 := by linarith
    field_simp
  have z : Tendsto (fun i => 4*(N i*H i/6)) l atTop := by
    apply tendsto_atTop_mono' l _ hn
    filter_upwards [pos] with i ⟨a,b⟩
    nlinarith
  have b : Tendsto (fun i => ratioError (N i*H i/6) (I i)) l (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop z)
    all_goals
      filter_upwards [pos] with i ⟨a,b⟩
      have t := ratio_bound (by positivity : (0:ℝ) < N i*H i/6) (I i)
      first | exact t.1 | exact t.2
  simpa [packingResidual,err,Function.comp_def] using
    (((bulk_limit p y w).sub (remainder_limit.comp hi)).sub (b.const_mul 3))

#print axioms packing_log
#print axioms packingResidual_limit

end TdHost.Evaluation
end
end
