module

public import TdHost.Evaluation.Aggregate

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Filter Topology Reserve

/-- A single error sequence for every graph size, including the finite
initial segment where the asymptotic estimates are not invoked. -/
theorem envelope (T : Pinning.EmptyTestsInput) (L : Pinning.EmptyLocalLawInput)
    (S : AllTestsSwitchInput) (R : RemovalInput) {α C : ℝ} {q : ℕ}
    (ha : 0 ≤ α) (hC : 0 ≤ C) (j : α*q < 1/100) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n (F : SimpleGraph (Fin n)),
      Eligible α C q F → discrepancy F ≤ ε n := by
  let κ := (α*q + 1/100)/2
  have hκ : 0 < κ := by unfold κ; positivity
  have hu : κ < 1/100 := by unfold κ; linarith
  have hj : α*q < κ := by unfold κ; linarith
  let f (n : ℕ) (G : SimpleGraph (Fin n)) := if Eligible α C q G then discrepancy G else 0
  have chooseMax (n : ℕ) : ∃ G, ∀ F, f n F ≤ f n G := by
    obtain ⟨G,_,b⟩ := exists_max_image univ (f n) univ_nonempty
    exact ⟨G,fun F => b _ (mem_univ _)⟩
  choose G g using chooseMax
  refine ⟨fun n => f n (G n),?_,fun n F h => ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [eventual T L S R ha hκ hu hC hj (by positivity : 0 < ε/2)] with n b
    rw [Real.dist_eq,sub_zero]
    unfold f
    split
    next a =>
      rw [abs_of_nonneg (by unfold discrepancy; positivity)]
      exact (b _ a).trans_lt (by linarith)
    simpa
  simpa only [f,ite_eq_left h] using g n F
end TdHost.Evaluation

namespace PalomarTdHost
open Filter Topology
open TdHost.Evaluation

variable (T : TdHost.Pinning.EmptyTestsInput) (L : TdHost.Pinning.EmptyLocalLawInput)
  (S : TdHost.Reserve.AllTestsSwitchInput) (R : TdHost.Evaluation.RemovalInput)
include T L S R

/-- Theorem 1.1(i), with the four earlier-section inputs explicit. -/
theorem main_thm_1_1_i_of_inputs (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n := by
  obtain ⟨ε,e,b⟩ := envelope T L S R hα₀ (le_refl 0) (q := 3) (by norm_num;linarith)
  exact ⟨ε,e,fun n F h d => b n F ⟨h,d,.inl rfl⟩⟩

/-- Theorem 1.1(ii), with the same inputs and a bounded degree spread. -/
theorem main_thm_1_1_ii_of_inputs (α C : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 200) (hC : 0 ≤ C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        (maxDeg F : ℝ) - minDeg F ≤ C →
          |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n := by
  obtain ⟨ε,e,b⟩ := envelope T L S R hα₀ hC (q := 2) (by norm_num;linarith)
  exact ⟨ε,e,fun n F h d c => b n F ⟨h,d,.inr ⟨rfl,c⟩⟩⟩

/-- info: 'PalomarTdHost.main_thm_1_1_i_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_thm_1_1_i_of_inputs
/-- info: 'PalomarTdHost.main_thm_1_1_ii_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms main_thm_1_1_ii_of_inputs
end PalomarTdHost
end
end
