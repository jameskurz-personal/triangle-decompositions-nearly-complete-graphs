module

public import TdHost.Removal.Exact

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open StsV4.Host (one one_adj bump nbh mem_nbh)
open StsV4.Local (meanDeg degSum)
open LocalLaw (edges common pairCoeff freeProb)
variable {N k : ℕ} {G F : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N}

variable {l : List (Step N)}

def Step.before (s : Step N) := s.G ⊔ one s.i s.j

lemma common_add (h : i ≠ j) (G : SimpleGraph (Fin N)) :
    common (G ⊔ one i j) i j = common G i j := by
  unfold LocalLaw.common
  congr 1
  ext w
  simp only [mem_inter,StsV4.Pinning.mem_nb,LocalLaw.mem_edges,SimpleGraph.sup_adj,
    one_adj h,Sym2.eq_iff]
  by_cases a : w = i
  · subst w; simp [h]
  by_cases b : w = j
  · subst w; simp [a]
  simp [a,b]

theorem Run.triangles (r : Run G d l) :
    (l.map fun s => common s.before s.i s.j).sum = t3 G := by
  induction r with
  | nil => simp [zeroT]
  | cons h e _ ih =>
    rw [List.map_cons,List.sum_cons,ih,tri_add h e]
    exact (congrArg (· + _) (common_add h _)).trans (add_comm _ _)

/-- The post-removal totals at the one-based step t+1. -/
theorem Run.totals (r : Run G d l) {t : ℕ} {s : Step N} (ht : l[t]? = some s) :
    (∑ v, s.d v) = (∑ v, d v) + 2*(t+1) ∧ M s.G + (t+1) = M G ∧
      delta s.G s.d = delta G d ∧ s.i ≠ s.j ∧ ¬s.G.Adj s.i s.j := by
  induction r generalizing t with
  | nil => simp at ht
  | @cons G d i j l h e _ ih =>
    rw [count_add h e,preserve h e]
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ht
      subst s
      exact ⟨sum_bump d h,rfl,rfl,h,e⟩
    | succ t =>
      rw [List.getElem?_cons_succ] at ht
      obtain ⟨hd,hm,hx⟩ := ih ht
      rw [sum_bump d h] at hd
      exact ⟨by omega,by omega,hx⟩

lemma lead_pos (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) (i j : Fin N) :
    0 < (Step.mk G (bump d i j) i j).lead := by
  have hi : (0:ℝ) < bump d i j i := by simp [bump]; positivity
  have hj : (0:ℝ) < bump d i j j := by simp [bump]; positivity
  have hs : 0 < degSum (bump d i j) :=
    hi.trans_le (single_le_sum (f := fun v => (bump d i j v : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_univ i))
  exact div_pos (mul_pos hi hj) hs

theorem Run.log_product (r : Run G d l) :
    (l.map fun s => Real.log s.lead).sum = Real.log (main G d) := by
  induction r with
  | nil d =>
    have h : main (⊥ : SimpleGraph (Fin N)) d = 1 := (Run.nil d).product.symm
    simp [h]
  | @cons G d i j l h e _ ih =>
    have hn : main G (bump d i j) ≠ 0 := by
      unfold main
      have hf : ∀ n : ℕ, (0:ℝ) < n.factorial := fun n => Nat.cast_pos.mpr (Nat.factorial_pos n)
      exact (mul_pos (prod_pos fun _ _ => div_pos (hf _) (hf _))
        (div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
          (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))).ne'
    rw [List.map_cons,List.sum_cons,ih,main_add h e,Real.log_mul (lead_pos G d i j).ne' hn]

end TdHost.Removal
end
end
