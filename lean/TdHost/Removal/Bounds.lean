module

public import TdHost.Removal.Log
public import TdHost.Removal.Identities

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

open Real (exp log)
variable {κ a D K X E : ℝ}

theorem Ratios.log_bound (r : Ratios a E G d i j) (hz : 0 < Zcount a G (bump d i j)) :
    |log (((Zcount a (G ⊔ one i j) d:ℝ) / Zcount a G (bump d i j)) /
        (Step.mk G (bump d i j) i j).lead) - pairCoeff G i j / N| ≤ E := by
  have hm := lead_pos G d i j
  have ht : (0:ℝ) < Zcount a G (bump d i j) := Nat.cast_pos.mpr hz
  obtain ⟨x,hx,eq⟩ := r.count
  rw [eq,mul_assoc,mul_div_cancel_left₀ _ ht.ne',mul_div_cancel_left₀ _ hm.ne',
    Real.log_exp,add_sub_cancel_left]
  exact hx

lemma ScaleAt.leading_bounds (s : ScaleAt N κ a K D X) (h : Box K X d)
    (i j : Fin N) :
    K/(8*N) ≤ (d i:ℝ)*d j/degSum d ∧ (d i:ℝ)*d j/degSum d ≤ 8*K/N := by
  have hn := s.pos
  have hk : 0 < K := by linarith [s.big]
  obtain ⟨l,u,_⟩ := h.mean_bounds hn
  rw [meanDeg,Fintype.card_fin,le_div_iff₀ hn] at l
  rw [meanDeg,Fintype.card_fin,div_le_iff₀ hn] at u
  have hd : 0 < degSum d := lt_of_lt_of_le (by positivity) l
  constructor
  · calc _ = (K/2)*(K/2)/(2*K*N) := by field_simp; norm_num
         _ ≤ _ := by gcongr <;> apply h.lo
  · calc _ ≤ 2*K*(2*K)/(K/2*N) := by gcongr <;> apply h.hi
         _ = _ := by field_simp; norm_num

/-- Uniform comparison of the free probability with k/N. -/
theorem Ratios.prob_bounds (s : ScaleAt N κ a K D X) (g : (maxForbDeg G:ℝ) ≤ D)
    (h : Box K X (bump d i j)) (r : Ratios a (radius κ K D X N) G d i j) :
    K/(8*N)*exp (-1/2) ≤ freeProb a G (bump d i j) i j ∧
      freeProb a G (bump d i j) i j ≤ 8*K/N*exp (1/2) := by
  obtain ⟨x,hx,eq⟩ := r.prob
  have hn := s.pos
  have hk : 0 < K := by linarith [s.big]
  have hc : |pairCoeff G i j/N| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    linarith [coeff_bound s.deg g i j,s.n,s.cap]
  have hh : |pairCoeff G i j/N+x| ≤ 1/2 :=
    (abs_add_le _ _).trans (by linarith [hx.trans s.err_bounds.2.2])
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  obtain ⟨h1,h2⟩ := s.leading_bounds h i j
  rw [eq,Step.lead]
  exact ⟨mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    ((by positivity : 0 ≤ K/(8*N)).trans h1),
    mul_le_mul h2 (Real.exp_le_exp.mpr hu) (Real.exp_pos _).le (by positivity)⟩

end TdHost.Removal
end
end
