module

public import TdHost.Removal.Uniform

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

open Filter Topology
open Real (exp)
variable {κ a c C ε : ℝ} {ω : ℕ → ℝ}

lemma factor_pos (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) : 0 < factor G d := by
  unfold factor main
  have hf : ∀ n : ℕ, (0:ℝ) < n.factorial := fun n => Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hp : 0 < ∏ v, ((delta G d v).factorial : ℝ) / (d v).factorial :=
    prod_pos fun _ _ => div_pos (hf _) (hf _)
  exact mul_pos (mul_pos hp (div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))) (Real.exp_pos _)

lemma relative (he : 0 < ε) : ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, |x| ≤ t → |exp x-1| ≤ ε := by
  obtain ⟨u,hu,h⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0)) ε he
  refine ⟨u/2,by positivity,fun x hx => ?_⟩
  simp only [Real.dist_eq,sub_zero,Real.exp_zero] at h
  exact (h (by linarith : |x| < u)).le

/-- Simultaneously control every intermediate count. No exceptional-set
condition on the initial list is needed here. -/
theorem tested_log (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      Cases C (ω N) k G →
      0 < Zcount a ⊥ (delta G d) ∧
      ∃ X l, Plan k G d C (ω N) X l ∧ ScaleAt N (κ/2) a k (DeltaPlus G) X ∧
        Accum a (radius (κ/2) k (DeltaPlus G) X N) G d l ∧ loss (κ/2) k (DeltaPlus G) X N ≤ ε := by
  obtain ⟨n,H⟩ := run_bound (half_pos hk) ha
  obtain ⟨m,T⟩ := empty_positive (half_pos hk) (by norm_num : (0:ℝ) < 1/6)
    (by norm_num : (1:ℝ) ≤ 10) ha
  filter_upwards [uniform_plan hk hu hc hC ha hw he,eventually_ge_atTop n,eventually_ge_atTop m]
    with N U hn hm
  intro k hg G d hd hp h6 e
  obtain ⟨X,l,p,s,hl⟩ := U k hg G d hd e
  have hz := (T N hm _ _ (pin_window s p hp h6)).2
  exact ⟨hz,X,l,p,s,H hn s p.run p.steps hz,hl⟩

theorem proposition_8_1_Z (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      Cases C (ω N) k G →
      0 < Zcount a G d ∧ 0 < Zcount a ⊥ (delta G d) ∧
      ∃ θ : ℝ, |θ| ≤ ε ∧ (Zcount a G d:ℝ) =
        (1+θ) * Zcount a ⊥ (delta G d) * factor G d := by
  obtain ⟨t,ht,h⟩ := relative he
  apply eventually_atTop.mp
  filter_upwards [tested_log hk hu hc hC ha hw ht] with N H
  intro k hg G d hd hp h6 e
  obtain ⟨hz,X,l,p,s,u,hl⟩ := H k hg G d hd hp h6 e
  obtain ⟨x,hx,eq⟩ := u.formula p.run s
  exact ⟨u.pos,hz,exp x-1,h x (hx.trans hl),by rw [add_sub_cancel]; exact eq⟩

theorem tested_ratio (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      Cases C (ω N) k G →
      |(Zcount a G d:ℝ) / Zcount a ⊥ (delta G d) / factor G d - 1| ≤ ε := by
  obtain ⟨n,H⟩ := proposition_8_1_Z hk hu hc hC ha hw he
  filter_upwards [eventually_ge_atTop n] with N hn
  intro k hg G d hd hp h6 e
  obtain ⟨_,hz,t,ht,eq⟩ := H N hn k hg G d hd hp h6 e
  have hn' : (0:ℝ) < Zcount a ⊥ (delta G d) := Nat.cast_pos.mpr hz
  have hf := factor_pos G d
  rw [eq,show (1+t) * Zcount a ⊥ (delta G d) * factor G d /
    Zcount a ⊥ (delta G d) / factor G d - 1 = t by field_simp; ring]
  exact ht

theorem positivity (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (hw : Tendsto ω atTop atTop) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      Cases C (ω N) k G →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty := by
  obtain ⟨n,H⟩ := proposition_8_1_Z hk hu hc hC one_pos hw one_pos
  filter_upwards [eventually_ge_atTop n] with N hn
  intro k hg G d hd hp h6 e
  obtain ⟨hz,ht,_⟩ := H N hn k hg G d hd hp h6 e
  exact ⟨card_pos.mp (hz.trans_le (Zcount_le _ _ _)),card_pos.mp (ht.trans_le (Zcount_le _ _ _))⟩

end TdHost.Removal
end
end
