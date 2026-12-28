module

public import TdHost.Removal.Cases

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
variable {κ a c C w X ε : ℝ} {ω : ℕ → ℝ} {l : List (Step N)}

lemma growth_bounds (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (ha : 0 < a)
    (C : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k →
      64 ≤ (k:ℝ) ∧ (C+4)^2 ≤ k ∧ (N:ℝ)^(κ/2) ≤ k/2 ∧ 2*(k:ℝ) ≤ (N:ℝ)^(1/3-1/6:ℝ) ∧
      1 ≤ Real.log N ∧ 20*(k:ℝ) ≤ N ∧ 16 ≤ a*√((k:ℝ)/4) ∧ (k:ℝ)^3/N ≤ ε := by
  have grow : ∀ p : ℝ, 0 < p → Tendsto (fun N : ℕ => (N:ℝ)^p) atTop atTop :=
    fun p hp => (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  let T := 64 + (C+4)^2 + 4*(16/a)^2
  obtain ⟨n,H⟩ := Pinning.large (half_pos hk) (by norm_num : (0:ℝ) < 1/6) (20+1/ε) 0
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1,
    (grow κ hk).eventually_ge_atTop (c*T),(grow (κ/2) (half_pos hk)).eventually_ge_atTop (2*c),
    (grow (1/3-1/6-κ) (by linarith)).eventually_ge_atTop (2*c)] with N hn hN hT h1 h2
  intro k h
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have h3 := (div_le_iff₀ hc).mp h.1
  have h4 : T ≤ k := le_of_mul_le_mul_left (hT.trans (by rwa [mul_comm] : (N:ℝ)^κ ≤ c*k)) hc
  unfold T at h4
  have h5 : 64 ≤ (k:ℝ) := by nlinarith [sq_nonneg (16/a),sq_nonneg (C+4)]
  have hl : (N:ℝ)^(κ/2) ≤ k/2 := by
    have u := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le (κ/2))
    rw [← Real.rpow_add hn0,add_halves] at u
    apply le_of_mul_le_mul_right _ hc
    linarith
  have hh : 2*(k:ℝ) ≤ (N:ℝ)^(1/3-1/6:ℝ) := by
    have u := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn0.le κ)
    rw [← Real.rpow_add hn0,sub_add_cancel] at u
    linarith [h.2]
  obtain ⟨hlog,_,hpow⟩ := H N hn k (by linarith) (by linarith)
  rw [pow_zero,mul_one,add_mul] at hpow
  have h6 : (k:ℝ) ≤ (k:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ k by linarith) (show 1 ≤ 3 by decide)
  have hp : 0 ≤ 1/ε * (k:ℝ)^3 := by positivity
  refine ⟨h5,by nlinarith [sq_nonneg (16/a)],hl,hh,by linarith [show 0 < 1/ε by positivity],
    by linarith,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ ha]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (C+4)])
  · rw [div_le_iff₀ hn0,mul_comm,← div_le_iff₀ he,div_eq_inv_mul,← one_div]
    linarith

theorem uniform_plan (hk : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → Cases C (ω N) k G →
      ∃ X l, Plan k G d C (ω N) X l ∧ ScaleAt N (κ/2) a k (DeltaPlus G) X ∧
        loss (κ/2) k (DeltaPlus G) X N ≤ ε := by
  let B := budget (κ/2)
  have hb : 1 ≤ B := budget_ge _
  let t := min ε (1/4) / (2*(B+1))
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [growth_bounds hk hu hc ha C ht,hw.eventually_ge_atTop 1,
    hw.eventually_ge_atTop (coeffC C/t)] with N H h1 h2
  intro k hg G d hd e
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10⟩ := H k hg
  obtain ⟨X,l,P⟩ := plan hd h3 hC h4 h1 e
  have hw0 : 0 < ω N := by linarith
  have h11 : coeffC C / ω N ≤ t := by
    rw [div_le_iff₀ hw0,mul_comm]; exact (div_le_iff₀ ht).mp h2
  have h12 : cost k (DeltaPlus G) X N ≤ 2*t := P.cost_le.trans (by linarith)
  have h13 : loss (κ/2) k (DeltaPlus G) X N ≤ min ε (1/4) := by
    unfold loss
    refine (mul_le_mul_of_nonneg_left h12 (show 0 ≤ B+1 by linarith)).trans ?_
    change (B+1)*(2*t) ≤ _
    unfold t; field_simp; exact le_rfl
  have h14 : 0 ≤ cost k (DeltaPlus G) X N := by have := P.one; unfold cost; positivity
  refine ⟨X,l,P,⟨h3,h5,h6,h7,h8,h9,by exact_mod_cast one_le_DeltaPlus G,P.cap,P.one,P.sq,?_⟩,
    h13.trans (min_le_left _ _)⟩
  unfold loss at h13
  linarith [min_le_right ε (1/4)]

lemma pin_window (s : ScaleAt N (κ/2) a k (DeltaPlus G) X) (p : Plan k G d C w X l)
    (hp : ∀ v, delta G d v % 2 = (N-1)%2) (h6 : 6 ∣ N*(N-1) - ∑ v, delta G d v) :
    Pinning.Window (κ/2) (1/6) 10 (∑ v, delta G d v) (delta G d) := by
  have w := s.window p.last (G := ⊥) (by simp)
  have u := (p.last.mean_bounds s.pos).2.1.trans s.high
  have hm : meanDeg (delta G d) = ((∑ v, delta G d v:ℕ):ℝ)/N := by
    rw [meanDeg,degSum,← Nat.cast_sum,Fintype.card_fin]
  refine ⟨rfl,hp,h6,?_,?_,?_⟩
  · rw [← hm]; simpa only [Fintype.card_fin] using w.lo
  · rwa [← hm]
  · intro v; rw [← hm]; simpa only [Fintype.card_fin] using (w.dev v).trans w.cap

end TdHost.Removal
end
end
