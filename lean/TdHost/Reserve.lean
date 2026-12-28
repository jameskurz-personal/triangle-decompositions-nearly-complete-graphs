module

public import TdHost.Reserve.Scale
public import TdHost.Reserve.Fixed

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Filter Topology Real Return

lemma tolerance {ε δ : ℝ} (hd : δ < ε) :
    ∀ᶠ k : ℕ in atTop,
      660/(k:ℝ) < 1 ∧
      1-ε ≤ (1-δ)*exp (-err k)*exp (-err k)*(1-660/(k:ℝ)) ∧
      (1+δ)*exp (err k)*exp (err k) ≤ (1-660/(k:ℝ))*(1+ε) := by
  have h : Tendsto (fun k : ℕ => 660/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := (((tendsto_const_nhds (x := 1-δ)).mul err_limit.neg.rexp).mul
    err_limit.neg.rexp).mul ((tendsto_const_nhds (x := (1:ℝ))).sub h)
  have b := (((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const (1+ε)).sub
    (((tendsto_const_nhds (x := 1+δ)).mul err_limit.rexp).mul err_limit.rexp)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    a.eventually (lt_mem_nhds (show 1-ε < _ by simp; linarith)),
    b.eventually (lt_mem_nhds (show 0 < _ by simp; linarith))] with k x y z
  exact ⟨x,le_of_lt y,le_of_sub_nonneg (le_of_lt z)⟩

/-- Proposition 9.1. Uniform relative error after clearing the falling factorial.
The estimate is meaningful even when either side is zero. -/
theorem proposition_9_1 (S : AllTestsSwitchInput) {κ c : ℝ} (hκ : 0 < κ)
    (hu : κ < 1/100) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Scale κ c n k → ∀ F : SimpleGraph (Fin n),
      PalomarTdHost.IsDivisible F → maxForbDeg F ≤ k →
        |scaled F k - reserveSum F k| ≤ ε * reserveSum F k := by
  let δ := min (ε/2) (1/2)
  have dp : 0 < δ := by unfold δ; positivity
  have ds : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have du : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨m,h⟩ := step3_sum S hκ hu (by positivity : 0 < 2*c) dp
  obtain ⟨p,g⟩ := eventually_atTop.1 (tolerance ds)
  filter_upwards [room hκ hu hc (max 660 (max m p))] with n a
  intro k s F hd hm
  obtain ⟨j,l,r,z⟩ := a k s
  obtain ⟨u,v,w⟩ := costs (by omega : 660 ≤ k) (le_trans r (Nat.sub_le _ _))
  obtain ⟨o,b,d⟩ := g k (by omega)
  have ht := h (F := F) (by omega) (reduce_scale hκ hu hc s (Nat.sub_le _ _) z) hd hm
  obtain ⟨L,U⟩ := compare hd hm (by omega) r u (by linarith) dp du ht
  have q : 0 ≤ reserveSum F k := by
    apply le_trans _ (small_bounds hd hm (by omega) r).1
    exact mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => mul_nonneg (wp _ _ _).le (by positivity))
  rw [abs_le]
  constructor
  · have e : 1-ε ≤ (1-δ)*exp (-err k)*exp (-err k)*(1-660*(k:ℝ)^4/n) := by
      refine b.trans (mul_le_mul_of_nonneg_left (by linarith) ?_)
      have := sub_nonneg.mpr du
      positivity
    linarith only [L,mul_le_mul_of_nonneg_right e q]
  have e : (1+δ)*exp (err k)*exp (err k) ≤ (1-495*(k:ℝ)^4/n)*(1+ε) :=
    d.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-495*(k:ℝ)^4/n)
  linarith only [U,mul_le_mul_of_nonneg_right e q]

/-- info: 'TdHost.Reserve.proposition_9_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proposition_9_1

end TdHost.Reserve
end
end
