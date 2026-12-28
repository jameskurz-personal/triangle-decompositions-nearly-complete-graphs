module

public import TdHost.Evaluation.Choice

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Filter Topology Real Reserve

variable {n k q : ℕ} {α κ C : ℝ} {F : SimpleGraph (Fin n)}

def predicted (F : SimpleGraph (Fin n)) := PalomarTdHost.calA F * exp (-(PalomarTdHost.t3 F:ℝ)/n)

lemma predicted_pos (F : SimpleGraph (Fin n)) : 0 < predicted F := by
  unfold predicted
  rw [← target_exp]
  exact exp_pos _

lemma predicted_eq (x : Data) : predicted x.F = exp x.goal := by
  rw [predicted,← target_exp]
  simp only [t3_eq,vdeg_eq,Data.goal,Data.a,Data.m,Data.t]

lemma add_patterns {δ : ℝ} (b : ∀ p : Pattern F k,
    |summand p*((n-k:ℕ):ℝ)^k.choose 2 / predicted F - 1| ≤ δ) :
    |reserveSum F k*((n-k:ℕ):ℝ)^k.choose 2 / predicted F - Fintype.card (Pattern F k)| ≤
      δ*Fintype.card (Pattern F k) := by
  have h := sum_le_sum (s := univ) fun p _ => b p
  have l := (abs_sum_le_sum_abs ..).trans h
  rwa [sum_sub_distrib,← sum_div,← sum_mul,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,mul_comm _ δ] at l

lemma combine {d p t s A X δ ε : ℝ} (hd : 0 < d) (hp : 0 < p) (ha : 0 < A)
    (h : 0 ≤ δ) (hu : δ ≤ 1) (he : 4*δ ≤ ε)
    (r : |d*t-s| ≤ δ*s) (b : |s*p/A-X| ≤ δ*X)
    (a : (1-δ)^2*(d*p) ≤ X) (c : X ≤ d*p) :
    |t/A-1| ≤ ε := by
  have j : 0 ≤ 1-δ := sub_nonneg.mpr hu
  have q : 0 < d*p := mul_pos hd hp
  have L : (1-δ)*s ≤ d*t := by linarith only [(abs_le.mp r).1]
  have U : d*t ≤ (1+δ)*s := by linarith only [(abs_le.mp r).2]
  have B : (1-δ)*X ≤ s*p/A := by linarith only [(abs_le.mp b).1]
  have D : s*p/A ≤ (1+δ)*X := by linarith only [(abs_le.mp b).2]
  have lo : 1-ε ≤ (1-δ)^4 := by
    have v := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -δ) 4
    norm_num at v
    rw [sub_eq_add_neg 1 δ]
    linarith
  have hi : (1+δ)^2 ≤ 1+ε := by nlinarith
  rw [abs_le]
  constructor
  · suffices (1-ε)*(d*p) ≤ t/A*(d*p) by linarith only [(mul_le_mul_iff_left₀ q).mp this]
    calc
      _ ≤ (1-δ)^4*(d*p) := mul_le_mul_of_nonneg_right lo q.le
      _ = (1-δ)*((1-δ)*((1-δ)^2*(d*p))) := by ring
      _ ≤ (1-δ)*((1-δ)*X) := by gcongr
      _ ≤ (1-δ)*(s*p/A) := by gcongr
      _ = (1-δ)*s*p/A := by ring
      _ ≤ d*t*p/A := by gcongr
      _ = _ := by ring
  suffices t/A*(d*p) ≤ (1+ε)*(d*p) by linarith only [(mul_le_mul_iff_left₀ q).mp this]
  calc
    _ = d*t*p/A := by ring
    _ ≤ (1+δ)*s*p/A := by gcongr
    _ = (1+δ)*(s*p/A) := by ring
    _ ≤ (1+δ)*((1+δ)*X) := by gcongr
    _ ≤ (1+δ)*((1+δ)*(d*p)) := by gcongr
    _ = (1+δ)^2*(d*p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi q.le

def discrepancy (F : SimpleGraph (Fin n)) := |(PalomarTdHost.tdCount (PalomarTdHost.forbComplement F):ℝ)/predicted F-1|

theorem eventual (T : Pinning.EmptyTestsInput) (L : Pinning.EmptyLocalLawInput)
    (S : AllTestsSwitchInput) (R : RemovalInput) (ha : 0 ≤ α) (hp : 0 < κ)
    (hu : κ < 1/100) (hC : 0 ≤ C) (j : α*q < κ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F : SimpleGraph (Fin n), Eligible α C q F → discrepancy F ≤ ε := by
  let δ := min (ε/4) (1/2)
  have dp : 0 < δ := by unfold δ; positivity
  have ds : 4*δ ≤ ε := by linarith [show δ ≤ ε/4 from min_le_left _ _]
  have du : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨B,g⟩ := Data.threshold T L R hp hu (by linarith : 0 ≤ C+1) (omega_limit j) dp
  obtain ⟨m,b⟩ := exists_nat_gt (660/δ)
  filter_upwards [room hp hu (by norm_num : (0:ℝ) < 2) (max 660 (max B m)),
    proposition_9_1 S hp hu (by norm_num : (0:ℝ) < 2) dp,eventually_ge_atTop 1] with n h r hn
  intro F a
  let k := length κ n
  have sc := length_scale hn hp
  obtain ⟨w,_,v,z⟩ := h k sc
  have big : 660 ≤ k := by omega
  have size : k^100 ≤ n-k := by omega
  have hm : maxForbDeg F ≤ k := sparse a ha hn j
  have f (p : Pattern F k) : |summand p*((n-k:ℕ):ℝ)^k.choose 2 / predicted F - 1| ≤ δ := by
    let x : Data := ⟨n,k,F,p,a.1,big,size,hm⟩
    have u := g x (by change B ≤ k; omega) (x.conditions a ha j hp hu rfl)
    rw [Data.ratio,← predicted_eq,x.sub] at u
    exact u
  have v' : k^100 ≤ n := by omega
  obtain ⟨l,u⟩ := pattern_count hm big v'
  have y : k ≤ n-k := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans size
  have d : 0 < (n.descFactorial k:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k ≤ n)
  have i : 0 < n-k := by omega
  unfold discrepancy
  refine combine d (by positivity) (predicted_pos F) dp.le du ds (r k sc F a.1 hm) (add_patterns f) ?_ u
  have t : 660/(k:ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ dp).mp (b.le.trans (by exact_mod_cast (show m ≤ k by omega)))
  have o : 3*(k:ℝ)^4/n ≤ δ :=
    (show 3*(k:ℝ)^4/n ≤ 660*(k:ℝ)^4/n by gcongr;norm_num).trans ((costs big v').2.1.trans t)
  apply le_trans _ l
  unfold population
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr du)
    (sub_le_sub_left o _) 2) (by positivity)

#print axioms eventual

end TdHost.Evaluation
end
end
