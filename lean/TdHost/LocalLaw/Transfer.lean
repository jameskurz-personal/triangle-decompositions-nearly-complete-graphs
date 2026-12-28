module

public import TdHost.LocalLaw.Increments

/-!
# Transferring the empty-host marginal estimates

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


/-- Error in the correction after multiplying the marginal by N². -/
def remainder (F : SimpleGraph V) (A D : Finset V) (q p cost : V → ℝ) (H : ℝ) :=
  (∑ v ∈ A, q v * (H + D.card + TdHost.forbDeg F v - meanForbDeg F - cost v)) -
  Fintype.card V * H - ∑ v ∈ D, q v * (Fintype.card V + p v)

def loss (K : ℝ) := K*K + 4*K + K*K + K*(K*K+4*K) + 2*K + 2*K*(K*K)

lemma sum_bound {U : Finset V} {g : V → ℝ} {C : ℝ} (h : ∀ v ∈ U, |g v| ≤ C) :
    |∑ v ∈ U, g v| ≤ U.card * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum h

set_option maxHeartbeats 800000 in
theorem remainder_le {A D : Finset V} {q p cost : V → ℝ} {H K X : ℝ}
    (hh : 1 ≤ meanDeg d) (hK : 1 ≤ K) (hx : 0 ≤ X)
    (hf : (maxForbDeg F : ℝ) ≤ K * meanDeg d)
    (ha : ((Aᶜ).card : ℝ) ≤ K * meanDeg d) (hd : (D.card : ℝ) ≤ 2 * maxForbDeg F)
    (hH : |H| ≤ K * meanDeg d) (hp : ∀ v ∈ D, |p v| ≤ K * meanDeg d)
    (hq : ∀ v, |q v| ≤ K) (hdev : ∀ v, |q v - 1| ≤ K * X / meanDeg d)
    (hsum : |∑ v, q v - Fintype.card V| ≤ K)
    (hcost : ∑ v, |cost v| ≤ K * meanDeg d ^ 2) :
    |remainder F A D q p cost H| ≤ loss K * ((Fintype.card V : ℝ)^2 * epsStar F d X) := by
  set N := (Fintype.card V : ℝ)
  set h := meanDeg d
  set Δ := (maxForbDeg F : ℝ)
  have hN : 0 < N := card_pos_of hh
  have hh0 : 0 < h := by linarith
  have hk : 0 < K := by linarith
  have hz : 0 ≤ Δ := by positivity
  let L : V → ℝ := fun v => D.card + (TdHost.forbDeg F v : ℝ) - meanForbDeg F
  have hl : ∀ v, |L v| ≤ 4*Δ := by
    intro v
    have h1 : (TdHost.forbDeg F v : ℝ) ≤ Δ := Nat.cast_le.2 (forbDeg_le_max F v)
    have h2 := meanForbDeg_le_max F
    have h3 := meanForbDeg_nonneg F
    have h4 : (0 : ℝ) ≤ D.card := by positivity
    have h5 : (0 : ℝ) ≤ TdHost.forbDeg F v := by positivity
    dsimp [L]; rw [abs_le]; constructor <;> linarith
  have hL : ∑ v, L v = D.card * N := by
    simp only [L,meanForbDeg,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change N * D.card + _ - N * (_ / N) = _
    field_simp
    ring
  have eq : remainder F A D q p cost H =
      ((∑ v, q v) - N) * H +
      (∑ v ∈ A, (q v - 1) * L v) - (∑ v ∈ A, q v * cost v) -
      (∑ v ∈ Aᶜ, (q v * H + L v)) -
      (∑ v ∈ D, (q v - 1) * N) - ∑ v ∈ D, q v * p v := by
    have e1 : ∀ v, q v * (H + D.card + TdHost.forbDeg F v - meanForbDeg F - cost v) =
        q v * H + L v + (q v - 1) * L v - q v * cost v := by intro v; dsimp [L]; ring
    have e2 : ∀ v, q v * (Fintype.card V + p v) = N + (q v - 1) * N + q v * p v := by
      intro v; dsimp [N]; ring
    have e3 := sum_add_sum_compl A (fun v => q v * H + L v)
    rw [sum_add_distrib (s := univ),← sum_mul,hL] at e3
    unfold remainder
    simp_rw [e1,e2]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib (s := D),sum_add_distrib (s := D),
      sum_const,nsmul_eq_mul]
    linarith
  have b1 : |((∑ v, q v) - N) * H| ≤ K * (K * h) := by rw [abs_mul]; gcongr
  have b2 : |∑ v ∈ A, (q v - 1) * L v| ≤ N * (K * X / h * (4*Δ)) := by
    refine (sum_bound (C := K * X / h * (4*Δ)) fun v _ => ?_).trans ?_
    · rw [abs_mul]; exact mul_le_mul (hdev v) (hl v) (abs_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ A)) (by positivity)
  have b3 : |∑ v ∈ A, q v * cost v| ≤ K * (K * h^2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v ∈ A, K * |cost v| := by
          apply sum_le_sum
          intro v _
          rw [abs_mul]; gcongr; exact hq v
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => abs_nonneg _).trans hcost) hk.le
  have b4 : |∑ v ∈ Aᶜ, (q v * H + L v)| ≤ K*h*(K*(K*h)+4*(K*h)) := by
    refine (sum_bound (C := K*(K*h)+4*(K*h)) fun v _ => ?_).trans
      (mul_le_mul_of_nonneg_right ha (by positivity))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add (mul_le_mul (hq v) hH (abs_nonneg _) hk.le)
      ((hl v).trans (by gcongr))
  have b5 : |∑ v ∈ D, (q v - 1) * N| ≤ 2*Δ*(K*X/h*N) := by
    refine (sum_bound (C := K*X/h*N) fun v _ => ?_).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
    rw [abs_mul,abs_of_pos hN]; gcongr; exact hdev v
  have b6 : |∑ v ∈ D, q v * p v| ≤ 2*(K*h)*(K*(K*h)) := by
    refine (sum_bound (C := K*(K*h)) fun v hv => ?_).trans
      (mul_le_mul_of_nonneg_right (hd.trans (by gcongr)) (by positivity))
    rw [abs_mul]; exact mul_le_mul (hq v) (hp v hv) (abs_nonneg _) hk.le
  have eid : N^2 * epsStar F d X = N * X * Δ / h + h^2 := by
    change N^2 * (X * Δ / (h*N) + (h/N)^2) = _
    field_simp
  rw [eq,eid]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)) b5)) b6).trans ?_)
  have he : K * (K * h) ≤ K * (K * h^2) := by
    gcongr; exact le_self_pow₀ hh (by norm_num)
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add he le_rfl)
    le_rfl) le_rfl) le_rfl) le_rfl) ?_
  unfold loss
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma M_eq_bot (d : V → ℕ) (hs : Compatible F S) :
    mainTerm F d S = mainTerm ⊥ d S := by
  rw [mainTerm_of_compatible hs,mainTerm_of_compatible (compatible_bot hs)]

lemma Mhat_sub (d : V → ℕ) (hs : Compatible F S) :
    Mhat F d S - hatMainTerm d S = mainTerm F d S * correction F S / Fintype.card V := by
  rw [Mhat,hatMainTerm,rawPsi,M_eq_bot d hs]; ring

def drift (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) (U : Finset V)
    (add : V → Prescription V) (y : ℝ) :=
  (∑ v ∈ U, (Mhat F d (add v) - hatMainTerm d (add v))) - y * (Mhat F d S - hatMainTerm d S)

theorem drift_eq {U D : Finset V} {add : V → Prescription V} {q cost : V → ℝ} {y : ℝ}
    (hh : 1 ≤ meanDeg d) (hs : Compatible F S) (hsub : D ⊆ U)
    (hok : ∀ v ∈ U \ D, Compatible F (add v))
    (hbad : ∀ v ∈ D, ¬Compatible F (add v))
    (hM : ∀ v ∈ U, mainTerm ⊥ d (add v) = mainTerm F d S * y * q v / Fintype.card V)
    (hc : ∀ v ∈ U \ D, correction F (add v) = correction F S + D.card +
      TdHost.forbDeg F v - meanForbDeg F - cost v) :
    drift F d S U add y = mainTerm F d S * y / (Fintype.card V : ℝ)^2 *
      remainder F (U \ D) D q (fun v => psi d (add v)) cost (correction F S) := by
  have hN := card_pos_of hh
  set N := (Fintype.card V : ℝ)
  set z := mainTerm F d S * y / N^2
  have h1 : ∀ v ∈ U \ D, Mhat F d (add v) - hatMainTerm d (add v) =
      z * (q v * (correction F S + D.card + TdHost.forbDeg F v - meanForbDeg F - cost v)) := by
    intro v hv
    rw [Mhat_sub d (hok v hv),M_eq_bot d (hok v hv),hM v (mem_sdiff.1 hv).1,hc v hv]
    unfold z N; ring
  have h2 : ∀ v ∈ D, Mhat F d (add v) - hatMainTerm d (add v) =
      -(z * (q v * (N + psi d (add v)))) := by
    intro v hv
    rw [Mhat_zero (hbad v hv),hatMainTerm,hM v (hsub hv)]
    unfold z N; unfold N at hN; field_simp; ring
  rw [drift,← sum_sdiff hsub,sum_congr rfl h1,sum_congr rfl h2,← mul_sum,
    sum_neg_distrib,← mul_sum,Mhat_sub d hs,remainder]
  unfold z N; unfold N at hN; field_simp; ring

end TdHost.LocalLaw
end
end
