module

public import TdHost.Tests.RowCompare

/-!
# The strong tests for packings with a prescribed degree list

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The second part of the proof of Lemma 3.3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete
Graphs*, on the points `Fin N`.

* `mgf_le`: a bound for the tilted means gives a bound for the exponential moments.
* `rect_bad`: one rectangle, with the parameter `t = (|T| log N / (h |S|))^{1/2}`.
* `row_bad`: the intersection of two rows. The neighbourhood of `x` does not change under the flips of the paths that do
  not end at `x`, so it can be used as the set `T` in `row_compare`.
* `strong_fin`: the union bound.
-/

@[expose] public section

namespace TdEmpty

open Finset StsV4 StsV4.Host TdHost.Inputs
open scoped Classical

/-! ### Exponential moments -/

lemma mgf_le {α : Type} (O : Finset α) (Y : α → ℝ) {b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∑ P ∈ O, Real.exp (t * Y P) * Y P ≤ (b + c * t) * ∑ P ∈ O, Real.exp (t * Y P))
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ P ∈ O, Real.exp (t * Y P) ≤ O.card * Real.exp (b * t + c * t ^ 2 / 2) := by
  set F : ℝ → ℝ := fun t => (∑ P ∈ O, Real.exp (t * Y P)) * Real.exp (-(b * t + c * t ^ 2 / 2)) with hF
  have hd : ∀ t, HasDerivAt F ((∑ P ∈ O, Real.exp (t * Y P) * Y P - (b + c * t) * ∑ P ∈ O, Real.exp (t * Y P)) *
      Real.exp (-(b * t + c * t ^ 2 / 2))) t := by
    intro t
    have a1 : HasDerivAt (fun t => ∑ P ∈ O, Real.exp (t * Y P)) (∑ P ∈ O, Real.exp (t * Y P) * Y P) t := by
      refine HasDerivAt.fun_sum fun P _ => ?_
      simpa using ((hasDerivAt_id t).mul_const (Y P)).exp
    have a2 : HasDerivAt (fun t => -(b * t + c * t ^ 2 / 2)) (-(b + c * t)) t := by
      have b1 := ((hasDerivAt_id t).const_mul b).add ((((hasDerivAt_id t).pow 2).const_mul c).div_const 2)
      refine (b1.neg).congr_deriv ?_
      simp
      ring
    refine (a1.mul a2.exp).congr_deriv ?_
    ring
  have hanti : AntitoneOn F (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h t ht.1.le ht.2.le]) (Real.exp_pos _).le
  have h2 := hanti ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  have h3 : F 0 = O.card := by simp [hF]
  rw [h3] at h2
  simp only [hF] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h2
  exact h2

/-- Markov's inequality for the exponential moment. -/
lemma card_tail {α : Type} (O : Finset α) (Y : α → ℝ) {t m a : ℝ} (h0 : 0 ≤ t)
    (h : ∑ P ∈ O, Real.exp (t * Y P) ≤ O.card * Real.exp a) :
    ((O.filter fun P => m < Y P).card : ℝ) ≤ O.card * Real.exp (a - t * m) := by
  have h1 : ((O.filter fun P => m < Y P).card : ℝ) * Real.exp (t * m) ≤ ∑ P ∈ O, Real.exp (t * Y P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun P hP => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      (Real.exp_pos _).le)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hP).2.le h0)
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  exact h1.trans h

/-! ### Statistics that change by a bounded amount -/

section Stable

variable {N : ℕ} {P : Finset (Finset (Fin N))} {y z w x : Fin N}

lemma change_flip (hP : IsPacking P) (hyz : y ≠ z) (w : Fin N) :
    ∑ u, ∑ v, |lv (exchangePath P y z w) u v - lv P u v| ≤ 8 := by
  set E := (pathEnds P y z w).image (fun i => s(y, i)) ∪ (pathEnds P y z w).image (fun i => s(z, i)) with hE
  have h1 : E.card ≤ 4 := by
    have a1 : ((pathEnds P y z w).image fun i => s(y, i)).card ≤ 2 := card_image_le.trans (card_ends_le hP hyz w)
    have a2 : ((pathEnds P y z w).image fun i => s(z, i)).card ≤ 2 := card_image_le.trans (card_ends_le hP hyz w)
    exact (card_union_le _ _).trans (by omega)
  refine (change_card (E := E) fun u v huv => ?_).trans ?_
  · refine (flip_exchange hP hyz w).2.2.2.2.2 u v fun i hi => ⟨fun h => huv ?_, fun h => huv ?_⟩
    · rw [hE, h]; exact mem_union_left _ (mem_image_of_mem _ hi)
    · rw [hE, h]; exact mem_union_right _ (mem_image_of_mem _ hi)
  · have h2 : (E.card : ℝ) ≤ 4 := by exact_mod_cast h1
    linarith

lemma stable_rect (hyz : y ≠ z) (S T : Finset (Fin N)) {s : ℝ} (hs : |s| = 1) :
    FlipStable y z ∅ (fun P => s * edgesIn (leaveGraph P) S T) fun _ => T := by
  refine ⟨fun P hP w _ => ?_, fun _ _ _ _ => rfl⟩
  rw [← mul_sub, abs_mul, hs, one_mul]
  refine le_trans ?_ (change_flip hP hyz w)
  unfold edgesIn
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ u ∈ S, ∑ v, |lv (exchangePath P y z w) u v - lv P u v| := by
        refine sum_le_sum fun u _ => ?_
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _

lemma adj_iff_lv {u v : Fin N} : (leaveGraph P).Adj u v ↔ lv P u v = 1 := by
  unfold lv
  refine ⟨fun h => adj_of h, fun h => ?_⟩
  by_contra h1
  rw [adj_of_not h1] at h
  exact zero_ne_one h

/-- The intersection of the rows of `x` and `u`. -/
noncomputable def co (P : Finset (Finset (Fin N))) (x u : Fin N) : ℝ := ∑ i ∈ nbh (leaveGraph P) x, lv P u i

lemma stable_co (hyz : y ≠ z) (hx : x ≠ y ∧ x ≠ z) (u : Fin N) :
    FlipStable y z {x} (fun P => co P x u) fun P => nbh (leaveGraph P) x := by
  have hset : ∀ P, IsPacking P → ∀ w, Act P y z {x} w →
      nbh (leaveGraph (exchangePath P y z w)) x = nbh (leaveGraph P) x := by
    intro P hP w hw
    ext v
    rw [mem_nbh, mem_nbh, adj_iff_lv, adj_iff_lv,
      flip_row hP hyz w hx (Finset.disjoint_singleton_right.1 hw.2)]
  refine ⟨fun P hP w hw => ?_, hset⟩
  simp only [co]
  rw [hset P hP w hw, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (change_flip hP hyz w))
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans
    (single_le_sum (f := fun u => ∑ v, |lv (exchangePath P y z w) u v - lv P u v|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u))

lemma co_eq (P : Finset (Finset (Fin N))) (x u : Fin N) :
    co P x u = ((nbh (leaveGraph P) x ∩ nbh (leaveGraph P) u).card : ℝ) := by
  rw [inter_comm, ← sum_adj]; rfl

end Stable

/-! ### The numerical assumptions -/

/-- The size conditions: `h` is large compared with `log N`, and `h² ≤ N`. -/
structure Big (C₀ h : ℝ) (N : ℕ) : Prop where
  four_le : 4 ≤ N
  log_ge : 1 ≤ Real.log N
  h_ge : (1 + C₀ ^ 2) * Real.log N ≤ h
  h_sq : h ^ 2 ≤ N

/-- `σ = (h log N)^{1/2}`. -/
noncomputable def sig (h : ℝ) (N : ℕ) : ℝ := √(h * Real.log N)

namespace Big

variable {C₀ h : ℝ} {N : ℕ} (H : Big C₀ h N)
include H

lemma N_pos : (0 : ℝ) < N := by have := H.four_le; exact_mod_cast (by omega : 0 < N)

lemma log_le : Real.log N ≤ h := by
  have h1 := H.log_ge
  have h2 := H.h_ge
  nlinarith [mul_nonneg (sq_nonneg C₀) (zero_le_one.trans h1)]

lemma h_pos : 0 < h := by linarith [H.log_ge, H.log_le]

lemma log_le_sig : Real.log N ≤ sig h N := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right H.log_le (by linarith [H.log_ge])

lemma one_le_sig : 1 ≤ sig h N := H.log_ge.trans H.log_le_sig

lemma sig_le : C₀ * sig h N ≤ h := by
  have h0 := H.h_pos
  have h1 := H.log_ge
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h0.le)
  rw [mul_pow, sig, Real.sq_sqrt (by positivity)]
  have h2 : C₀ ^ 2 * Real.log N ≤ h := by linarith [H.h_ge]
  nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

end Big

/-! ### The means of the rows -/

section Tail

variable {N : ℕ} {d : Fin N → ℕ} {C₀ h : ℝ}

/-- The constant of the exponential function. -/
noncomputable def cE : ℝ := 16 * Real.exp 16

lemma cE_pos : 0 < cE := by unfold cE; positivity

lemma exp_le_linear {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (16 * t) ≤ 1 + cE * t := by
  have h2 := Real.add_one_le_exp (-(16 * t))
  rw [Real.exp_neg] at h2
  have h3 := Real.exp_pos (16 * t)
  have h4 : (-(16 * t) + 1) * Real.exp (16 * t) ≤ 1 := by
    calc _ ≤ (Real.exp (16 * t))⁻¹ * Real.exp (16 * t) := mul_le_mul_of_nonneg_right h2 h3.le
      _ = 1 := inv_mul_cancel₀ h3.ne'
  have h5 : Real.exp (16 * t) ≤ Real.exp 16 := Real.exp_le_exp.2 (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 16 * t)
  unfold cE
  linarith

variable (H : Big C₀ h N) (hC : 0 ≤ C₀) (hd : ∀ v, |(d v : ℝ) - h| ≤ C₀ * sig h N)
include H hC hd

omit hC in
lemma deg_le (v : Fin N) : (d v : ℝ) ≤ 2 * h := by linarith [(abs_le.1 (hd v)).2, H.sig_le]

omit H hC in
lemma deg_diff (y z : Fin N) : |(d y : ℝ) - d z| ≤ 2 * C₀ * sig h N := by
  have h1 := abs_le.1 (hd y)
  have h2 := abs_le.1 (hd z)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The constant of the row estimate. -/
noncomputable def cR (C₀ : ℝ) : ℝ := (3 + cE) * C₀ + 1

/-- **The mean of a rectangle** for the tilted law, for both signs. -/
lemma rect_mean (S T : Finset (Fin N)) {s : ℝ} (hs : s = 1 ∨ s = -1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * (s * edgesIn (leaveGraph P) S T)) * (s * edgesIn (leaveGraph P) S T) ≤
      ((s * (h / N * (S.card * T.card)) + S.card * (cR C₀ * sig h N)) + cE * (h / N * (S.card * T.card)) * t) *
        ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * (s * edgesIn (leaveGraph P) S T)) := by
  have hN := H.N_pos
  have hh := H.h_pos
  have hσ := H.one_le_sig
  have hσ0 : 0 ≤ C₀ * sig h N := mul_nonneg hC (by linarith)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  set W := ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * (s * edgesIn (leaveGraph P) S T)) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => (Real.exp_pos _).le
  set a : Fin N → ℝ := fun y => ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * (s * edgesIn (leaveGraph P) S T)) *
    ∑ i ∈ T, lv P y i with ha
  have ha0 : ∀ y, 0 ≤ a y := fun y => sum_nonneg fun P _ => mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun i _ => lv_nonneg _ _)
  set R := 2 * C₀ * sig h N + 1 with hR
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  set E := Real.exp (16 * t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hcmp : ∀ y z, a y ≤ E * a z + R * W := by
    intro y z
    by_cases hyz : y = z
    · rw [hyz]
      have := le_mul_of_one_le_left (ha0 z) hE1
      have := mul_nonneg hR0 hW0
      linarith
    have h2 := row_compare (d := d) (stable_rect hyz S T hs1) hyz t
    rw [abs_of_nonneg h0, card_empty] at h2
    refine h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hW0))
    have := deg_diff hd y z
    rw [hR]; push_cast; linarith
  set DT : ℝ := ∑ i ∈ T, (d i : ℝ) with hDT
  have hsum : ∑ z, a z = DT * W := by
    simp only [ha]
    rw [sum_comm, hW, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    rw [← mul_sum, sum_comm, mul_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← (mem_omega_bot.1 hP).2 i]
    exact sum_congr rfl fun z _ => lv_symm _ _
  have hT : (T.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ T).trans (by simp)
  have hDTb : |DT / N - h / N * T.card| ≤ C₀ * sig h N := by
    have h2 : |DT - h * T.card| ≤ T.card * (C₀ * sig h N) := by
      have h3 : DT - h * T.card = ∑ i ∈ T, ((d i : ℝ) - h) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
      rw [h3]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hd i).trans ?_)
      rw [sum_const, nsmul_eq_mul]
    rw [show DT / N - h / N * T.card = (DT - h * T.card) / N by ring, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc _ ≤ _ := h2
      _ ≤ C₀ * sig h N * N := by rw [mul_comm]; gcongr
  have hDT0 : 0 ≤ DT := sum_nonneg fun i _ => Nat.cast_nonneg _
  -- the rows
  have hup : ∀ y, a y ≤ (E * (DT / N) + R) * W := by
    intro y
    have h2 := sum_le_sum fun z (_ : z ∈ univ) => hcmp y z
    rw [sum_const, sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul] at h2
    have h3 : (E * (DT / N) + R) * W = (E * (DT * W) + N * (R * W)) / N := by field_simp
    rw [h3, le_div_iff₀ hN]
    linarith
  have hlo : ∀ y, (E⁻¹ * (DT / N) - R) * W ≤ a y := by
    intro y
    have h2 := sum_le_sum fun z (_ : z ∈ univ) => hcmp z y
    rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : DT / N * W ≤ E * a y + R * W := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hE0).le
    have h5 : E⁻¹ * (E * a y + R * W) = a y + E⁻¹ * (R * W) := by
      rw [mul_add, inv_mul_cancel_left₀ hE0.ne']
    have h6 : E⁻¹ * (R * W) ≤ R * W :=
      mul_le_of_le_one_left (mul_nonneg hR0 hW0) (inv_le_one_of_one_le₀ hE1)
    rw [h5] at h4
    have h7 : (E⁻¹ * (DT / N) - R) * W = E⁻¹ * (DT / N * W) - R * W := by ring
    rw [h7]; linarith
  have hlhs : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * (s * edgesIn (leaveGraph P) S T)) *
      (s * edgesIn (leaveGraph P) S T) = s * ∑ y ∈ S, a y := by
    simp only [ha]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun P _ => ?_
    rw [← mul_sum]
    unfold edgesIn lv
    ring
  set q := h / N * (T.card : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨b1, b2⟩ := abs_le.1 hDTb
  have hEl := exp_le_linear h0 h1
  have hEinv : 1 - 16 * t ≤ E⁻¹ := by
    rw [hE, ← Real.exp_neg]; linarith [Real.add_one_le_exp (-(16 * t))]
  have hEinv1 : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE1
  have hc16 : (16 : ℝ) ≤ cE := by
    unfold cE; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 16)]
  have hcE := cE_pos
  have hrow : ∀ y, s * a y ≤ (s * q + cR C₀ * sig h N + cE * q * t) * W := by
    intro y
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul]
      refine (hup y).trans (mul_le_mul_of_nonneg_right ?_ hW0)
      have h2 : E * (DT / N) ≤ (1 + cE * t) * (q + C₀ * sig h N) :=
        mul_le_mul hEl (by linarith) (by positivity) (by positivity)
      have h3 : cE * t * (C₀ * sig h N) ≤ cE * (C₀ * sig h N) := by
        refine mul_le_mul_of_nonneg_right ?_ hσ0
        exact mul_le_of_le_one_right hcE.le h1
      rw [hR, cR]
      linarith
    · have h2 := hlo y
      have h3 : q - (cE * q * t + cR C₀ * sig h N) ≤ E⁻¹ * (DT / N) - R := by
        have h4 : E⁻¹ * (q - C₀ * sig h N) ≤ E⁻¹ * (DT / N) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hE0).le
        have h5 : (1 - 16 * t) * q ≤ E⁻¹ * q := mul_le_mul_of_nonneg_right hEinv hq0
        have h6 : E⁻¹ * (C₀ * sig h N) ≤ C₀ * sig h N := mul_le_of_le_one_left hσ0 hEinv1
        have h7 : 16 * (t * q) ≤ cE * (t * q) := mul_le_mul_of_nonneg_right hc16 (by positivity)
        have h8 : 0 ≤ cE * (C₀ * sig h N) := by positivity
        rw [hR, cR]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hW0
      linarith
  rw [hlhs, mul_sum]
  refine (sum_le_sum fun y _ => hrow y).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, hq]
  ring

/-- **One rectangle.** -/
lemma rect_bad {M : ℝ} (hM : 0 ≤ M) {S T : Finset (Fin N)} (hS : S.Nonempty) (hST : S.card ≤ T.card) :
    (((TdHost.Omega ⊥ d).filter fun P => (cR C₀ + cE + M + 2) * √(h * (S.card * T.card) * Real.log N) <
      |edgesIn (leaveGraph P) S T - h / N * (S.card * T.card)|).card : ℝ) ≤
      2 * ((TdHost.Omega ⊥ d).card * Real.exp (-(M * T.card * Real.log N))) := by
  have hN := H.N_pos
  have hh := H.h_pos
  have hl := H.log_ge
  have hcE := cE_pos
  have hcR : 0 < cR C₀ := by unfold cR; positivity
  set L := Real.log N with hL
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hsq : (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
  have hq0 : (0 : ℝ) < T.card := by linarith
  have hT : (T.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ T).trans (by simp)
  set s : ℝ := (S.card : ℝ) with hsd
  set q : ℝ := (T.card : ℝ) with hqd
  set ρ := √(h * (s * q) * L) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  set μ := h / N * (s * q) with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμs : μ ≤ h * s := by
    rw [hμ, div_mul_eq_mul_div, div_le_iff₀ hN]
    calc h * (s * q) ≤ h * (s * N) := by gcongr
      _ = _ := by ring
  by_cases htriv : h * s < q * L
  · -- the test holds for trivial reasons
    rw [filter_eq_empty_iff.2, card_empty]
    · push_cast; positivity
    intro P hP
    rw [not_lt]
    have h1 : edgesIn (leaveGraph P) S T ≤ 2 * (h * s) := by
      calc _ ≤ ∑ u ∈ S, 2 * h := by
            refine sum_le_sum fun u _ => le_trans ?_ (deg_le H hd u)
            rw [← (mem_omega_bot.1 hP).2 u]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => lv_nonneg _ _
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    have h2 : 0 ≤ edgesIn (leaveGraph P) S T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg _ _ _
    have h3 : h * s ≤ ρ := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (h * s) ^ 2 = h * s * (h * s) := sq _
        _ ≤ h * s * (q * L) := by gcongr
        _ = _ := by ring
    have h4 : 2 * ρ ≤ (cR C₀ + cE + M + 2) * ρ := by gcongr; linarith
    rw [abs_le]; constructor <;> linarith
  push Not at htriv
  -- the parameter
  set t := √(q * L / (h * s)) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_ |> fun h => h
    rw [div_le_one (by positivity)]; exact htriv
  have ht2 : t ^ 2 * (h * s) = q * L := by
    rw [ht, Real.sq_sqrt (by positivity)]; field_simp
  have htρ : t * ρ = q * L := by
    rw [ht, hρ, ← Real.sqrt_mul (by positivity)]
    rw [show q * L / (h * s) * (h * (s * q) * L) = (q * L) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have htσ : t * (s * sig h N) ≤ q * L := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : (t * (s * sig h N)) ^ 2 = t ^ 2 * (h * s) * (s * L) := by
      rw [mul_pow, mul_pow, sig, ← hL, Real.sq_sqrt (show 0 ≤ h * L by positivity)]; ring
    rw [h1, ht2, sq]
    gcongr
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (((TdHost.Omega ⊥ d).filter fun P =>
      σ * μ + (cR C₀ + cE + M + 2) * ρ < σ * edgesIn (leaveGraph P) S T).card : ℝ) ≤
        (TdHost.Omega ⊥ d).card * Real.exp (-(M * q * L)) := by
    intro σ hσ
    have h1 := mgf_le (TdHost.Omega ⊥ d) (fun P => σ * edgesIn (leaveGraph P) S T)
      (fun t a1 a2 => rect_mean H hC hd S T hσ a1 a2) ht0 ht1
    refine (card_tail _ _ (m := σ * μ + (cR C₀ + cE + M + 2) * ρ) ht0 h1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
    have e1 : t ^ 2 * μ ≤ q * L := by rw [← ht2]; gcongr
    have e2 : cE * (t ^ 2 * μ) ≤ cE * (q * L) := by gcongr
    have e3 : cR C₀ * (t * (s * sig h N)) ≤ cR C₀ * (q * L) := by gcongr
    have e4 : t * (σ * μ + (cR C₀ + cE + M + 2) * ρ) = t * (σ * μ) + (cR C₀ + cE + M + 2) * (q * L) := by
      rw [mul_add, ← htρ]; ring
    have e5 : 0 ≤ q * L := by positivity
    have e6 : 0 ≤ cE * (q * L) := by positivity
    rw [e4]
    linarith
  have h1 : ((TdHost.Omega ⊥ d).filter fun P => (cR C₀ + cE + M + 2) * ρ <
      |edgesIn (leaveGraph P) S T - μ|) ⊆
      ((TdHost.Omega ⊥ d).filter fun P => 1 * μ + (cR C₀ + cE + M + 2) * ρ < 1 * edgesIn (leaveGraph P) S T) ∪
      (TdHost.Omega ⊥ d).filter fun P =>
        (-1) * μ + (cR C₀ + cE + M + 2) * ρ < (-1) * edgesIn (leaveGraph P) S T := by
    intro P hP
    obtain ⟨h2, h3⟩ := mem_filter.1 hP
    rcases lt_abs.1 h3 with h4 | h4
    · exact mem_union_left _ (mem_filter.2 ⟨h2, by linarith⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h2, by linarith⟩)
  have h2 : ((_ : Finset (Finset (Finset (Fin N)))).card : ℝ) ≤ _ := Nat.cast_le.2 ((card_le_card h1).trans (card_union_le _ _))
  push_cast at h2
  linarith [side 1 (Or.inl rfl), side (-1) (Or.inr rfl)]

/-- The constant of the row intersections. -/
noncomputable def cQ (C₀ : ℝ) : ℝ := 8 * Real.exp 16 + 2 * C₀ + 5

/-- **The mean of the intersection of two rows** for the tilted law. -/
lemma co_mean {x y : Fin N} (hxy : x ≠ y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * co P x y) * co P x y ≤
      (cQ C₀ * sig h N + 0 * t) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * co P x y) := by
  have hN := H.N_pos
  have hh := H.h_pos
  have hσ := H.one_le_sig
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast H.four_le
  set W := ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * co P x y) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => (Real.exp_pos _).le
  set a : Fin N → ℝ := fun z => ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * co P x y) * co P x z with ha
  have hco : ∀ P z, 0 ≤ co P x z := fun P z => sum_nonneg fun i _ => lv_nonneg _ _
  have ha0 : ∀ y, 0 ≤ a y := fun y => sum_nonneg fun P _ => mul_nonneg (Real.exp_pos _).le (hco _ _)
  set R := 2 * C₀ * sig h N + 5 with hR
  have hR0 : 0 ≤ R := by rw [hR]; have := mul_nonneg hC (by linarith : 0 ≤ sig h N); linarith
  have hE1 : (1 : ℝ) ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  have hcmp : ∀ z ∈ univ.erase x, a y ≤ Real.exp 16 * a z + R * W := by
    intro z hz
    have hz' := (mem_erase.1 hz).1
    by_cases hyz : y = z
    · rw [← hyz]
      have := le_mul_of_one_le_left (ha0 y) hE1
      have := mul_nonneg hR0 hW0
      linarith
    have h2 := row_compare (d := d) (stable_co hyz ⟨hxy, hz'.symm⟩ y) hyz t
    rw [abs_of_nonneg h0, card_singleton] at h2
    have h3 : Real.exp (16 * t) ≤ Real.exp 16 := Real.exp_le_exp.2 (by linarith)
    refine h2.trans (add_le_add (mul_le_mul_of_nonneg_right h3 (ha0 z)) (mul_le_mul_of_nonneg_right ?_ hW0))
    have := deg_diff hd y z
    rw [hR]; push_cast; linarith
  have hsum : ∑ z ∈ univ.erase x, a z ≤ 4 * h ^ 2 * W := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun z _ _ => ha0 z).trans ?_
    simp only [ha]
    rw [sum_comm, hW, mul_sum]
    refine sum_le_sum fun P hP => ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hdeg := (mem_omega_bot.1 hP).2
    have h2 : ((nbh (leaveGraph P) x).card : ℝ) ≤ 2 * h := by
      refine le_trans (le_of_eq ?_) (deg_le H hd x)
      rw [← hdeg x]; unfold lv; rw [sum_adj_univ]
    unfold co
    rw [sum_comm]
    calc _ = ∑ i ∈ nbh (leaveGraph P) x, (d i : ℝ) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← hdeg i]; exact sum_congr rfl fun z _ => lv_symm _ _
      _ ≤ ∑ _i ∈ nbh (leaveGraph P) x, 2 * h := sum_le_sum fun i _ => deg_le H hd i
      _ = (nbh (leaveGraph P) x).card * (2 * h) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * h * (2 * h) := by gcongr
      _ = _ := by ring
  have h2 := sum_le_sum hcmp
  have hcard : ((univ.erase x : Finset (Fin N)).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, Nat.cast_sub (by have := H.four_le; omega)]
    simp
  rw [sum_const, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard] at h2
  have h3 : Real.exp 16 * ∑ z ∈ univ.erase x, a z ≤ Real.exp 16 * (4 * h ^ 2 * W) := by gcongr
  have h4 : Real.exp 16 * (4 * h ^ 2 * W) ≤ (N - 1) * (8 * Real.exp 16 * W) := by
    have h5 : 4 * h ^ 2 ≤ (N - 1) * 8 := by linarith [H.h_sq]
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (Real.exp_pos 16).le hW0)
    linarith
  have h5 : a y ≤ (8 * Real.exp 16 + R) * W := by
    refine le_of_mul_le_mul_left (a := (N : ℝ) - 1) ?_ (by linarith)
    linarith
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ hW0)
  have h6 : 8 * Real.exp 16 + 5 ≤ (8 * Real.exp 16 + 5) * sig h N := le_mul_of_one_le_right (by positivity) hσ
  rw [hR, cQ]; linarith

/-- **The intersection of two rows.** -/
lemma row_bad {M : ℝ} (hM : 0 ≤ M) {x y : Fin N} (hxy : x ≠ y) :
    (((TdHost.Omega ⊥ d).filter fun P => (cQ C₀ + M) * sig h N < co P x y).card : ℝ) ≤
      (TdHost.Omega ⊥ d).card * Real.exp (-(M * Real.log N)) := by
  have h1 := mgf_le (TdHost.Omega ⊥ d) (fun P => co P x y)
    (fun t a1 a2 => co_mean H hC hd hxy a1 a2) zero_le_one le_rfl
  refine (card_tail _ _ (m := (cQ C₀ + M) * sig h N) zero_le_one h1).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left H.log_le_sig hM
  linarith

end Tail

end TdEmpty

end
