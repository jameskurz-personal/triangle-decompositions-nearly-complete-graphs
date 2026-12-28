module

public import TdHost.LocalLaw.Weights
public import StsV4.Host.RandomGraph

/-!
# Chains at a real scale

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Adapted from the real-scale chain argument in TdHost.Tests.Chains for Section 3.2 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*. The scale is the real mean
degree `k = D / N`, written `k = t^{20}`, and the degrees may differ from `k` by `O(k^{7/10})`. The proofs follow
`StsV4.Host.Tests`, where the scale is an integer, the degrees differ from it by `O(1)` and `k^5 ≤ N`; here `k^3 ≤ N`.

-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw.RealScale

open Finset StsV4 StsV4.Host StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The tests (7.4)** with the multiplier `a`, for a family `W` of fixed sets in place of the
neighbourhoods `F_j`. -/
structure Tests {ι : Type} k (a : ℝ) (W : ι → Finset V) (A : SimpleGraph V) : Prop where
  /-- the rectangle test -/
  rect : ∀ S T : Finset V, |edgesIn A S T - k / Fintype.card V * (S.card * T.card)| ≤
    a * k ^ (9 / 10 : ℝ) * √(S.card * T.card)
  /-- the intersections of two rows of `A` -/
  rows : ∀ u v, u ≠ v → ((nbh A u ∩ nbh A v).card : ℝ) ≤ a * k ^ (7 / 10 : ℝ)
  /-- the intersections with the fixed sets -/
  fixed : ∀ u i, ((nbh A u ∩ W i).card : ℝ) ≤ a * k ^ (7 / 10 : ℝ)

/-- **The class `𝒢_a(F)`** of (7.4). -/
structure GoodGraph k (a : ℝ) (F A : SimpleGraph V) : Prop where
  disjoint : ∀ u v, A.Adj u v → ¬F.Adj u v
  tests : Tests k a (nbh F) A

lemma Tests.mono {ι : Type} {k : ℝ} {a b : ℝ} {W : ι → Finset V} {A : SimpleGraph V}
    (hk : 0 ≤ k) (h : Tests k a W A) (hab : a ≤ b) : Tests k b W A where
  rect S T := (h.rect S T).trans (by gcongr)
  rows u v huv := (h.rows u v huv).trans (by gcongr)
  fixed u i := (h.fixed u i).trans (by gcongr)

end Defs

/-! ### The scale -/

/-- The scale: `k = t^{20}` and `t^{60} ≤ N ≤ t^{20 R}`. -/
structure Scale (R : ℕ) (t k : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ t
  pow : t ^ 20 = k
  lo : t ^ 60 ≤ (N : ℝ)
  hi : (N : ℝ) ≤ t ^ (20 * R)

namespace Scale

variable {R N : ℕ} {t k : ℝ} (h : Scale R t k N)
include h

lemma pos : 0 < t := lt_of_lt_of_le one_pos h.one_le

lemma rpow (p : ℕ) : k ^ ((p : ℝ) / 20) = t ^ p := by
  have h0 := h.pos.le
  rw [← h.pow, ← Real.rpow_natCast t 20, ← Real.rpow_mul h0, ← Real.rpow_natCast t p]
  congr 1
  push_cast
  ring

lemma rpow_rect : k ^ (9 / 10 : ℝ) = t ^ 18 := by
  rw [← h.rpow 18]; norm_num

lemma rpow_row : k ^ (7 / 10 : ℝ) = t ^ 14 := by
  rw [← h.rpow 14]; norm_num

lemma N_pos : (0 : ℝ) < N := lt_of_lt_of_le (pow_pos h.pos _) h.lo

lemma k_pos : (0 : ℝ) < k := by rw [← h.pow]; exact pow_pos h.pos _

lemma one_le_k : (1 : ℝ) ≤ k := by rw [← h.pow]; exact one_le_pow₀ h.one_le

/-- `k ≤ N / t^{80}`. -/
lemma k_mul_le : k * t ^ 40 ≤ N := by
  rw [← h.pow, ← pow_add]; exact h.lo

lemma k_le_N : k ≤ N :=
  (le_mul_of_one_le_right h.k_pos.le (one_le_pow₀ h.one_le)).trans h.k_mul_le

end Scale

/-- Logarithms of `N` are smaller than `t`. -/
lemma log_le_scale (Λ : ℝ) (R : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ (t k : ℝ) (N : ℕ), Scale R t k N → T ≤ t →
    Λ * Real.log (2 * N) ≤ t := by
  refine ⟨max 1 ((|Λ| * (1 + 40 * R)) ^ 2), le_max_left _ _, fun t k N h hT => ?_⟩
  have ht := h.pos
  have h1 : Real.log (2 * N) ≤ 1 + 20 * R * Real.log t := by
    rw [Real.log_mul (by norm_num) h.N_pos.ne']
    have h2 := Real.log_le_log h.N_pos h.hi
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_two_lt_d9]
  have h3 : Real.log t ≤ 2 * √t := by
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
    rw [Real.log_sqrt ht.le] at h4
    linarith
  have h5 : 1 ≤ √t := Real.one_le_sqrt.2 h.one_le
  have h6 : |Λ| * (1 + 40 * R) ≤ √t := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hT)
  have h7 : 0 ≤ Real.log (2 * N) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ N := h.one_le_k.trans h.k_le_N
    linarith
  calc Λ * Real.log (2 * N) ≤ |Λ| * Real.log (2 * N) := by
        gcongr; exact le_abs_self _
    _ ≤ |Λ| * ((1 + 40 * R) * √t) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 this]
    _ = (|Λ| * (1 + 40 * R)) * √t := by ring
    _ ≤ √t * √t := by gcongr
    _ = t := Real.mul_self_sqrt ht.le

/-- The assumptions on `F` and `d`: `F` has maximum degree `O(k)` and `d_i = k + O(k^{7/10})`. -/
structure Setting {V : Type} [Fintype V] (c t k : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Prop where
  forb : ∀ v, (StsV4.Local.forbDeg F v : ℝ) ≤ c * k
  deg : ∀ v, |(d v : ℝ) - k| ≤ c * t ^ 14

section Root

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {P : Finset (Finset V)} {x : V} {X : Finset V} {k a t c : ℝ} {R : ℕ}

/-- The rows of the free leave have `k + O(k^{7/10})` points in the matched set. -/
lemma row_matched (hs : Scale R t k (Fintype.card V)) (hS : Setting c t k F d) (hP : P ∈ host F d)
    (hT : Tests k a (nbh F) (StsV4.Local.freeLeave F P)) (hx : x ∈ X) {u : V} (hu : u ≠ x) :
    |∑ v : matched P x X, freeMatrix F P u v - k| ≤ c * t ^ 14 + 2 * X.card + 2 * a * t ^ 14 := by
  set A := StsV4.Local.freeLeave F P with hA
  have h1 : ∑ v : matched P x X, freeMatrix F P u v = ((nbh A u ∩ matched P x X).card : ℝ) := by
    rw [sum_coe_sort (matched P x X) fun v => freeMatrix F P u v, ← sum_adj]
    exact sum_congr rfl fun v _ => freeMatrix_eq F P u v
  have h2 : (nbh A u).card = (nbh A u ∩ matched P x X).card + (nbh A u \ matched P x X).card :=
    (card_inter_add_card_sdiff _ _).symm
  have h3 : nbh A u \ matched P x X ⊆
      X ∪ mates P x X ∪ (nbh A u ∩ nbh A x) ∪ (nbh A u ∩ nbh F x) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    have h4 := compl_matched (F := F) (mem_host.1 hP).1 hx (mem_compl.2 hv2)
    simp only [mem_union, mem_inter] at h4 ⊢
    tauto
  have h4 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + X.card + a * t ^ 14 + a * t ^ 14 := by
    have h5 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have h6 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP).1
    have h7 := hT.rows u x hu
    have h8 := hT.fixed u x
    rw [hs.rpow_row] at h7 h8
    have h9 : ((nbh A u \ matched P x X).card : ℝ) ≤ X.card + (mates P x X).card +
      (nbh A u ∩ nbh A x).card + (nbh A u ∩ nbh F x).card := by exact_mod_cast h5
    have h10 : ((mates P x X).card : ℝ) ≤ X.card := by exact_mod_cast h6
    linarith
  have h5 := hS.deg u
  rw [← card_nbh_free hP u, ← hA, h2] at h5
  push_cast at h5
  have h6 : (0 : ℝ) ≤ (nbh A u \ matched P x X).card := Nat.cast_nonneg _
  rw [h1, abs_le] at *
  constructor <;> linarith [h5.1, h5.2]

/-- All but `O(k)` points are matched. -/
lemma card_matched (hS : Setting c t k F d) (hP : P ∈ host F d) (hx : x ∈ X) :
    (Fintype.card V : ℝ) - (matched P x X).card ≤ 2 * X.card + (k + c * t ^ 14) + c * k := by
  have h1 := card_le_card (compl_matched (F := F) (mem_host.1 hP).1 hx)
  have h2 := h1.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rw [card_nbh_free hP, card_nbh_forb] at h2
  have h3 := card_add_card_compl (matched P x X)
  have h4 : (mates P x X).card ≤ X.card := card_mates_le (mem_host.1 hP).1
  have h5 := hS.forb x
  have h6 := (abs_le.1 (hS.deg x)).2
  have h7 : (Fintype.card V : ℝ) ≤ (matched P x X).card + (X.card + X.card + d x + StsV4.Local.forbDeg F x) := by
    exact_mod_cast (by omega :
      Fintype.card V ≤ (matched P x X).card + (X.card + X.card + d x + StsV4.Local.forbDeg F x))
  linarith

end Root

/-! ### The number of open chains -/

section Count

variable {R B : ℕ} {a c : ℝ}

/-- **The number of long walks at a root.** -/
theorem walk_count (hc : 1 ≤ c) (ha : 0 < a) : ∃ T : ℝ, 1 ≤ T ∧ rowConst a c B ≤ T ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℝ} {t : ℝ} {F : SimpleGraph V} {d : V → ℕ}
      {P : Finset (Finset V)} {x : V} {X : Finset V}, Scale R t k (Fintype.card V) → T ≤ t →
      Setting c t k F d → P ∈ host F d → Tests k a (nbh F) (StsV4.Local.freeLeave F P) → x ∈ X → X.card ≤ B →
      ∀ n, 20 * R + 6 ≤ n + 1 →
        (∀ u v, u ≠ x → v ≠ x →
          |W (freeMatrix F P) (linkMatrix P x X) (n + 2) u v - k ^ (n + 3) / Fintype.card V| ≤
            (16 * 4 ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * (k ^ (n + 3) / Fintype.card V)) ∧
        ∀ u v, W (freeMatrix F P) (linkMatrix P x X) (n + 2) u v ≤
          2 / Fintype.card V * (4 * k) ^ (n + 3) := by
  obtain ⟨T₁, hT₁, hlog⟩ := log_le_scale (16 * a) R
  set E := rowConst a c B with hE
  have hE1 : 1 ≤ E := by rw [hE, rowConst]; have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith
  refine ⟨max T₁ (max (2 * E) (2 * E / a)), hT₁.trans (le_max_left _ _),
    le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro V _ _ k t F d P x X hs hTt hS hP hT hx hXB n hn
  have ht1 : T₁ ≤ t := (le_max_left _ _).trans hTt
  have ht2 : 2 * E ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hTt
  have ht3 : 2 * E / a ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hTt
  have hlog' := hlog t k _ hs ht1
  have h1t := hs.one_le
  have ht0 := hs.pos
  have hk := hs.k_pos
  have hN := hs.N_pos
  have hp := (mem_host.1 hP).1
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set Y := matched P x X with hY
  set M := freeMatrix F P with hM
  set Q := linkMatrix P x X with hQ
  set η := E / t ^ 6 with hη
  have hXB' : (X.card : ℝ) ≤ B := by exact_mod_cast hXB
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    calc E ≤ t := by linarith
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have hηk : η * k = E * t ^ 14 := by rw [hη, ← hs.pow]; field_simp
  -- the rows
  have hrow : ∀ u, u ≠ x → |∑ v : Y, M u v - k| ≤ η * k := by
    intro u hu
    refine (row_matched hs hS hP hT hx hu).trans ?_
    rw [hηk]
    have h2 : (1 : ℝ) ≤ t ^ 14 := one_le_pow₀ h1t
    have h3 : c * t ^ 14 + 2 * X.card ≤ (c + 2 * B) * t ^ 14 := by
      have h5 : 2 * (X.card : ℝ) ≤ 2 * B * t ^ 14 := by
        calc 2 * (X.card : ℝ) ≤ 2 * B * 1 := by linarith
          _ ≤ _ := by gcongr
      linarith
    have h4 : 0 ≤ (4 * c + 2 * B + 2) * t ^ 14 := by positivity
    calc _ ≤ (c + 2 * B) * t ^ 14 + 2 * a * t ^ 14 := by linarith
      _ ≤ (c + 2 * B) * t ^ 14 + 2 * a * t ^ 14 + (4 * c + 2 * B + 2) * t ^ 14 := by linarith
      _ = E * t ^ 14 := by rw [hE, rowConst]; ring
  -- the number of matched points
  have hmiss : N - Y.card ≤ E / 2 * k := by
    have h2 := card_matched hS hP hx
    have h3 := hs.one_le_k
    have h4 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have h5 : c * t ^ 14 ≤ c * k := by
      rw [← hs.pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) (by linarith)
    have h6 : (B : ℝ) ≤ B * k := le_mul_of_one_le_right h4 h3
    have h7 : 0 ≤ a * k := by positivity
    have h8 : 0 ≤ c * k := by positivity
    rw [hE, rowConst]
    linarith
  have hYle : (Y.card : ℝ) ≤ N := by rw [hNd]; exact_mod_cast card_le_univ Y
  have hkN : k * t ^ 40 ≤ N := hs.k_mul_le
  have hEk : E * k ≤ N := by
    calc E * k ≤ t ^ 40 * k := by
          gcongr
          calc E ≤ t := by linarith
            _ = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 40 := pow_le_pow_right₀ h1t (by norm_num)
      _ ≤ N := by linarith
  have hYN : N / 2 ≤ Y.card := by linarith
  have hY0 : (0 : ℝ) < Y.card := by linarith
  have : Nonempty Y := by
    have : 0 < Y.card := by exact_mod_cast hY0
    exact (card_pos.1 this).to_subtype
  have hqs : |N / Y.card - 1| ≤ η := by
    rw [show N / Y.card - 1 = (N - Y.card) / Y.card by field_simp, abs_of_nonneg
      (div_nonneg (by linarith) hY0.le), div_le_iff₀ hY0]
    calc N - Y.card ≤ E / 2 * k := hmiss
      _ ≤ η * (N / 2) := by
          have h2 : k * t ^ 6 ≤ N := by
            refine le_trans ?_ hkN
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t (by norm_num)) hk.le
          have h3 : η * (N / 2) = E / 2 * (N / t ^ 6) := by rw [hη]; ring
          rw [h3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rwa [le_div_iff₀ (by positivity)]
      _ ≤ η * Y.card := by gcongr
  obtain ⟨σ, hσ⟩ := exists_match (P := P) (x := x) (X := X) hp
  have hxY : ∀ u : Y, (u : V) ≠ x := fun u h => by
    obtain ⟨v, hv⟩ := mem_matched.1 u.2
    exact (link_ne_zero.1 hv).2.1 (h ▸ hx)
  have hMs : ∀ u v, M u v = M v u := fun u v => by
    rw [hM, freeMatrix_eq, freeMatrix_eq, adj_symm]
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => by rw [hM, freeMatrix_eq]; exact adj_nonneg _ _ _
  -- the normalized matrix on the matched points
  have hB : Good2 η (1 / t) (k⁻¹ • M.submatrix (↑) (↑) : Matrix Y Y ℝ) := by
    have hr : ∀ u : Y, |∑ v : Y, k⁻¹ * M u v - 1| ≤ η := by
      intro u
      rw [← mul_sum, show k⁻¹ * ∑ v : Y, M u v - 1 = k⁻¹ * (∑ v : Y, M u v - k) by
        field_simp, abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk, mul_comm k]
      exact hrow u (hxY u)
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hM0 _ _)
    · simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply] using hr i
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, hMs _ (j : V)]
      exact hr j
    · have hK : 0 < 2 * a / t ^ 2 := by positivity
      refine (norm_of_rect _ hK fun S T => ?_).trans ?_
      · have e1 : ∑ i ∈ S, ∑ j ∈ T, (k⁻¹ • M.submatrix (↑) (↑) - Kernel.Words.U :
            Matrix Y Y ℝ) i j =
            k⁻¹ * (edgesIn (StsV4.Local.freeLeave F P) (S.map (.subtype _)) (T.map (.subtype _)) -
              k / N * (S.card * T.card)) - (N - Y.card) / N / Y.card * (S.card * T.card) := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
            Kernel.Words.U, Matrix.of_apply, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
            edgesIn, sum_map, Function.Embedding.subtype_apply, hM, freeMatrix_eq, Fintype.card_coe]
          field_simp
          ring
        have e2 := hT.rect (S.map (.subtype _)) (T.map (.subtype _))
        rw [card_map, card_map, hs.rpow_rect] at e2
        have hST : (S.card : ℝ) * T.card ≤ Y.card * √((S.card : ℝ) * T.card) := by
          have f1 : (S.card : ℝ) ≤ Y.card := by exact_mod_cast (card_le_univ S).trans (by simp)
          have f2 : (T.card : ℝ) ≤ Y.card := by exact_mod_cast (card_le_univ T).trans (by simp)
          have f3 : √((S.card : ℝ) * T.card) ≤ Y.card := by
            refine Real.sqrt_le_iff.2 ⟨hY0.le, ?_⟩
            rw [sq]; gcongr
          calc (S.card : ℝ) * T.card = √((S.card : ℝ) * T.card) * √((S.card : ℝ) * T.card) :=
                (Real.mul_self_sqrt (by positivity)).symm
            _ ≤ _ := by gcongr
        set r := √((S.card : ℝ) * T.card) with hr'
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        rw [e1]
        have g1 : |k⁻¹ * (edgesIn (StsV4.Local.freeLeave F P) (S.map (.subtype _)) (T.map (.subtype _)) -
            k / N * (S.card * T.card))| ≤ a / t ^ 2 * r := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hk), inv_mul_le_iff₀ hk]
          refine e2.trans (le_of_eq ?_)
          rw [← hs.pow]; field_simp
        have g2 : |(N - Y.card) / N / Y.card * ((S.card : ℝ) * T.card)| ≤ a / t ^ 2 * r := by
          have f1 : 0 ≤ (N - Y.card) / N / Y.card :=
            div_nonneg (div_nonneg (by linarith) hN.le) hY0.le
          rw [abs_of_nonneg (mul_nonneg f1 (by positivity))]
          calc _ ≤ (N - Y.card) / N / Y.card * (Y.card * r) := by gcongr
            _ = (N - Y.card) / N * r := by field_simp
            _ ≤ a / t ^ 2 * r := by
                refine mul_le_mul_of_nonneg_right ?_ hr0
                rw [div_le_div_iff₀ hN (by positivity)]
                rw [div_le_iff₀ ha] at ht3
                calc (N - Y.card) * t ^ 2 ≤ E / 2 * k * t ^ 2 := by gcongr
                  _ ≤ (t * a) * k * t ^ 2 := by gcongr; linarith
                  _ = a * (k * t ^ 3) := by ring
                  _ ≤ a * (k * t ^ 40) := by gcongr; norm_num
                  _ ≤ a * N := by gcongr
        calc _ ≤ a / t ^ 2 * r + a / t ^ 2 * r := (abs_sub _ _).trans (add_le_add g1 g2)
          _ = _ := by ring
      · rw [Fintype.card_coe]
        have f1 : Real.log (2 * Y.card) ≤ Real.log (2 * N) :=
          Real.log_le_log (by positivity) (by linarith)
        calc 8 * (2 * a / t ^ 2) * Real.log (2 * Y.card) ≤ 8 * (2 * a / t ^ 2) * Real.log (2 * N) := by
              gcongr
          _ = 16 * a * Real.log (2 * N) / t ^ 2 := by ring
          _ ≤ t / t ^ 2 := by gcongr
          _ = 1 / t := by field_simp
  -- the power of the norm
  have hpow : (1 / t) ^ (n + 1) ≤ η / Y.card := by
    rw [le_div_iff₀ hY0, one_div, inv_pow, inv_mul_le_iff₀ (by positivity), hη, mul_div_assoc',
      le_div_iff₀ (by positivity)]
    calc (Y.card : ℝ) * t ^ 6 ≤ t ^ (20 * R) * t ^ 6 := by gcongr; exact hYle.trans hs.hi
      _ = t ^ (20 * R + 6) := by rw [pow_add]
      _ ≤ t ^ (n + 1) := pow_le_pow_right₀ h1t hn
      _ ≤ t ^ (n + 1) * E := le_mul_of_one_le_right (by positivity) hE1
  have hmain : ∀ u v, |W M Q (n + 2) u v -
      k ^ (n + 1) / Y.card * ((∑ z : Y, M u z) * ∑ w : Y, M w v)| ≤
      k ^ (n + 1) * (2 * 4 ^ (n + 1) * η / Y.card) * ((∑ z : Y, M u z) * ∑ w : Y, M w v) := by
    intro u v
    refine (W_long hM0 hσ hk hη1 hB n u v).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg (sum_nonneg fun _ _ => hM0 _ _) (sum_nonneg fun _ _ => hM0 _ _))
    refine (add_le_add le_rfl hpow).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hY0.le
    have : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hapx : ∀ u v, u ≠ x → v ≠ x → |W M Q (n + 2) u v - k ^ (n + 3) / N| ≤
      (16 * 4 ^ (n + 1) + 7) * η * (k ^ (n + 3) / N) := by
    intro u v hu hv
    have h2 := approx_aux (κ := k ^ (n + 1)) (δ := 2 * 4 ^ (n + 1) * η) hk hN hY0 (by positivity)
      hη0 hη1 (by positivity) (hrow u hu) (Rb := ∑ w : Y, M w v)
      (by simp only [hMs _ v]; exact hrow v hv) hqs (hmain u v)
    rw [show k ^ (n + 1) * k ^ 2 = k ^ (n + 3) by rw [← pow_add]] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  refine ⟨hapx, fun u v => ?_⟩
  have hx0 : ∀ z : Y, M x z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := mem_matched.1 z.2
    rw [hM, freeMatrix_eq]
    exact adj_of_not fun h => h.1.2 _ (link_ne_zero.1 hw).1 ⟨by simp, by simp⟩
  have hge : (0 : ℝ) ≤ 2 / N * (4 * k) ^ (n + 3) := by positivity
  by_cases huv : u ≠ x ∧ v ≠ x
  · have h2 := (abs_le.1 (hapx u v huv.1 huv.2)).2
    have h3 : (16 * 4 ^ (n + 1) + 7) * η ≤ 16 * 4 ^ (n + 1) + 7 :=
      mul_le_of_le_one_right (by positivity) hη1
    have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have h5 : 0 ≤ k ^ (n + 3) / N := by positivity
    calc W M Q (n + 2) u v ≤ (1 + (16 * 4 ^ (n + 1) + 7) * η) * (k ^ (n + 3) / N) := by
          linarith
      _ ≤ (2 * 4 ^ (n + 3)) * (k ^ (n + 3) / N) := by
          refine mul_le_mul_of_nonneg_right ?_ h5
          rw [show (4 : ℝ) ^ (n + 3) = 16 * 4 ^ (n + 1) by rw [pow_add 4 n 3, pow_add 4 n 1]; ring]
          linarith
      _ = _ := by rw [mul_pow]; ring
  · have h2 : (∑ z : Y, M u z) * ∑ w : Y, M w v = 0 := by
      by_cases hu : u = x
      · rw [hu, sum_eq_zero fun z _ => hx0 z, zero_mul]
      · have hv : v = x := by tauto
        rw [hv, sum_eq_zero (f := fun w : Y => M w x) fun z _ => by rw [hMs]; exact hx0 z, mul_zero]
    have h3 := hmain u v
    rw [h2, mul_zero, mul_zero, sub_zero, abs_nonpos_iff] at h3
    rw [h3]; exact hge

/-- **Lemma 7.2** in terms of `t = k^{1/20}`: the number of open chains with `m` links and `m + 1` free
steps at a root `x` with given ends is `(1 + O(t^{-6})) k^{m+1} / N`. -/
theorem chain_count_scale (hc : 1 ≤ c) (ha : 0 < a) {m : ℕ} (hm : minLinks R ≤ m) :
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℝ} {t : ℝ} {F : SimpleGraph V} {d : V → ℕ}
      {P : Finset (Finset V)} {x : V} {X : Finset V}, Scale R t k (Fintype.card V) → T ≤ t →
      Setting c t k F d → P ∈ host F d → Tests k a (nbh F) (StsV4.Local.freeLeave F P) → x ∈ X → X.card ≤ B →
      ∀ u v, u ≠ x → v ≠ x →
        |sumInj X (fun l : Links V m => ind F P (chain x u v l ∅)) -
          k ^ (m + 1) / Fintype.card V| ≤
          chainErr a c B m / t ^ 6 * (k ^ (m + 1) / Fintype.card V) := by
  obtain ⟨T, hT1, hTE, hW⟩ := walk_count (R := R) (B := B) hc ha
  refine ⟨max T c, hT1.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d P x X hs hTt hS hP hT hx hXB u v hu hv
  have hTt' : T ≤ t := (le_max_left _ _).trans hTt
  have hct : c ≤ t := (le_max_right _ _).trans hTt
  have hk := hs.k_pos
  have hN := hs.N_pos
  have ht0 := hs.pos
  have h1t := hs.one_le
  have hck : c * t ^ 14 ≤ k := by
    rw [← hs.pow]
    calc c * t ^ 14 ≤ t * t ^ 14 := by gcongr
      _ = t ^ 15 := by ring
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have H := hW hs hTt' hS hP hT hx hXB
  have hwalk : WalkHyp (freeMatrix F P) (linkMatrix P x X) (4 * k) := walkHyp_free hP x X fun w => by
    have := (abs_le.1 (hS.deg w)).2
    linarith
  have hrep := hwalk.rep_bound (L := 20 * R + 7) (e := 2 / Fintype.card V) (by positivity)
    (by linarith [hs.one_le_k]) (fun i hi u v => by
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      exact (H n (by omega)).2 u v) (n := m) hm u v
  have hrep0 : 0 ≤ rep (freeMatrix F P) (linkMatrix P x X) m u v := by
    classical
    exact sum_nonneg fun l _ => by split_ifs; exacts [le_rfl, hwalk.ww0 u v l]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by unfold minLinks at hm; omega⟩
  have hmain := (H n (by unfold minLinks at hm; omega)).1 u v hu hv
  rw [sumInj_eq_W]
  set Λ := k ^ (n + 2 + 1) / Fintype.card V with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrep' : rep (freeMatrix F P) (linkMatrix P x X) (n + 2) u v ≤
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t ^ 6 * Λ := by
    refine hrep.trans ?_
    have h2 : 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (2 / Fintype.card V * (4 * k) ^ (n + 2)) =
        (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / k * Λ := by
      rw [hΛ, mul_pow, pow_succ k (n + 2)]; field_simp; ring
    rw [h2]
    gcongr
    rw [← hs.pow]
    exact pow_le_pow_right₀ h1t (by norm_num)
  have h4 : (16 * 4 ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * Λ ≤
      (16 * 4 ^ (n + 2) + 7) * rowConst a c B / t ^ 6 * Λ := by
    have h5 : 0 ≤ rowConst a c B := by unfold rowConst; positivity
    have h6 : (16 * (4 : ℝ) ^ (n + 1) + 7) * (rowConst a c B / t ^ 6) * Λ =
        (16 * 4 ^ (n + 1) + 7) * rowConst a c B / t ^ 6 * Λ := by ring
    have h7 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h6]
    gcongr
  have h6 : chainErr a c B (n + 2) / t ^ 6 * Λ = (16 * 4 ^ (n + 2) + 7) * rowConst a c B / t ^ 6 * Λ +
      (4 * ((n + 2 : ℕ) : ℝ) ^ 2 * 4 ^ (n + 2)) / t ^ 6 * Λ := by
    rw [chainErr]; ring
  rw [h6]
  have h7 := abs_le.1 hmain
  rw [abs_le]
  constructor <;> linarith [h7.1, h7.2]

end Count

section Perturb

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tests are stable under a bounded number of changes. -/
lemma Tests.perturb {ι : Type} {W : ι → Finset V} {R : ℕ} {k : ℝ} {t a δ M : ℝ}
    (hs : Scale R t k (Fintype.card V)) {A B : SimpleGraph V} (h : Tests k a W A)
    (hM : ∑ u, ∑ v, |adj B u v - adj A u v| ≤ M) (hδ : M ≤ δ * t ^ 14) : Tests k (a + δ) W B := by
  have ht := hs.pos
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans hM
  have hδ0 : 0 ≤ δ := by
    by_contra hn
    push Not at hn
    have : δ * t ^ 14 < 0 := mul_neg_of_neg_of_pos hn (by positivity)
    linarith
  have hrow : ∀ u, ∑ v, |adj B u v - adj A u v| ≤ M := fun u =>
    (single_le_sum (f := fun u => ∑ v, |adj B u v - adj A u v|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)).trans hM
  refine ⟨fun S T => ?_, fun u v huv => ?_, fun u i => ?_⟩
  · have h1 := h.rect S T
    rw [hs.rpow_rect] at h1 ⊢
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [edgesIn]
    have h2 : |edgesIn B S T - edgesIn A S T| ≤ M := by
      unfold edgesIn
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hM)
      calc _ ≤ ∑ u ∈ S, ∑ v, |adj B u v - adj A u v| := by
            refine sum_le_sum fun u _ => ?_
            rw [← sum_sub_distrib]
            exact (abs_sum_le_sum_abs _ _).trans
              (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 1 ≤ √((S.card : ℝ) * T.card) := by
      refine Real.one_le_sqrt.2 ?_
      have h4 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have h5 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
      nlinarith
    have h4 : δ * t ^ 14 ≤ δ * t ^ 18 * √((S.card : ℝ) * T.card) := by
      calc δ * t ^ 14 ≤ δ * t ^ 18 * 1 := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (by norm_num)) hδ0
        _ ≤ _ := by gcongr
    have h5 : edgesIn B S T - k / Fintype.card V * (S.card * T.card) =
        (edgesIn B S T - edgesIn A S T) +
          (edgesIn A S T - k / Fintype.card V * (S.card * T.card)) := by ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    linarith
  · have h1 := h.rows u v huv
    rw [hs.rpow_row, card_inter_eq] at h1 ⊢
    have h2 : ∑ z, adj B u z * adj B v z ≤ ∑ z, adj A u z * adj A v z + M := by
      have h3 : ∑ z, (adj B u z * adj B v z - adj A u z * adj A v z) ≤ M := by
        calc _ ≤ ∑ z, (|adj B u z - adj A u z| + |adj B v z - adj A v z|) :=
              sum_le_sum fun z _ => (le_abs_self _).trans (abs_mul_change A B u v z)
          _ ≤ M := by
              rw [sum_add_distrib]
              have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset V))
                (f := fun u => ∑ z, |adj B u z - adj A u z|)
                (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
              rw [sum_pair huv] at h4
              exact h4.trans hM
      rw [sum_sub_distrib] at h3
      linarith
    linarith
  · have h1 := h.fixed u i
    rw [hs.rpow_row, ← sum_adj] at h1 ⊢
    have h2 : ∑ z ∈ W i, adj B u z - ∑ z ∈ W i, adj A u z ≤ M := by
      rw [← sum_sub_distrib]
      calc _ ≤ ∑ z ∈ W i, |adj B u z - adj A u z| := sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ z, |adj B u z - adj A u z| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
        _ ≤ M := hrow u
    linarith

end Perturb

end TdHost.LocalLaw.RealScale
namespace TdHost.LocalLaw


end TdHost.LocalLaw
end
end
