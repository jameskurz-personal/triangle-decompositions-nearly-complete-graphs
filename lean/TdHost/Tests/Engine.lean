module

public import TdHost.Tests.Chains
public import StsV4.Host.Smoothing

/-!
# The smoothing engine at a real scale

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Section 3.3 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*: the drift, the noise and
the union bound for a chain of graphs whose rates are those of (3.6) and (3.7). The chain, the kernels of reversible
moves and Freedman's inequality are those of `StsV4.Host.Smoothing`.

-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace TdScaled

open Finset StsV4 StsV4.Host StsV4.Local StsV4.Local.Prescription
open scoped Matrix.Norms.L2Operator

section Engine

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]

/-- **The rates (3.6) and (3.7).** Outside the exceptional states every edge is deleted with probability
`λ (1 + O(ε))`, every other pair is added with probability at most `2 λ k / N`, and in every row the
deviations of the addition probabilities from `λ k / N` sum to `O(λ k ε)`. One step changes a bounded
number of pairs, and the added pairs form a matching. -/
structure Rates (K : Ω → Ω → ℝ) (gr : Ω → SimpleGraph V) (L : Ω → Prop) (k lam ε : ℝ)
    (M₀ : ℕ) : Prop where
  k0 : 0 ≤ k
  deg : ∀ x u, ((nbh (gr x) u).card : ℝ) ≤ 2 * k
  del : ∀ x, L x → ∀ u v, (gr x).Adj u v → |pdel K gr x u v - lam| ≤ lam * ε
  add_pt : ∀ x, L x → ∀ u v, padd K gr x u v ≤ 2 * lam * (k / Fintype.card V)
  add_row : ∀ x, L x → ∀ u, ∑ v, |padd K gr x u v - lam * (k / Fintype.card V)| ≤ lam * k * ε
  jump : ∀ x, L x → ∀ y, K x y ≠ 0 → ∑ u, ∑ v, |adj (gr y) u v - adj (gr x) u v| ≤ M₀
  matching : ∀ x, L x → ∀ y, K x y ≠ 0 → ∀ u v z, u ≠ v → (gr y).Adj u z → (gr y).Adj v z →
    (gr x).Adj u z ∨ (gr x).Adj v z

variable {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {k : ℝ} {lam ε : ℝ} {M₀ : ℕ}

variable (hK : Stoch K) (H : Rates K gr L k lam ε M₀) (hl : 0 < lam) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
  (hN : (0 : ℝ) < Fintype.card V)
include hK H hl hε0 hε hN

omit hK hε hN in
lemma del_dev {x : Ω} (hx : L x) (u v : V) :
    |pdel K gr x u v - lam * adj (gr x) u v| ≤ lam * ε * adj (gr x) u v := by
  by_cases h : (gr x).Adj u v
  · rw [adj_of h, mul_one, mul_one]; exact H.del x hx u v h
  · rw [adj_of_not h, pdel, ite_eq_right h]; simp

/-- The expected number of changes in one row. -/
lemma row_change {x : Ω} (hx : L x) (u : V) :
    ∑ v, (padd K gr x u v + pdel K gr x u v) ≤ 6 * (lam * k) := by
  have hk0 := H.k0
  have h1 : ∑ v, padd K gr x u v ≤ lam * k + lam * k * ε := by
    have h2 : ∑ v, padd K gr x u v ≤
        ∑ v, (lam * (k / Fintype.card V) + |padd K gr x u v - lam * (k / Fintype.card V)|) :=
      sum_le_sum fun v _ => by linarith [le_abs_self (padd K gr x u v - lam * (k / Fintype.card V))]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at h2
    have h3 : (Fintype.card V : ℝ) * (lam * (k / Fintype.card V)) = lam * k := by field_simp
    linarith [H.add_row x hx u]
  have h2 : ∑ v, pdel K gr x u v ≤ (lam + lam * ε) * (2 * k) := by
    calc _ ≤ ∑ v, (lam + lam * ε) * adj (gr x) u v :=
          sum_le_sum fun v _ => by linarith [(abs_le.1 (del_dev H hl hε0 hx u v)).2]
      _ ≤ _ := by
          rw [← mul_sum, sum_adj_univ]
          exact mul_le_mul_of_nonneg_left (H.deg x u) (by positivity)
  have hk : 0 ≤ lam * k := by positivity
  rw [sum_add_distrib]
  nlinarith

/-- A statistic with steps at most `M₀` has second moment at most `M₀` times its first absolute
moment. -/
lemma second_moment {Y : Ω → ℝ} {x : Ω} {b : ℝ} (hs : ∀ y, K x y ≠ 0 → |Y y - Y x| ≤ M₀)
    (hb : ∑ y, K x y * |Y y - Y x| ≤ b) : ∑ y, K x y * (Y y - Y x) ^ 2 ≤ M₀ * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases h : K x y = 0
  · rw [h]; simp
  · rw [← sq_abs, sq]
    have := hs y h
    have h2 := hK.nonneg x y
    calc K x y * (|Y y - Y x| * |Y y - Y x|) ≤ K x y * (M₀ * |Y y - Y x|) := by gcongr
      _ = _ := by ring

/-- **The rectangle statistic**, (3.8). -/
lemma stat_rect (S T : Finset V) {s : ℝ} (hs : |s| = 1) :
    Stat K L (fun x => s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) lam
      (3 * (lam * k * ε) * S.card) M₀ (M₀ * (6 * (lam * k) * S.card)) := by
  have hk0 := H.k0
  have hdiff : ∀ x y, s * (edgesIn (gr y) S T - k / Fintype.card V * (S.card * T.card)) -
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) =
      s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v) := by
    intro x y
    simp only [sum_sub_distrib]
    unfold edgesIn
    ring
  have habs : ∀ x y, |s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v)| ≤
      ∑ u ∈ S, ∑ v ∈ T, |adj (gr y) u v - adj (gr x) u v| := by
    intro x y
    rw [abs_mul, hs, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _)
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |s * (edgesIn (gr y) S T - k / Fintype.card V * (S.card * T.card)) -
        s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))| ≤ M₀ := by
    intro x hx y hy
    rw [hdiff]
    refine (habs x y).trans (le_trans ?_ (H.jump x hx y hy))
    calc _ ≤ ∑ u ∈ S, ∑ v, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            abs_nonneg _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
            sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [hdiff]
    have e1 : ∑ y, K x y * (s * ∑ u ∈ S, ∑ v ∈ T, (adj (gr y) u v - adj (gr x) u v)) =
        s * ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v - pdel K gr x u v) := by
      simp only [← sum_change, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun y _ => by ring
    have e2 : s * ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v - pdel K gr x u v) =
        -lam * (s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) +
        s * ∑ u ∈ S, ∑ v ∈ T, ((padd K gr x u v - lam * (k / Fintype.card V)) -
          (pdel K gr x u v - lam * adj (gr x) u v)) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, edgesIn, ← mul_sum]
      ring
    rw [e1, e2]
    refine add_le_add le_rfl ((le_abs_self _).trans ?_)
    rw [abs_mul, hs, one_mul]
    calc _ ≤ ∑ u ∈ S, ∑ v, (|padd K gr x u v - lam * (k / Fintype.card V)| +
          |pdel K gr x u v - lam * adj (gr x) u v|) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun v _ => abs_sub _ _).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ ≤ ∑ _u ∈ S, 3 * (lam * k * ε) := by
          refine sum_le_sum fun u _ => ?_
          rw [sum_add_distrib]
          have h1 := H.add_row x hx u
          have h2 : ∑ v, |pdel K gr x u v - lam * adj (gr x) u v| ≤ lam * ε * (2 * k) := by
            refine (sum_le_sum fun v _ => del_dev H hl hε0 hx u v).trans ?_
            rw [← mul_sum, sum_adj_univ]
            exact mul_le_mul_of_nonneg_left (H.deg x u) (by positivity)
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · refine second_moment hK H hl hε0 hε hN (Y := fun x =>
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) (hstep x hx) ?_
    simp only [hdiff]
    calc _ ≤ ∑ y, K x y * ∑ u ∈ S, ∑ v ∈ T, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (habs x y) (hK.nonneg x y)
      _ = ∑ u ∈ S, ∑ v ∈ T, (padd K gr x u v + pdel K gr x u v) := by
          simp only [← sum_abs_change, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
      _ ≤ ∑ _u ∈ S, 6 * (lam * k) := by
          refine sum_le_sum fun u _ => le_trans ?_ (row_change hK H hl hε0 hε hN hx u)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
            add_nonneg (padd_nonneg hK x u v) (pdel_nonneg hK x u v)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **The intersection of a row with a fixed set**, (3.9). -/
lemma stat_fixed (u : V) (W : Finset V) :
    Stat K L (fun x => ∑ z ∈ W, adj (gr x) u z) (lam / 2) (2 * (lam * (k * W.card / Fintype.card V)))
      M₀ (M₀ * (12 * (lam * k))) := by
  have hk0 := H.k0
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |∑ z ∈ W, adj (gr y) u z - ∑ z ∈ W, adj (gr x) u z| ≤ M₀ := by
    intro x hx y hy
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (H.jump x hx y hy))
    calc _ ≤ ∑ v, |adj (gr y) u v - adj (gr x) u v| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ _ := single_le_sum (f := fun u => ∑ v, |adj (gr y) u v - adj (gr x) u v|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [← sum_sub_distrib]
    have e1 : ∑ y, K x y * ∑ z ∈ W, (adj (gr y) u z - adj (gr x) u z) =
        ∑ z ∈ W, (padd K gr x u z - pdel K gr x u z) := by
      simp only [← sum_change, mul_sum]
      rw [sum_comm]
    rw [e1]
    calc _ ≤ ∑ z ∈ W, (2 * lam * (k / Fintype.card V) + -(lam / 2) * adj (gr x) u z) := by
          refine sum_le_sum fun z _ => ?_
          have h1 := H.add_pt x hx u z
          have h2 := (abs_le.1 (del_dev H hl hε0 hx u z)).1
          have h3 := adj_nonneg (gr x) u z
          have h4 : lam * ε * adj (gr x) u z ≤ lam * (1 / 2) * adj (gr x) u z := by gcongr
          linarith
      _ = _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
  · refine second_moment hK H hl hε0 hε hN (Y := fun x => ∑ z ∈ W, adj (gr x) u z) (hstep x hx) ?_
    simp only [← sum_sub_distrib]
    calc _ ≤ ∑ y, K x y * ∑ z, |adj (gr y) u z - adj (gr x) u z| :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _))
            (hK.nonneg x y)
      _ = ∑ z, (padd K gr x u z + pdel K gr x u z) := by
          simp only [← sum_abs_change, mul_sum]
          rw [sum_comm]
      _ ≤ _ := by
          have h1 := row_change hK H hl hε0 hε hN hx u
          have : 0 ≤ lam * k := by positivity
          linarith

/-- **The intersection of two rows**, (3.9). -/
lemma stat_rows {u v : V} (huv : u ≠ v) :
    Stat K L (fun x => ∑ z, adj (gr x) u z * adj (gr x) v z) (lam / 2)
      (8 * (lam * (k * k / Fintype.card V))) M₀ (M₀ * (12 * (lam * k))) := by
  have hk0 := H.k0
  have habs : ∀ x y, |∑ z, adj (gr y) u z * adj (gr y) v z - ∑ z, adj (gr x) u z * adj (gr x) v z| ≤
      ∑ z, (|adj (gr y) u z - adj (gr x) u z| + |adj (gr y) v z - adj (gr x) v z|) := by
    intro x y
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => abs_mul_change _ _ u v z)
  have hstep : ∀ x, L x → ∀ y, K x y ≠ 0 →
      |∑ z, adj (gr y) u z * adj (gr y) v z - ∑ z, adj (gr x) u z * adj (gr x) v z| ≤ M₀ := by
    intro x hx y hy
    refine (habs x y).trans (le_trans ?_ (H.jump x hx y hy))
    rw [sum_add_distrib]
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({u, v} : Finset V))
      (f := fun u => ∑ z, |adj (gr y) u z - adj (gr x) u z|)
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    rwa [sum_pair huv] at h1
  refine ⟨fun x hx => ?_, hstep, fun x hx => ?_⟩
  · simp only [← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    have key : ∀ z, ∑ y, K x y * (adj (gr y) u z * adj (gr y) v z - adj (gr x) u z * adj (gr x) v z) ≤
        -(lam / 2) * (adj (gr x) u z * adj (gr x) v z) +
          2 * lam * (k / Fintype.card V) * (adj (gr x) u z + adj (gr x) v z) := by
      intro z
      have hpos : 0 ≤ 2 * lam * (k / Fintype.card V) := by positivity
      have hsw : ∀ w w', (gr x).Adj w z → ¬(gr x).Adj w' z →
          ∑ y, K x y * (adj (gr y) w z * adj (gr y) w' z) ≤ 2 * lam * (k / Fintype.card V) := by
        intro w w' _ hw'
        have h := H.add_pt x hx w' z
        rw [padd, ite_eq_right hw'] at h
        exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (adj_nonneg _ _ _) (adj_le_one _ _ _)) (hK.nonneg x y)).trans h
      by_cases hu : (gr x).Adj u z <;> by_cases hv : (gr x).Adj v z
      · rw [adj_of hu, adj_of hv]
        have h1 : ∑ y, K x y * (adj (gr y) u z * adj (gr y) v z - 1 * 1) ≤ -pdel K gr x u z := by
          rw [pdel, ite_eq_left hu, ← sum_neg_distrib]
          refine sum_le_sum fun y _ => ?_
          have h2 : adj (gr y) u z * adj (gr y) v z ≤ adj (gr y) u z :=
            mul_le_of_le_one_right (adj_nonneg _ _ _) (adj_le_one _ _ _)
          have h3 := mul_le_mul_of_nonneg_left h2 (hK.nonneg x y)
          linarith
        have h2 := (abs_le.1 (H.del x hx u z hu)).1
        have h3 : lam * ε ≤ lam * (1 / 2) := by gcongr
        refine h1.trans ?_
        linarith
      · rw [adj_of hu, adj_of_not hv]
        simp only [mul_zero, sub_zero, add_zero, mul_one, zero_add]
        exact hsw u v hu hv
      · rw [adj_of_not hu, adj_of hv]
        simp only [sub_zero, zero_add, mul_one, mul_zero]
        simp only [mul_comm (adj _ u z)]
        exact hsw v u hv hu
      · rw [adj_of_not hu, adj_of_not hv]
        simp only [mul_zero, sub_zero, add_zero]
        refine le_of_eq (sum_eq_zero fun y _ => ?_)
        by_cases hy : K x y = 0
        · rw [hy, zero_mul]
        · by_cases h1 : (gr y).Adj u z
          · by_cases h2 : (gr y).Adj v z
            · exact absurd (H.matching x hx y hy u v z huv h1 h2) (by tauto)
            · rw [adj_of_not h2, mul_zero, mul_zero]
          · rw [adj_of_not h1, zero_mul, mul_zero]
    refine (sum_le_sum fun z _ => key z).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_adj_univ, sum_adj_univ]
    have h1 := H.deg x u
    have h2 := H.deg x v
    have hpos : 0 ≤ 2 * lam * (k / Fintype.card V) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpos
    have h4 : 2 * lam * (k / Fintype.card V) * (2 * k + 2 * k) = 8 * (lam * (k * k / Fintype.card V)) := by
      ring
    rw [mul_sum]
    linarith
  · refine second_moment hK H hl hε0 hε hN (Y := fun x => ∑ z, adj (gr x) u z * adj (gr x) v z)
      (hstep x hx) ?_
    calc _ ≤ ∑ y, K x y *
          ∑ z, (|adj (gr y) u z - adj (gr x) u z| + |adj (gr y) v z - adj (gr x) v z|) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (habs x y) (hK.nonneg x y)
      _ = ∑ z, (padd K gr x u z + pdel K gr x u z) + ∑ z, (padd K gr x v z + pdel K gr x v z) := by
          simp only [← sum_abs_change, mul_sum, mul_add, sum_add_distrib]
          congr 1 <;> rw [sum_comm]
      _ ≤ _ := by
          have h1 := row_change hK H hl hε0 hε hN hx u
          have h2 := row_change hK H hl hε0 hε hN hx v
          linarith

end Engine

section Smoothing

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]
  {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {R M₀ : ℕ} {k lam ε t a : ℝ}

variable (hs : Scale R t k (Fintype.card V)) (hK : Stoch K) (H : Rates K gr L k lam ε M₀)
  (hl : 0 < lam) (hl1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 1 ≤ M₀) (ha : 0 < a)
include hs hK H hl hl1 hε0 hε hM ha

/-- One rectangle. -/
lemma run_rect (hεa : 12 * (ε * t ^ 20) ≤ a * t ^ 18) {S T : Finset V} (hS : S.Nonempty)
    (hST : S.card ≤ T.card) {a' b : ℝ} (ha' : 0 ≤ a') (n : ℕ)
    (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω)
    (hx : |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)| ≤
      a' * t ^ 18 * √(S.card * T.card)) :
    run K L (fun x => b * t ^ 18 * √(S.card * T.card) <
      |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x ≤
      2 * Real.exp (-(devConst a M₀ * t ^ 16 * T.card)) := by
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht := hs.pos
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hq0 : (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
  have hT0 : (0 : ℝ) < T.card := by linarith
  have hM' : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  set D := √((S.card : ℝ) * T.card) with hD
  have hD2 : D ^ 2 = S.card * T.card := Real.sq_sqrt (by positivity)
  have hsD : (S.card : ℝ) ≤ D := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; gcongr
  have hD0 : 0 < D := by linarith
  have hexp0 := Real.exp_pos (-(devConst a M₀ * t ^ 16 * T.card))
  have hb34 : 3 / 4 * a ≤ b := by
    have h1 : 0 ≤ (1 - lam / 2) ^ n * a' := mul_nonneg (pow_nonneg (by linarith) n) ha'
    linarith
  -- if the rectangle is very long, then the test holds for trivial reasons
  by_cases htriv : 4 * (t ^ 2 * S.card) ≤ a * D
  · have hfalse : ∀ x, ¬(b * t ^ 18 * D <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) := by
      intro x
      rw [not_lt]
      have h1 : edgesIn (gr x) S T ≤ 2 * k * S.card := by
        calc _ ≤ ∑ _u ∈ S, 2 * k := by
              refine sum_le_sum fun u _ => ?_
              rw [sum_adj]
              refine le_trans ?_ (H.deg x u)
              exact_mod_cast card_le_card inter_subset_left
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      have h2 : (0 : ℝ) ≤ edgesIn (gr x) S T :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => adj_nonneg _ _ _
      have h3 : k / Fintype.card V * (S.card * T.card) ≤ k * S.card := by
        have h4 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
        rw [div_mul_eq_mul_div, div_le_iff₀ hN]
        calc k * (S.card * T.card) ≤ k * (S.card * Fintype.card V) := by gcongr
          _ = _ := by ring
      have h4 : 0 ≤ k / Fintype.card V * (S.card * T.card) := by positivity
      have h5 : 3 * (k * (S.card : ℝ)) ≤ 3 / 4 * a * t ^ 18 * D := by
        rw [← hs.pow]
        calc 3 * (t ^ 20 * (S.card : ℝ)) = 3 / 4 * t ^ 18 * (4 * (t ^ 2 * S.card)) := by ring
          _ ≤ 3 / 4 * t ^ 18 * (a * D) := by gcongr
          _ = _ := by ring
      have h6 : 3 / 4 * a * t ^ 18 * D ≤ b * t ^ 18 * D := by gcongr
      rw [abs_le]
      constructor <;> nlinarith
    have h0 : ∀ n x, run K L (fun x => b * t ^ 18 * D <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x = 0 := by
      intro n
      induction n with
      | zero => intro x; rw [run, ite_eq_right (hfalse x)]
      | succ n ih => intro x; rw [run]; simp [ih]
    rw [h0]; positivity
  push Not at htriv
  -- one side
  have side : ∀ s : ℝ, |s| = 1 → run K L (fun x => b * t ^ 18 * D <
      s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) n x ≤
      Real.exp (-(devConst a M₀ * t ^ 16 * T.card)) := by
    intro s hs1
    have hst := stat_rect hK H hl hε0 hε hN S T hs1
    set u := a / 2 * t ^ 18 * D with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 := run_stat hK hst hl hl1 (by positivity) (by positivity)
      (by have : (0 : ℝ) < M₀ := by linarith
          positivity) hu0 n x (b := b * t ^ 18 * D) (by
      have e1 : 3 * (lam * k * ε) * (S.card : ℝ) / lam = 3 * (ε * t ^ 20) * S.card := by
        rw [← hs.pow]; field_simp
      have e2 : 3 * (ε * t ^ 20) * (S.card : ℝ) ≤ a / 4 * t ^ 18 * D := by
        calc 3 * (ε * t ^ 20) * (S.card : ℝ) ≤ (a * t ^ 18 / 4) * D := by
              refine mul_le_mul (by linarith) hsD hs0.le (by positivity)
          _ = _ := by ring
      have e3 : s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) ≤
          a' * t ^ 18 * D := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hs1, one_mul]; exact hx
      have e4 : (1 - lam) ^ n ≤ (1 - lam / 2) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      have e5 : 0 ≤ (1 - lam) ^ n := pow_nonneg (by linarith) n
      have e6 : (1 - lam) ^ n * (s * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card))) ≤
          (1 - lam / 2) ^ n * (a' * t ^ 18 * D) := by
        calc _ ≤ (1 - lam) ^ n * (a' * t ^ 18 * D) := by gcongr
          _ ≤ _ := by gcongr
      have e7 : ((1 - lam / 2) ^ n * a' + 3 / 4 * a) * (t ^ 18 * D) ≤ b * (t ^ 18 * D) := by gcongr
      rw [e1, hu]
      nlinarith)
    refine h1.trans (Real.exp_le_exp.2 ?_)
    rw [neg_div, neg_le_neg_iff]
    have hu2 : u ≤ 2 * (t ^ 20 * S.card) := by
      rw [hu]
      calc a / 2 * t ^ 18 * D = 1 / 2 * t ^ 18 * (a * D) := by ring
        _ ≤ 1 / 2 * t ^ 18 * (4 * (t ^ 2 * S.card)) := by gcongr
        _ = _ := by ring
    have hden : 2 * (M₀ * (6 * (lam * k) * S.card) / lam + 2 * M₀ * u / 3) ≤
        15 * M₀ * (t ^ 20 * S.card) := by
      have e1 : M₀ * (6 * (lam * k) * (S.card : ℝ)) / lam = 6 * M₀ * (t ^ 20 * S.card) := by
        rw [← hs.pow]; field_simp
      have e2 : 2 * M₀ * u / 3 ≤ 2 * M₀ * (2 * (t ^ 20 * S.card)) / 3 := by gcongr
      have e3 : 0 ≤ M₀ * (t ^ 20 * (S.card : ℝ)) := by positivity
      rw [e1]; linarith
    have hden0 : 0 < 2 * (M₀ * (6 * (lam * k) * S.card) / lam + 2 * M₀ * u / 3) := by positivity
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg u) hden0 hden)
    rw [hu, devConst, le_div_iff₀ (by positivity)]
    have e1 : (a / 2 * t ^ 18 * D) ^ 2 = a ^ 2 / 4 * t ^ 36 * (S.card * T.card) := by
      rw [mul_pow, hD2]; ring
    rw [e1]
    have e2 : a ^ 2 / (200 * M₀) * t ^ 16 * T.card * (15 * M₀ * (t ^ 20 * S.card)) =
        15 / 200 * (a ^ 2 * t ^ 36 * (S.card * T.card)) := by field_simp
    rw [e2]
    have e3 : 0 ≤ a ^ 2 * t ^ 36 * ((S.card : ℝ) * T.card) := by positivity
    linarith
  have h1 := run_mono (L := L) hK (E := fun x => b * t ^ 18 * D <
      |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
    (E' := fun x => b * t ^ 18 * D <
        1 * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)) ∨
      b * t ^ 18 * D < (-1) * (edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)))
    (fun x hx => by rwa [one_mul, neg_one_mul, ← lt_abs]) n x
  have h2 := h1.trans (run_or (L := L) hK _ _ n x)
  linarith [side 1 (by simp), side (-1) (by simp)]

/-- A statistic with values of order `k^{7/10}`. -/
lemma run_row {Y : Ω → ℝ} {r : ℝ} (hr : 0 ≤ r) (hY : Stat K L Y (lam / 2) r M₀ (M₀ * (12 * (lam * k))))
    (hra : r / (lam / 2) ≤ a / 4 * t ^ 14) (hat : a ≤ t) {a' b : ℝ} (n : ℕ)
    (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω) (hx : Y x ≤ a' * t ^ 14) :
    run K L (fun x => b * t ^ 14 < Y x) n x ≤ Real.exp (-(devConst a M₀ * t ^ 8)) := by
  have hk := hs.k_pos
  have ht := hs.pos
  have hM' : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M₀ := by linarith
  set u := a / 2 * t ^ 14 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := run_stat hK hY (by linarith) (by linarith) hr (by positivity) (by positivity) hu0 n x
    (b := b * t ^ 14) (by
      have e5 : 0 ≤ (1 - lam / 2) ^ n := pow_nonneg (by linarith) n
      have e6 := mul_le_mul_of_nonneg_left hx e5
      have e7 : ((1 - lam / 2) ^ n * a' + 3 / 4 * a) * t ^ 14 ≤ b * t ^ 14 := by gcongr
      rw [hu]
      nlinarith)
  refine h1.trans (Real.exp_le_exp.2 ?_)
  rw [neg_div, neg_le_neg_iff]
  have hu2 : u ≤ t ^ 20 := by
    rw [hu]
    calc a / 2 * t ^ 14 ≤ t * t ^ 14 := by gcongr; linarith
      _ = t ^ 15 := by ring
      _ ≤ t ^ 20 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have hden : 2 * (M₀ * (12 * (lam * k)) / (lam / 2) + 2 * M₀ * u / 3) ≤ 50 * M₀ * t ^ 20 := by
    have e1 : M₀ * (12 * (lam * k)) / (lam / 2) = 24 * M₀ * t ^ 20 := by
      rw [← hs.pow]; field_simp; ring
    have e2 : 2 * M₀ * u / 3 ≤ 2 * M₀ * t ^ 20 / 3 := by gcongr
    have e3 : 0 ≤ M₀ * t ^ 20 := by positivity
    rw [e1]; linarith
  have hden0 : 0 < 2 * (M₀ * (12 * (lam * k)) / (lam / 2) + 2 * M₀ * u / 3) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg u) hden0 hden)
  rw [hu, devConst, le_div_iff₀ (by positivity)]
  refine le_of_eq ?_
  field_simp
  ring

end Smoothing

section Theorem

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι]
  {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop} {R M₀ : ℕ} {k : ℝ} {lam ε t a w : ℝ}
  {W : ι → Finset V}

/-- A graph that fails a test fails it for a rectangle that is at least as long as wide, for two rows,
or for a row and a fixed set. -/
lemma not_tests {b : ℝ} (hs : Scale R t k (Fintype.card V)) {A : SimpleGraph V}
    (h : ¬Tests k b W A) :
    (∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧ b * t ^ 18 * √(S.card * T.card) <
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)|) ∨
    (∃ p : V × V, p.1 ≠ p.2 ∧ b * t ^ 14 < ∑ z, adj A p.1 z * adj A p.2 z) ∨
    ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj A p.1 z := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := hn
  have key : ∀ S T : Finset V, S.card ≤ T.card →
      |edgesIn A S T - k / Fintype.card V * (S.card * T.card)| ≤ b * t ^ 18 * √(S.card * T.card) := by
    intro S T hST
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [edgesIn]
    · exact h1 S T hS hST
  refine h ⟨fun S T => ?_, fun u v huv => ?_, fun u i => ?_⟩
  · rw [hs.rpow_rect]
    rcases le_total S.card T.card with hST | hST
    · exact key S T hST
    · rw [edgesIn_symm, mul_comm (S.card : ℝ)]; exact key T S hST
  · rw [hs.rpow_row, card_inter_eq]; exact h2 (u, v) huv
  · rw [hs.rpow_row, ← sum_adj]; exact h3 (u, i)

/-- **All tests at one time.** -/
lemma run_tests (hs : Scale R t k (Fintype.card V)) (hK : Stoch K) (H : Rates K gr L k lam ε M₀)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hM : 1 ≤ M₀) (ha : 0 < a)
    (hεa : 12 * (ε * t ^ 20) ≤ a * t ^ 18) (hat : a ≤ t) (hw : ∀ i, ((W i).card : ℝ) ≤ w * k)
    (hat1 : 64 ≤ a * t) (hat2 : 16 * w ≤ a * t)
    (hlog : Fintype.card V * Real.exp (-(devConst a M₀ * t ^ 8 / 2)) ≤ 1 / 2)
    {a' b : ℝ} (ha' : 0 ≤ a') (n : ℕ) (hb : (1 - lam / 2) ^ n * a' + 3 / 4 * a ≤ b) (x : Ω)
    (hx : Tests k a' W (gr x)) :
    run K L (fun x => ¬Tests k b W (gr x)) n x ≤
      (8 * (Fintype.card V : ℝ) ^ 2 + (Fintype.card V : ℝ) ^ 2 + Fintype.card V * Fintype.card ι) *
        Real.exp (-(devConst a M₀ * t ^ 8)) := by
  classical
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht := hs.pos
  set c₀ := devConst a M₀ with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀, devConst]; positivity
  set β := Real.exp (-(c₀ * t ^ 8)) with hβ
  have h1t14 : t ≤ t ^ 14 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 14 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have hk2 : k * k ≤ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) hs.k_mul_le
    rw [← hs.pow]; exact pow_le_pow_right₀ hs.one_le (by norm_num)
  -- the rectangles
  have hrect : run K L (fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
      b * t ^ 18 * √(S.card * T.card) <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|) n x ≤
      8 * (Fintype.card V : ℝ) ^ 2 * β := by
    set r := Real.exp (-(c₀ * t ^ 8 / 2)) with hr
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr2 : r ^ 2 = β := by rw [hr, hβ, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    set I := ((univ : Finset (Finset V)).erase ∅) ×ˢ ((univ : Finset (Finset V)).erase ∅) with hI
    have h1 := run_le_sum hK (L := L) (I.filter fun p => p.1.card ≤ p.2.card)
      (fun p x => b * t ^ 18 * √(p.1.card * p.2.card) <
        |edgesIn (gr x) p.1 p.2 - k / Fintype.card V * (p.1.card * p.2.card)|)
      (E := fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
        b * t ^ 18 * √(S.card * T.card) <
          |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
      (fun x hx => by
        obtain ⟨S, T, hS, hST, h⟩ := hx
        have hT : T.Nonempty := card_pos.1 (lt_of_lt_of_le hS.card_pos hST)
        exact ⟨(S, T), mem_filter.2 ⟨mem_product.2 ⟨mem_erase.2 ⟨hS.ne_empty, mem_univ _⟩,
          mem_erase.2 ⟨hT.ne_empty, mem_univ _⟩⟩, hST⟩, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ p ∈ I.filter fun p => p.1.card ≤ p.2.card, 2 * (r ^ p.1.card * r ^ p.2.card) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
          have hS : p.1.Nonempty := ne_empty_iff_nonempty.1 (mem_erase.1 (mem_product.1 hp1).1).1
          have h2 := hx.rect p.1 p.2
          rw [hs.rpow_rect] at h2
          refine (run_rect hs hK H hl hl1 hε0 hε hM ha hεa hS hp2 ha' n hb x h2).trans ?_
          rw [← pow_add, hr, ← Real.exp_natCast_mul]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have h3 : (p.1.card : ℝ) ≤ p.2.card := by exact_mod_cast hp2
          have h4 : t ^ 8 ≤ t ^ 16 := pow_le_pow_right₀ hs.one_le (by norm_num)
          have h5 : c₀ * t ^ 8 * p.2.card ≤ c₀ * t ^ 16 * p.2.card := by gcongr
          have h6 : 0 ≤ c₀ * t ^ 8 := by positivity
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left h3 h6]
      _ ≤ ∑ p ∈ I, 2 * (r ^ p.1.card * r ^ p.2.card) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * ((∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card) *
            ∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card) := by
          rw [← mul_sum, hI, sum_mul_sum, sum_product]
      _ ≤ 2 * ((2 * (Fintype.card V * r)) * (2 * (Fintype.card V * r))) := by
          have h2 := sum_nonempty_pow (V := V) hr0 hlog
          have h3 : 0 ≤ ∑ S ∈ (univ : Finset (Finset V)).erase ∅, r ^ S.card :=
            sum_nonneg fun _ _ => by positivity
          gcongr
      _ = _ := by rw [← hr2]; ring
  -- two rows
  have hrows : run K L (fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
      b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z) n x ≤
      (Fintype.card V : ℝ) ^ 2 * β := by
    have h1 := run_le_sum hK (L := L) ((univ : Finset (V × V)).filter fun p => p.1 ≠ p.2)
      (fun p x => b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
      (E := fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
        b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
      (fun x hx => by
        obtain ⟨p, hp, h⟩ := hx
        exact ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ p ∈ (univ : Finset (V × V)).filter fun p => p.1 ≠ p.2, β := by
          refine sum_le_sum fun p hp => ?_
          refine run_row hs hK H hl hl1 hε0 hε hM ha (by positivity)
            (stat_rows hK H hl hε0 hε hN (mem_filter.1 hp).2) ?_ hat n hb x ?_
          · have e1 : 8 * (lam * (k * k / Fintype.card V)) / (lam / 2) =
                16 * (k * k / Fintype.card V) := by field_simp; ring
            rw [e1]
            have h2 : k * k / Fintype.card V ≤ 1 := by rwa [div_le_one hN]
            calc 16 * (k * k / Fintype.card V) ≤ 16 := by linarith
              _ ≤ a / 4 * t := by linarith
              _ ≤ _ := by gcongr
          · have h2 := hx.rows p.1 p.2 (mem_filter.1 hp).2
            rwa [hs.rpow_row, card_inter_eq] at h2
      _ ≤ ∑ _p : V × V, β := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          (Real.exp_pos _).le
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  -- a row and a fixed set
  have hfix : run K L (fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x ≤
      Fintype.card V * Fintype.card ι * β := by
    have h1 := run_le_sum hK (L := L) (univ : Finset (V × ι))
      (fun p x => b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z)
      (E := fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z)
      (fun x hx => by
        obtain ⟨p, h⟩ := hx
        exact ⟨p, mem_univ _, h⟩) n x
    refine h1.trans ?_
    calc _ ≤ ∑ _p : V × ι, β := by
          refine sum_le_sum fun p _ => ?_
          refine run_row hs hK H hl hl1 hε0 hε hM ha (by positivity)
            (stat_fixed hK H hl hε0 hε hN p.1 (W p.2)) ?_ hat n hb x ?_
          · have e1 : 2 * (lam * (k * (W p.2).card / Fintype.card V)) / (lam / 2) =
                4 * (k * (W p.2).card / Fintype.card V) := by field_simp; ring
            rw [e1]
            have hw0 : 0 ≤ w := by
              by_contra h
              have := (Nat.cast_nonneg (α := ℝ) _).trans (hw p.2)
              push Not at h
              nlinarith
            have h2 : k * (W p.2).card / Fintype.card V ≤ w := by
              rw [div_le_iff₀ hN]
              calc k * (W p.2).card ≤ k * (w * k) := by gcongr; exact hw p.2
                _ = w * (k * k) := by ring
                _ ≤ w * Fintype.card V := by gcongr
            calc 4 * (k * (W p.2).card / Fintype.card V) ≤ 4 * w := by linarith
              _ ≤ a / 4 * t := by linarith
              _ ≤ _ := by gcongr
          · have h2 := hx.fixed p.1 p.2
            rwa [hs.rpow_row, ← sum_adj] at h2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have h1 := run_mono (L := L) hK (fun x hx => not_tests hs hx) n x
    (E := fun x => ¬Tests k b W (gr x))
  have h2 := run_or (L := L) hK (fun x => ∃ S T : Finset V, S.Nonempty ∧ S.card ≤ T.card ∧
      b * t ^ 18 * √(S.card * T.card) <
        |edgesIn (gr x) S T - k / Fintype.card V * (S.card * T.card)|)
    (fun x => (∃ p : V × V, p.1 ≠ p.2 ∧ b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z) ∨
      ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x
  have h3 := run_or (L := L) hK (fun x => ∃ p : V × V, p.1 ≠ p.2 ∧
      b * t ^ 14 < ∑ z, adj (gr x) p.1 z * adj (gr x) p.2 z)
    (fun x => ∃ p : V × ι, b * t ^ 14 < ∑ z ∈ W p.2, adj (gr x) p.1 z) n x
  linarith

end Theorem

/-- Exponentially small terms are negligible. -/
lemma exp_negligible {c₀ : ℝ} (hc : 0 < c₀) (R p : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ (t k : ℝ) (N : ℕ),
    Scale R t k N → T ≤ t → 10 * (N : ℝ) ^ p * Real.exp (-(c₀ * t ^ 8)) ≤ 1 ∧
      (N : ℝ) * Real.exp (-(c₀ * t ^ 8 / 2)) ≤ 1 / 2 := by
  obtain ⟨T, hT, h⟩ := log_le_scale ((p + 4) / c₀) R
  refine ⟨T, hT, fun t k N hs hTt => ?_⟩
  have hN := hs.N_pos
  have hN1 : (1 : ℝ) ≤ N := hs.one_le_k.trans hs.k_le_N
  have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h1 := h t k N hs hTt
  have h2 : t ≤ t ^ 8 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 8 := pow_le_pow_right₀ hs.one_le (by norm_num)
  have h3 : (p + 4) * Real.log (2 * N) ≤ c₀ * t ^ 8 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h1
    nlinarith
  have hexp : ∀ x : ℝ, Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg
  constructor
  · rw [hexp, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    calc 10 * (N : ℝ) ^ p ≤ (2 * N) ^ (p + 4) := by
          rw [mul_pow, pow_add 2 p 4, pow_add (N : ℝ) p 4]
          have e1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
          have e2 : (1 : ℝ) ≤ N ^ 4 := one_le_pow₀ hN1
          have e3 : (0 : ℝ) ≤ N ^ p := by positivity
          calc 10 * (N : ℝ) ^ p ≤ (1 * 2 ^ 4) * (N ^ p * 1) := by linarith
            _ ≤ _ := by gcongr
      _ = Real.exp ((p + 4) * Real.log (2 * N)) := by
          rw [show ((p : ℝ) + 4) = ((p + 4 : ℕ) : ℝ) by push_cast; ring, Real.exp_natCast_mul,
            Real.exp_log (by positivity)]
      _ ≤ _ := Real.exp_le_exp.2 h3
  · rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h4 : Real.log (2 * N) ≤ c₀ * t ^ 8 / 2 := by
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    have h5 := Real.exp_le_exp.2 h4
    rw [Real.exp_log (by positivity)] at h5
    linarith

/-- **Smoothing.** Let a chain of graphs satisfy the rates (3.6) and (3.7) as long as it is in `L`, and suppose
that it can leave `L` only by failing the tests with the multiplier `a₀`. If the first graph passes the
tests with the multiplier `a'`, and if `n` is so large that `(1 - λ/2)^n a' ≤ a/4`, then outside a
negligible probability the graph at the time `n` passes the tests with the multiplier `a`. -/
theorem smoothing_engine {a ε₀ w : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀) {M₀ : ℕ} (hM : 1 ≤ M₀)
    (R Q J : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]
      {ι : Type} [Fintype ι] {K : Ω → Ω → ℝ} {gr : Ω → SimpleGraph V} {L : Ω → Prop}
      {W : ι → Finset V} {k : ℝ} {t lam : ℝ}, Scale R t k (Fintype.card V) → T ≤ t → Stoch K →
      Rates K gr L k lam (ε₀ / t ^ 6) M₀ → 0 < lam → lam ≤ 1 →
      (Fintype.card ι : ℝ) ≤ (Fintype.card V : ℝ) ^ J → (∀ i, ((W i).card : ℝ) ≤ w * k) →
      ∀ {a' a₀ : ℝ} (n : ℕ), 0 ≤ a' → a' + a ≤ a₀ → (∀ x, ¬L x → ¬Tests k a₀ W (gr x)) →
      (1 - lam / 2) ^ n * a' ≤ a / 4 → (n : ℝ) + 1 ≤ (Fintype.card V : ℝ) ^ J →
      ∀ x, Tests k a' W (gr x) →
        iter K (fun x => ¬Tests k a W (gr x)) n x ≤ ((Fintype.card V : ℝ) ^ Q)⁻¹ := by
  have hc : 0 < devConst a M₀ := by
    have : (0 : ℝ) < M₀ := by exact_mod_cast hM
    unfold devConst; positivity
  obtain ⟨T₁, hT₁, hneg⟩ := exp_negligible hc R (2 * J + 2 + Q)
  refine ⟨max T₁ (max a (max (64 / a) (max (16 * w / a) (max (2 * ε₀) (12 * ε₀ / a))))),
    hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ Ω _ ι _ K gr L W k t lam hs hTt hK H hl hl1 hι hw a' a₀ n ha' ha₀ hL hn hnJ x hx
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hTt
  obtain ⟨e1, e2⟩ := hneg t k _ hs g1
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hs.one_le_k.trans hs.k_le_N
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have ht4 : t ≤ t ^ 4 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 4 := pow_le_pow_right₀ h1t (by norm_num)
  have hε0 : 0 ≤ ε₀ / t ^ 6 := by positivity
  have hε : ε₀ / t ^ 6 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hεa : 12 * (ε₀ / t ^ 6 * t ^ 20) ≤ a * t ^ 18 := by
    rw [div_le_iff₀ ha] at g6
    have h1 : 12 * (ε₀ / t ^ 6 * t ^ 20) = 12 * ε₀ * t ^ 14 := by field_simp
    rw [h1]
    calc 12 * ε₀ * t ^ 14 ≤ t * a * t ^ 14 := by gcongr
      _ ≤ t ^ 4 * a * t ^ 14 := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ ha] at g3 g4
  set β := Real.exp (-(devConst a M₀ * t ^ 8)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  set N := (Fintype.card V : ℝ) with hNd
  have hrun : ∀ {b : ℝ} (i : ℕ), (1 - lam / 2) ^ i * a' + 3 / 4 * a ≤ b →
      run K L (fun x => ¬Tests k b W (gr x)) i x ≤ 10 * N ^ (J + 2) * β := by
    intro b i hb
    refine (run_tests hs hK H hl hl1 hε0 hε hM ha hεa g2 hw (by linarith) (by linarith) e2 ha' i hb x
      hx).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hβ0.le
    have h1 : N * Fintype.card ι ≤ N ^ 2 * N ^ J := by
      have : N * Fintype.card ι ≤ N * N ^ J := by gcongr
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith
    have h2 : N ^ 2 ≤ N ^ 2 * N ^ J := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hN1)
    rw [pow_add]
    linarith
  have hexit : ∀ i ∈ range n, run K L (fun x => ¬L x) i x ≤ 10 * N ^ (J + 2) * β := by
    intro i _
    refine (run_mono hK hL i x).trans (hrun i ?_)
    have h1 : (1 - lam / 2) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - lam / 2) ^ i * a' ≤ a' := mul_le_of_le_one_left ha' h1
    linarith
  calc _ ≤ _ := iter_le_run hK L _ n x
    _ ≤ ∑ _i ∈ range n, 10 * N ^ (J + 2) * β + 10 * N ^ (J + 2) * β :=
        add_le_add (sum_le_sum hexit) (hrun n (by linarith))
    _ = (n + 1) * (10 * N ^ (J + 2) * β) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ N ^ J * (10 * N ^ (J + 2) * β) := by gcongr
    _ = (10 * N ^ (2 * J + 2 + Q) * β) * (N ^ Q)⁻¹ := by
        have : N ^ Q ≠ 0 := by positivity
        rw [show 2 * J + 2 + Q = J + (J + 2) + Q by ring, pow_add N (J + (J + 2)), pow_add N J (J + 2)]
        field_simp
    _ ≤ 1 * (N ^ Q)⁻¹ := by gcongr
    _ = _ := one_mul _

end TdScaled

end
