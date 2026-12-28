module

public import TdHost.Tests.PathTypes

/-!
# The comparison of two rows

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The inequalities (3.12) and (3.13) in the proof of Lemma 3.3 of *The Asymptotic Number of Triangle Decompositions of
Nearly Complete Graphs*, see `row_compare`.
-/

@[expose] public section

namespace TdEmpty

open Finset StsV4 StsV4.Host TdHost.Inputs
open scoped Classical

variable {N : ℕ} {d : Fin N → ℕ} {y z w v : Fin N} {X : Finset (Fin N)}

lemma freeLeave_bot {V : Type} (P : Finset (Finset V)) : TdHost.freeLeave ⊥ P = leaveGraph P := by
  ext u v
  exact ⟨fun h => h.1, fun h => ⟨h, id⟩⟩

lemma mem_omega_bot {P : Finset (Finset (Fin N))} : P ∈ TdHost.Omega ⊥ d ↔
    IsPacking P ∧ ∀ u, ∑ v, lv P u v = d u := by
  rw [TdHost.mem_Omega]
  refine and_congr_right fun _ => ⟨fun h u => ?_, fun h => ⟨fun _ _ _ _ _ _ => id, fun u => ?_⟩⟩
  · rw [← h.2 u, freeLeave_bot]
    unfold lv
    rw [sum_adj_univ, card_nbh_forb]
  · have h1 := h u
    unfold lv at h1
    rw [sum_adj_univ, card_nbh_forb] at h1
    rw [freeLeave_bot]
    exact_mod_cast h1

/-! ### The two bijections -/

lemma flip_zero (hyz : y ≠ z) {P : Finset (Finset (Fin N))} (hP : P ∈ TdHost.Omega ⊥ d) (h : io P y z w = 0) :
    exchangePath P y z w ∈ TdHost.Omega ⊥ d := by
  obtain ⟨h1, h2⟩ := mem_omega_bot.1 hP
  refine mem_omega_bot.2 ⟨flip_packing h1 hyz w, fun u => ?_⟩
  rw [deg_flip h1 hyz, h, h2 u]
  simp

lemma not_mem_of_types {P : Finset (Finset (Fin N))} (hw : w ∈ typ P y z X 2)
    (hv : v ∈ typ P y z X (-2)) : v ∉ pathEnds P y z w := fun h => by
  have h1 : io P y z v = io P y z w := by rw [io, io, ends_congr h]
  rw [(mem_typ.1 hw).2, (mem_typ.1 hv).2] at h1
  norm_num at h1

/-- The packing after the flips of the paths of `w` and `v`. -/
noncomputable def flip2 (y z w v : Fin N) (P : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  exchangePath (exchangePath P y z w) y z v

lemma flip2_flip2 (hyz : y ≠ z) {P : Finset (Finset (Fin N))} (hP : IsPacking P) :
    flip2 y z v w (flip2 y z w v P) = P := by
  unfold flip2
  rw [flip_flip (flip_packing hP hyz w) hyz, flip_flip hP hyz]

lemma flip2_mem (hyz : y ≠ z) {P : Finset (Finset (Fin N))} (hP : P ∈ TdHost.Omega ⊥ d)
    (hw : w ∈ typ P y z X 2) (hv : v ∈ typ P y z X (-2)) :
    flip2 y z w v P ∈ TdHost.Omega ⊥ d ∧ w ∈ typ (flip2 y z w v P) y z X (-2) ∧
      v ∈ typ (flip2 y z w v P) y z X 2 := by
  obtain ⟨h1, h2⟩ := mem_omega_bot.1 hP
  have hn := not_mem_of_types hw hv
  obtain ⟨aw, iw⟩ := mem_typ.1 hw
  obtain ⟨av, iv⟩ := mem_typ.1 hv
  have h3 := flip_packing h1 hyz w
  have hn' : w ∉ pathEnds P y z v := fun h => hn (ends_comm av.1 h)
  have e1 : io (exchangePath P y z w) y z v = -2 := by
    rw [io_flip h1 hyz w av.1, ite_eq_right hn, iv]
  have e2 : io (exchangePath P y z w) y z w = -2 := by
    rw [io_flip h1 hyz w aw.1, ite_eq_left aw.1.self_mem, iw]
  refine ⟨mem_omega_bot.2 ⟨flip_packing h3 hyz v, fun u => ?_⟩, mem_typ.2 ⟨?_, ?_⟩, mem_typ.2 ⟨?_, ?_⟩⟩
  · rw [flip2, deg_flip h3 hyz, deg_flip h1 hyz, e1, iw, h2 u]
    split_ifs <;> ring
  · rw [flip2, act_flip h3 hyz, act_flip h1 hyz]; exact aw
  · rw [flip2, io_flip h3 hyz v ((isEnd_flip h1 hyz w w).2 aw.1), ends_flip h1 hyz, ite_eq_right hn', e2]
  · rw [flip2, act_flip h3 hyz, act_flip h1 hyz]; exact av
  · rw [flip2, io_flip h3 hyz v ((isEnd_flip h1 hyz w v).2 av.1), ends_flip h1 hyz,
      ite_eq_left av.1.self_mem, e1, neg_neg]

/-! ### Sums over marked packings -/

lemma sum_le_of_map {α : Type} {A A' : Finset α} {f g : α → α} {W W' : α → ℝ} (hm : ∀ a ∈ A, f a ∈ A')
    (hg : ∀ a ∈ A, g (f a) = a) (hW : ∀ a ∈ A, W a ≤ W' (f a)) (h0 : ∀ a ∈ A', 0 ≤ W' a) :
    ∑ a ∈ A, W a ≤ ∑ a ∈ A', W' a := by
  have hi : Set.InjOn f A := fun a ha b hb h => by rw [← hg a ha, ← hg b hb, h]
  calc _ ≤ ∑ a ∈ A, W' (f a) := sum_le_sum hW
    _ = ∑ a ∈ A.image f, W' a := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hm) fun a ha _ => h0 a ha

lemma sum_marked {α ι : Type} [Fintype ι] [DecidableEq ι] (O : Finset α) (W : α → ℝ) (S : α → Finset ι) :
    ∑ P ∈ O, W P * (S P).card = ∑ i, ∑ P ∈ O with i ∈ S P, W P := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- The ends of paths of type `0` that are uncovered with `s`. -/
noncomputable def mixed (P : Finset (Finset (Fin N))) (y z : Fin N) (X : Finset (Fin N)) (s : Fin N) :
    Finset (Fin N) :=
  univ.filter fun i => (Act P y z X i ∧ io P y z i = 0) ∧ lv P s i = 1

lemma mem_mixed {P : Finset (Finset (Fin N))} {s i : Fin N} :
    i ∈ mixed P y z X s ↔ (Act P y z X i ∧ io P y z i = 0) ∧ lv P s i = 1 := by simp [mixed]

/-- The row of `y` in terms of the row of `z` and the types of the ends. -/
lemma row_point {P : Finset (Finset (Fin N))} (hP : IsPacking P) (hyz : y ≠ z) (i : Fin N) :
    lv P y i ≤ lv P z i - ((if i ∈ mixed P y z X z then 1 else 0) + if i ∈ typ P y z X (-2) then 1 else 0) +
        ((if i ∈ mixed P y z X y then 1 else 0) + if i ∈ typ P y z X 2 then 1 else 0) +
        ((if i ∈ excl P y z X then 1 else 0) + if i = z then 1 else 0) ∧
      0 ≤ lv P z i - ((if i ∈ mixed P y z X z then 1 else 0) + if i ∈ typ P y z X (-2) then 1 else 0) := by
  have hz : (0 : ℝ) ≤ if i = z then 1 else 0 := by positivity
  by_cases he : IsEnd P y z i
  · by_cases ha : Act P y z X i
    · have h1 : i ∉ excl P y z X := fun h => (mem_filter.1 h).2.2 ha
      simp only [mem_mixed, mem_typ, ha, true_and, h1, ite_false]
      rcases io_spec hP hyz he with ⟨h2, h3, h4 | h4⟩ | ⟨h2, h3, h4 | h4⟩ <;>
        simp only [h2, h3, h4] <;> norm_num <;> exact hz
    · have h1 : i ∈ excl P y z X := mem_filter.2 ⟨mem_univ _, he, ha⟩
      simp only [mem_mixed, mem_typ, ha, false_and, h1, ite_false, ite_true]
      have := lv_nonneg (P := P) z i
      have := lv_le_one (P := P) y i
      constructor <;> linarith
  · have ha : ¬Act P y z X i := fun h => he h.1
    have h1 : i ∉ excl P y z X := fun h => he (mem_filter.1 h).2.1
    simp only [mem_mixed, mem_typ, ha, false_and, h1, ite_false]
    have h2 := lv_nonneg (P := P) z i
    refine ⟨?_, by linarith⟩
    by_cases a1 : i = y
    · rw [a1, lv_self]; rw [a1] at h2 hz; linarith
    by_cases a2 : i = z
    · rw [ite_eq_left a2]; have := lv_le_one (P := P) y i; linarith
    · rw [eq_of_not_isEnd a1 a2 he]; linarith

/-- The rows of `y` and `z` in a set `T`. -/
lemma row_sum {P : Finset (Finset (Fin N))} (hP : IsPacking P) (hyz : y ≠ z) (T : Finset (Fin N)) :
    ∑ i ∈ T, lv P y i ≤ ∑ i ∈ T, lv P z i - (((T ∩ mixed P y z X z).card : ℝ) + (T ∩ typ P y z X (-2)).card) +
        ((T ∩ mixed P y z X y).card + (T ∩ typ P y z X 2).card) + (2 * X.card + 1) ∧
      0 ≤ ∑ i ∈ T, lv P z i - (((T ∩ mixed P y z X z).card : ℝ) + (T ∩ typ P y z X (-2)).card) := by
  have hc : ∀ S : Finset (Fin N), ∑ i ∈ T, (if i ∈ S then (1 : ℝ) else 0) = (T ∩ S).card := fun S => by
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
  have h1 := sum_le_sum fun i (_ : i ∈ T) => (row_point (X := X) hP hyz i).1
  have h2 := sum_nonneg fun i (_ : i ∈ T) => (row_point (X := X) hP hyz i).2
  simp only [sum_add_distrib, sum_sub_distrib, hc] at h1 h2
  have h3 : ((T ∩ excl P y z X).card : ℝ) ≤ 2 * X.card := by
    exact_mod_cast (card_le_card inter_subset_right).trans (card_excl_le hP hyz X)
  have h4 : ∑ i ∈ T, (if i = z then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  exact ⟨by linarith, h2⟩

/-! ### The comparison -/

/-- A statistic that changes by at most `8`, and a set that does not change, under a flip of a path that avoids `X`. -/
structure FlipStable (y z : Fin N) (X : Finset (Fin N)) (Y : Finset (Finset (Fin N)) → ℝ)
    (T : Finset (Finset (Fin N)) → Finset (Fin N)) : Prop where
  stat : ∀ P, IsPacking P → ∀ w, Act P y z X w → |Y (exchangePath P y z w) - Y P| ≤ 8
  set : ∀ P, IsPacking P → ∀ w, Act P y z X w → T (exchangePath P y z w) = T P

variable {Y : Finset (Finset (Fin N)) → ℝ} {T : Finset (Finset (Fin N)) → Finset (Fin N)}

lemma exp_change {t a b B : ℝ} (h : |a - b| ≤ B) : Real.exp (t * b) ≤ Real.exp (B * |t|) * Real.exp (t * a) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : t * b - t * a ≤ |t| * |a - b| := by
    rw [← abs_mul, ← mul_sub, ← neg_sub a b, mul_neg]; exact neg_le_abs _
  have h2 := mul_le_mul_of_nonneg_left h (abs_nonneg t)
  linarith

lemma FlipStable.flip2 (H : FlipStable y z X Y T) (hyz : y ≠ z) {P : Finset (Finset (Fin N))} (hP : IsPacking P)
    (hw : w ∈ typ P y z X 2) (hv : v ∈ typ P y z X (-2)) :
    |Y (flip2 y z w v P) - Y P| ≤ 16 ∧ T (flip2 y z w v P) = T P ∧
      hom (flip2 y z w v P) y z X = hom P y z X ∧ exSum (flip2 y z w v P) y z X = exSum P y z X := by
  have aw := (mem_typ.1 hw).1
  have h3 := flip_packing hP hyz w
  have av := (act_flip hP hyz w (X := X) v).2 (mem_typ.1 hv).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := H.stat P hP w aw
    have h2 := H.stat _ h3 v av
    unfold TdEmpty.flip2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · unfold TdEmpty.flip2; rw [H.set _ h3 v av, H.set P hP w aw]
  · unfold TdEmpty.flip2; rw [hom_flip h3 hyz v, hom_flip hP hyz w]
  · unfold TdEmpty.flip2; rw [exSum_flip h3 hyz v av, exSum_flip hP hyz w aw]

variable (H : FlipStable y z X Y T) (hyz : y ≠ z) (t : ℝ)
include H hyz

/-- The paths of type `0`. -/
lemma compare_mixed : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ mixed P y z X y).card ≤
    Real.exp (8 * |t|) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ mixed P y z X z).card := by
  rw [sum_marked, sum_marked, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_sum]
  refine sum_le_of_map (f := fun P => exchangePath P y z w) (g := fun P => exchangePath P y z w)
    (fun P hP => ?_) (fun P hP => ?_) (fun P hP => ?_) fun P _ => by positivity
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    obtain ⟨h3, h4⟩ := mem_inter.1 h2
    obtain ⟨⟨h5, h6⟩, h7⟩ := mem_mixed.1 h4
    have hp := (mem_omega_bot.1 h1).1
    refine mem_filter.2 ⟨flip_zero hyz h1 h6, mem_inter.2 ⟨?_, mem_mixed.2 ⟨⟨?_, ?_⟩, ?_⟩⟩⟩
    · rw [H.set P hp w h5]; exact h3
    · rw [act_flip hp hyz]; exact h5
    · rw [io_flip hp hyz w h5.1, h6]; simp
    · rw [lv_congr (flip_adj_z hp hyz w h5.1.self_mem)]; exact h7
  · exact flip_flip (mem_omega_bot.1 (mem_filter.1 hP).1).1 hyz w
  · obtain ⟨h1, h2⟩ := mem_filter.1 hP
    exact exp_change (H.stat P (mem_omega_bot.1 h1).1 w (mem_mixed.1 (mem_inter.1 h2).2).1.1)

/-- The paths of the types `+` and `-`. -/
lemma compare_hom : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ typ P y z X 2).card ≤
    Real.exp (16 * |t|) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ typ P y z X (-2)).card +
      (|(d y : ℝ) - d z| + 2 * X.card) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) := by
  set m : Finset (Finset (Fin N)) → ℝ := fun P =>
    (hom P y z X + |(d y : ℝ) - d z - exSum P y z X|) / 2 with hm
  have hbal : ∀ P ∈ TdHost.Omega ⊥ d, ((typ P y z X 2).card : ℝ) ≤ m P ∧ ((typ P y z X (-2)).card : ℝ) ≤ m P ∧
      m P - (typ P y z X (-2)).card ≤ |(d y : ℝ) - d z| + 2 * X.card := by
    intro P hP
    obtain ⟨h1, h2⟩ := mem_omega_bot.1 hP
    have h3 := card_types h1 hyz X
    have h4 := imbalance h1 hyz X
    rw [h2, h2] at h4
    have h5 := abs_exSum_le h1 hyz X
    have h6 := le_abs_self ((d y : ℝ) - d z - exSum P y z X)
    have h7 := neg_abs_le ((d y : ℝ) - d z - exSum P y z X)
    have h8 := abs_sub ((d y : ℝ) - d z) (exSum P y z X)
    simp only [hm]
    refine ⟨by linarith, by linarith, by linarith⟩
  -- the double flips
  have key : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P *
      ((T P ∩ typ P y z X 2) ×ˢ typ P y z X (-2)).card ≤ Real.exp (16 * |t|) *
        ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P *
          (typ P y z X 2 ×ˢ (T P ∩ typ P y z X (-2))).card := by
    have hswap : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P *
          (typ P y z X 2 ×ˢ (T P ∩ typ P y z X (-2))).card =
        ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P *
          ((T P ∩ typ P y z X (-2)) ×ˢ typ P y z X 2).card :=
      sum_congr rfl fun P _ => by rw [card_product, card_product, mul_comm (typ P y z X 2).card]
    rw [hswap, sum_marked, sum_marked, mul_sum]
    refine sum_le_sum fun ⟨w, v⟩ _ => ?_
    rw [mul_sum]
    have hm0 : ∀ P, 0 ≤ m P := fun P => by simp only [hm]; positivity
    refine sum_le_of_map (f := flip2 y z w v) (g := flip2 y z v w)
      (fun P hP => ?_) (fun P hP => ?_) (fun P hP => ?_) fun P _ =>
        mul_nonneg (by positivity) (div_nonneg (by positivity) (hm0 P))
    all_goals
      obtain ⟨h1, h2⟩ := mem_filter.1 hP
      obtain ⟨h3, h4⟩ := mem_product.1 h2
      obtain ⟨h5, h6⟩ := mem_inter.1 h3
      have hp := (mem_omega_bot.1 h1).1
      obtain ⟨a1, a2, a3, a4⟩ := H.flip2 hyz hp h6 h4
      obtain ⟨b1, b2, b3⟩ := flip2_mem hyz h1 h6 h4
    · exact mem_filter.2 ⟨b1, mem_product.2 ⟨mem_inter.2 ⟨by rw [a2]; exact h5, b2⟩, b3⟩⟩
    · exact flip2_flip2 hyz hp
    · have h7 : m (flip2 y z w v P) = m P := by simp only [hm, a3, a4]
      rw [h7, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_change a1) (hm0 P)
  have h1 : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ typ P y z X 2).card ≤
      ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P * ((T P ∩ typ P y z X 2) ×ˢ typ P y z X (-2)).card +
        (|(d y : ℝ) - d z| + 2 * X.card) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun P hP => ?_
    obtain ⟨c1, c2, c3⟩ := hbal P hP
    have c4 : ((T P ∩ typ P y z X 2).card : ℝ) ≤ (typ P y z X 2).card := by
      exact_mod_cast card_le_card inter_subset_right
    have he := Real.exp_pos (t * Y P)
    set p : ℝ := ((T P ∩ typ P y z X 2).card : ℝ) with hp
    set q : ℝ := ((typ P y z X (-2)).card : ℝ) with hq
    have hp0 : 0 ≤ p := Nat.cast_nonneg _
    rw [card_product]
    push_cast
    rw [← hp, ← hq]
    rcases (hp0.trans (c4.trans c1)).eq_or_lt with h0 | h0
    · have : p = 0 := le_antisymm (h0 ▸ c4.trans c1) hp0
      rw [this]
      have : 0 ≤ (|(d y : ℝ) - d z| + 2 * X.card) * Real.exp (t * Y P) := by positivity
      simp only [mul_zero, zero_mul, zero_add]
      exact this
    · have e1 : Real.exp (t * Y P) * p = Real.exp (t * Y P) / m P * (p * q) +
          (m P - q) * (p / m P) * Real.exp (t * Y P) := by field_simp; ring
      rw [e1]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he.le)
      exact (mul_le_of_le_one_right (by linarith) ((div_le_one h0).2 (c4.trans c1))).trans c3
  have h2 : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) / m P *
      (typ P y z X 2 ×ˢ (T P ∩ typ P y z X (-2))).card ≤
        ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * (T P ∩ typ P y z X (-2)).card := by
    refine sum_le_sum fun P hP => ?_
    obtain ⟨c1, -, -⟩ := hbal P hP
    have hp0 : (0 : ℝ) ≤ (typ P y z X 2).card := Nat.cast_nonneg _
    rw [card_product]
    push_cast
    rcases (hp0.trans c1).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, zero_mul]; positivity
    · rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left c1 (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (16 * |t|)).le
  linarith

/-- **The comparison of two rows**, (3.13), for the law with density proportional to `exp (t Y)`. -/
theorem row_compare : ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * ∑ i ∈ T P, lv P y i ≤
    Real.exp (16 * |t|) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) * ∑ i ∈ T P, lv P z i +
      (|(d y : ℝ) - d z| + 4 * X.card + 1) * ∑ P ∈ TdHost.Omega ⊥ d, Real.exp (t * Y P) := by
  have h1 := compare_mixed (d := d) H hyz t
  have h2 := compare_hom (d := d) H hyz t
  have hE : Real.exp (8 * |t|) ≤ Real.exp (16 * |t|) :=
    Real.exp_le_exp.2 (by linarith [abs_nonneg t])
  have hE1 : 1 ≤ Real.exp (16 * |t|) := Real.one_le_exp (by positivity)
  set E := Real.exp (16 * |t|) with hEd
  set O : Finset (Finset (Finset (Fin N))) := TdHost.Omega ⊥ d with hO
  have h3 : ∑ P ∈ O, Real.exp (t * Y P) * ∑ i ∈ T P, lv P y i ≤
      ∑ P ∈ O, Real.exp (t * Y P) * (∑ i ∈ T P, lv P z i -
        (((T P ∩ mixed P y z X z).card : ℝ) + (T P ∩ typ P y z X (-2)).card)) +
      (∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ mixed P y z X y).card +
        ∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ typ P y z X 2).card) +
      (2 * X.card + 1) * ∑ P ∈ O, Real.exp (t * Y P) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun P hP => ?_
    have h4 := mul_le_mul_of_nonneg_left
      (row_sum (X := X) (mem_omega_bot.1 hP).1 hyz (T P)).1 (Real.exp_pos (t * Y P)).le
    linarith
  have h5 : 0 ≤ ∑ P ∈ O, Real.exp (t * Y P) * (∑ i ∈ T P, lv P z i -
      (((T P ∩ mixed P y z X z).card : ℝ) + (T P ∩ typ P y z X (-2)).card)) :=
    sum_nonneg fun P hP => mul_nonneg (Real.exp_pos _).le (row_sum (mem_omega_bot.1 hP).1 hyz (T P)).2
  have h6 : ∑ P ∈ O, Real.exp (t * Y P) * (∑ i ∈ T P, lv P z i -
      (((T P ∩ mixed P y z X z).card : ℝ) + (T P ∩ typ P y z X (-2)).card)) =
      ∑ P ∈ O, Real.exp (t * Y P) * ∑ i ∈ T P, lv P z i -
        (∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ mixed P y z X z).card +
          ∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ typ P y z X (-2)).card) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun P _ => by ring
  have h7 := le_mul_of_one_le_left h5 hE1
  have h8 : Real.exp (8 * |t|) * ∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ mixed P y z X z).card ≤
      E * ∑ P ∈ O, Real.exp (t * Y P) * (T P ∩ mixed P y z X z).card :=
    mul_le_mul_of_nonneg_right hE (sum_nonneg fun P _ => by positivity)
  rw [h6, mul_sub, mul_add] at h7
  rw [h6] at h3
  linarith

end TdEmpty

end
