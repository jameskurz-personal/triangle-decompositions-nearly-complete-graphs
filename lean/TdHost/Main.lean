module

public import TdHost.PalomarDefs
public import TdHost.Defs
public import TdHost.AllTests
public import TdHost.Removal.Connected
public import TdHost.Evaluation
public import TdHost.Regular.Mean
public import TdHost.Applications

/-!
# The main theorems

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.

The ten main statements of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*, without
hypotheses and in the form of the Palomar specification.

* `testsInput`, `lawInput`, `allTestsSwitchInput`, `removalInput` are the inputs of Section 10. They come from Sections
  3, 4, 7 and 8.
* `proposition_9_1` is Proposition 9.1 without its input.
* The bridge lemmas compare the definitions of `TdHost.Applications` and `TdHost.Regular.Mean` with those of
  `PalomarTdHost`.
* `uniform` turns a limit along a filter into one error sequence. Every index set is finite for fixed `n`.
-/

@[expose] public section
noncomputable section
namespace TdHost.Main

open Filter Topology Finset
open scoped Classical

/-! ### The inputs of Section 10 -/

/-- Lemma 3.3 for the empty graph. -/
theorem testsInput : Pinning.EmptyTestsInput := AllTests.empty_tests_input

/-- Theorem 4.1 for the empty graph. -/
theorem lawInput : Pinning.EmptyLocalLawInput := AllTests.empty_local_law_input

/-- Corollary 7.6. -/
theorem allTestsSwitchInput : Reserve.AllTestsSwitchInput := ⟨AllTests.switch_input⟩

/-- The factors of Proposition 8.1 in Sections 8 and 10 agree. -/
lemma factor_eq {N : ℕ} (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) :
    Removal.factor G d = Evaluation.removalFactor G d := by
  have e : Removal.M G = Evaluation.edges G := by
    unfold Removal.M Evaluation.edges
    congr!
  unfold Removal.factor Removal.main Removal.exponent Evaluation.removalFactor Evaluation.removalExponent
    Removal.wedges
  rw [e, Fintype.card_fin]
  rfl

/-- Proposition 8.1. -/
theorem removalInput : Evaluation.RemovalInput where
  bound := by
    intro κ c C h1 h2 h3 h4 A ω hω ε hε
    obtain ⟨N₀, h⟩ := Removal.removal κ c C h1 h2 h3 h4 A ω hω ε hε
    refine ⟨N₀, fun N hN k hk G d a b p q r => ?_⟩
    obtain ⟨u, v, θ, hθ, e⟩ := h N hN k hk G d a b p q r
    exact ⟨u, v, θ, hθ, by rw [← factor_eq]; exact e⟩

/-- **Proposition 9.1**, without hypotheses. -/
theorem proposition_9_1 {κ c : ℝ} (hκ : 0 < κ) (hu : κ < 1 / 100) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Reserve.Scale κ c n k → ∀ F : SimpleGraph (Fin n),
      PalomarTdHost.IsDivisible F → maxForbDeg F ≤ k →
        |Reserve.scaled F k - Reserve.reserveSum F k| ≤ ε * Reserve.reserveSum F k :=
  Reserve.proposition_9_1 allTestsSwitchInput hκ hu hc he

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 (i).** -/
theorem main_thm_1_1_i (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), PalomarTdHost.IsDivisible F →
        (PalomarTdHost.maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        |(PalomarTdHost.tdCount (PalomarTdHost.forbComplement F) : ℝ) /
          (PalomarTdHost.calA F * Real.exp (-(PalomarTdHost.t3 F : ℝ) / n)) - 1| ≤ ε n :=
  PalomarTdHost.main_thm_1_1_i_of_inputs testsInput lawInput allTestsSwitchInput removalInput α hα₀ hα

/-- **Theorem 1.1 (ii).** -/
theorem main_thm_1_1_ii (α C : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 200) (hC : 0 ≤ C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), PalomarTdHost.IsDivisible F →
        (PalomarTdHost.maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        (PalomarTdHost.maxDeg F : ℝ) - PalomarTdHost.minDeg F ≤ C →
        |(PalomarTdHost.tdCount (PalomarTdHost.forbComplement F) : ℝ) /
          (PalomarTdHost.calA F * Real.exp (-(PalomarTdHost.t3 F : ℝ) / n)) - 1| ≤ ε n :=
  PalomarTdHost.main_thm_1_1_ii_of_inputs testsInput lawInput allTestsSwitchInput removalInput α C hα₀ hα hC

/-! ### One error sequence -/

/-- A limit along all instances, with `n → ∞`, gives one error sequence, if there are finitely many instances for
every `n`. -/
theorem uniform {X : ℕ → Type} [∀ n, Finite (X n)] (r : (Σ n, X n) → ℝ)
    (h : Tendsto r (comap Sigma.fst atTop) (𝓝 1)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n (x : X n), |r ⟨n, x⟩ - 1| ≤ δ n := by
  refine ⟨fun n => ⨆ x : X n, |r ⟨n, x⟩ - 1|, ?_, fun n x =>
    le_ciSup (f := fun x : X n => |r ⟨n, x⟩ - 1|) (Set.finite_range _).bddAbove x⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_comap.1 (Metric.tendsto_nhds.1 h (ε / 2) (by positivity))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (Real.iSup_le (fun x => ?_) (by positivity)) (half_lt_self hε)
  exact (hn ⟨n, x⟩ rfl).le

/-- An estimate for large `n` gives one error sequence for all `n`. -/
theorem uniform_of_eventually {X : ℕ → Type} [∀ n, Finite (X n)] (r : ∀ n, X n → ℝ) {δ : ℕ → ℝ}
    (t : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ n in atTop, ∀ x : X n, |r n x - 1| ≤ δ n) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n (x : X n), |r n x - 1| ≤ ε n := by
  refine uniform (fun i : Σ n, X n => r i.1 i.2) (tends_one (t.comp tendsto_comap) ?_)
  exact (tendsto_comap.eventually h).mono fun i hi => hi i.2

/-- The degrees `f ≤ x` with a further property. -/
abbrev Upto (x : ℝ) (p : ℕ → Prop) := {f : ℕ // (f : ℝ) ≤ x ∧ p f}

instance (x : ℝ) (p : ℕ → Prop) : Finite (Upto x p) :=
  Set.Finite.to_subtype (s := {f : ℕ | (f : ℝ) ≤ x ∧ p f})
    ((Set.finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.1)

lemma rpow_mono (n : ℕ) (α : ℝ) : (n : ℝ) ^ α ≤ (n : ℝ) ^ max α 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases le_total α 0 with h | h
    · rw [max_eq_right h, Real.rpow_zero, Nat.cast_zero]
      exact Real.zero_rpow_le_one α
    · rw [max_eq_left h]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left _ _)

/-! ### The bridge between the definitions -/

section Bridge

variable {n f : ℕ}

lemma deg_eq (G : Graph n) (v : Fin n) : deg G v = PalomarTdHost.vdeg G v := by
  unfold deg PalomarTdHost.vdeg
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

lemma regular_iff {G : Graph n} : Regular G f ↔ ∀ v, PalomarTdHost.vdeg G v = f := by
  simp only [Regular, deg_eq]

lemma packing_iff {Q : Blocks n} : IsPartialSTS Q ↔ PalomarTdHost.IsPartialSTS Q :=
  (isPartialSTS_iff (Q := Q)).symm

lemma decomp_iff {G : Graph n} {Q : Blocks n} : IsTriangleDecomp G Q ↔ PalomarTdHost.IsTriangleDecomp G Q := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, fun b hb u hu v hv huv => covered_adj.2 ⟨huv, b, hb, hu, hv⟩, fun u v huv => ?_⟩
    obtain ⟨ne, b, hb, hu, hv⟩ := covered_adj.1 huv
    exact ⟨b, ⟨hb, hu, hv⟩, fun c hc => p.2 u v ne c hc.1 b hb hc.2.1 hc.2.2 hu hv⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun u v ne b hb c hc hu hv hu' hv' =>
      (h3 u v (h2 b hb u hu v hv ne)).unique ⟨hb, hu, hv⟩ ⟨hc, hu', hv'⟩⟩, ?_⟩
    ext u v
    rw [covered_adj]
    constructor
    · rintro ⟨ne, b, hb, hu, hv⟩
      exact h2 b hb u hu v hv ne
    · intro h
      obtain ⟨b, hb, -⟩ := h3 u v h
      exact ⟨h.ne, b, hb⟩

lemma td_eq (G : Graph n) : tdCount G = PalomarTdHost.tdCount G := by
  rw [tdCount, PalomarTdHost.tdCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => decomp_iff)

lemma covered_eq (Q : Blocks n) : covered Q = PalomarTdHost.coverGraph Q := by
  ext u v
  exact covered_adj

lemma vol_eq (G : Graph n) : vol G = 2 * PalomarTdHost.edgeCount G := by
  rw [← sum_vdeg]
  exact sum_congr rfl fun v _ => deg_eq G v

lemma edges_eq (G : Graph n) : edges G = PalomarTdHost.edgeCount G := by
  rw [edges, vol_eq]; push_cast; ring

/-- The ordered triangles at `x` are the ordered pairs of neighbours. Every triangle is counted six times. -/
lemma sum_rooted (G : Graph n) : ∑ x, rooted G x = 6 * PalomarTdHost.t3 G := by
  let T := univ.filter fun p : Fin n × Fin n × Fin n => G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2
  let S := (univ.powersetCard 3).filter fun T : Finset (Fin n) => ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v
  have e1 : ∑ x, rooted G x = T.card := by
    rw [← Switch.ordered_tri, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    exact if_congr Iff.rfl rfl rfl
  have e2 : PalomarTdHost.t3 G = S.card := by
    unfold PalomarTdHost.t3
    congr!
  have maps : ∀ p ∈ T, ({p.1, p.2.1, p.2.2} : Finset (Fin n)) ∈ S := by
    rintro ⟨x, y, z⟩ hp
    obtain ⟨a, b, c⟩ := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_eq_three.2 ⟨x, y, z, a.ne, b.ne, c.ne, rfl⟩⟩, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) h <;>
      first | exact absurd rfl h | assumption | exact a.symm | exact b.symm | exact c.symm
  rw [e1, e2, card_eq_sum_card_fiberwise maps, sum_const_nat (m := 6), mul_comm]
  intro B hB
  obtain ⟨hB, hG⟩ := mem_filter.1 hB
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hB).2
  have a : G.Adj x y := hG x (by simp) y (by simp) hxy
  have b : G.Adj x z := hG x (by simp) z (by simp) hxz
  have c : G.Adj y z := hG y (by simp) z (by simp) hyz
  have e : (T.filter fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {x, y, z}) =
      {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
    ext ⟨u, v, w⟩
    simp only [T, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      have hu : u ∈ ({x, y, z} : Finset (Fin n)) := h ▸ (by simp)
      have hv : v ∈ ({x, y, z} : Finset (Fin n)) := h ▸ (by simp)
      have hw : w ∈ ({x, y, z} : Finset (Fin n)) := h ▸ (by simp)
      have n1 := h1.ne
      have n2 := h2.ne
      have n3 := h3.ne
      simp only [mem_insert, mem_singleton] at hu hv hw
      grind
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨a, b, c⟩, rfl⟩
      · exact ⟨⟨b, a, c.symm⟩, by ext; simp; tauto⟩
      · exact ⟨⟨a.symm, c, b⟩, by ext; simp; tauto⟩
      · exact ⟨⟨c, a.symm, b.symm⟩, by ext; simp; tauto⟩
      · exact ⟨⟨b.symm, c.symm, a⟩, by ext; simp; tauto⟩
      · exact ⟨⟨c.symm, b.symm, a.symm⟩, by ext; simp; tauto⟩
  rw [e]
  have h1 := hxy.symm
  have h2 := hxz.symm
  have h3 := hyz.symm
  simp [card_insert_of_notMem, hxy, hxz, hyz, h1, h2, h3]

lemma t₃_eq (G : Graph n) : t₃ G = PalomarTdHost.t3 G := by
  rw [t₃, sum_rooted]; push_cast; ring

lemma mainLog_eq (n : ℕ) :
    StsV4.Ledger.mainLog n = PalomarTdHost.mainL n + PalomarTdHost.cLin * n + PalomarTdHost.cZero := by
  unfold StsV4.Ledger.mainLog PalomarTdHost.mainL PalomarTdHost.cLin PalomarTdHost.cZero
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

lemma calA_eq (G : Graph n) : calA G = PalomarTdHost.calA G := by
  unfold calA PalomarTdHost.calA
  rw [mainLog_eq, edges_eq]
  simp only [deg_eq]
  congr 1
  ring

lemma model_eq (G : Graph n) :
    model G = PalomarTdHost.calA G * Real.exp (-(PalomarTdHost.t3 G : ℝ) / n) := by
  rw [model, calA_eq, t₃_eq]

lemma calAReg_eq (n f : ℕ) : calAReg n f = PalomarTdHost.calAReg n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold calAReg PalomarTdHost.calAReg
    rw [mainLog_eq, PalomarTdHost.mainL, PalomarTdHost.cZero, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, neg_zero, Real.rpow_zero, Real.exp_zero, mul_one,
      zero_add, sub_zero, ← Real.exp_add]
    congr 1
    ring
  · rw [calAReg_closed hn]
    unfold PalomarTdHost.calAReg PalomarTdHost.cLin
    rw [show -(n : ℝ) * f / 6 = -((n : ℝ) * f / 6) by ring]

lemma div_iff {n f : ℕ} : DivReg n f ↔ PalomarTdHost.DivRegular n f := Iff.rfl

lemma divisible_of {G : Graph n} (h : Divisible G) : PalomarTdHost.IsDivisible G := by
  refine ⟨fun v => by rw [← deg_eq]; exact h.1 v, ?_⟩
  have h1 := h.2
  have h2 := Nat.choose_two_right n
  have h3 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rw [vol_eq] at h1
  omega

lemma maxDeg_le {G : Graph n} {α : ℝ} (h : Small G α) : (PalomarTdHost.maxDeg G : ℝ) ≤ (n : ℝ) ^ α := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ α := by positivity
  rw [maxDeg_eq]
  refine le_trans ?_ (Nat.floor_le h0)
  exact_mod_cast maxForbDeg_le_iff.2 fun v => Nat.le_floor (by rw [← vdeg_eq, ← deg_eq]; exact h v)

lemma spread_le {G : Graph n} {C : ℝ} (hC : 0 ≤ C) (h : Spread G C) :
    (PalomarTdHost.maxDeg G : ℝ) - PalomarTdHost.minDeg G ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : PalomarTdHost.maxDeg G = 0 := by
      rw [maxDeg_eq, ← Nat.le_zero, maxForbDeg_le_iff]
      exact fun v => v.elim0
    rw [h0, Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (PalomarTdHost.minDeg G)]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have h1 := h u v
    rw [deg_eq, deg_eq] at h1
    have e1 : PalomarTdHost.maxDeg G = PalomarTdHost.vdeg G u := by
      unfold PalomarTdHost.maxDeg PalomarTdHost.vdeg; convert hu
    have e2 : PalomarTdHost.minDeg G = PalomarTdHost.vdeg G v := by
      unfold PalomarTdHost.minDeg PalomarTdHost.vdeg; convert hv
    rw [e1, e2]
    linarith

end Bridge

/-- Theorem 1.1 (i) in the form of Section 12. -/
theorem mainI : MainI where
  bound := by
    intro α h0 h1
    obtain ⟨δ, t, h⟩ := main_thm_1_1_i α h0 h1
    refine ⟨δ, t, fun n G hd hs => ?_⟩
    rw [Estimate, model_eq, td_eq]
    exact h n G (divisible_of hd) (maxDeg_le hs)

/-- Theorem 1.1 (ii) in the form of Sections 11 and 12. -/
theorem mainII : MainII where
  bound := by
    intro α C h0 h1 hC
    obtain ⟨δ, t, h⟩ := main_thm_1_1_ii α C h0 h1 hC
    refine ⟨δ, t, fun n G hd hs hC' => ?_⟩
    rw [Estimate, model_eq, td_eq]
    exact h n G (divisible_of hd) (maxDeg_le hs) (spread_le hC hC')

/-- The input of Section 11 for regular forbidden graphs. -/
theorem regularInput : RegularInput := RegularInput.ofMainII mainII

/-! ### Corollary 1.2 -/

/-- **Corollary 1.2.** -/
theorem cor_1_2_regular (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n f : ℕ, (f : ℝ) ≤ (n : ℝ) ^ α → PalomarTdHost.DivRegular n f → ∀ F : PalomarTdHost.regGraphs n f,
        |(PalomarTdHost.tdCount (PalomarTdHost.forbComplement F.1) : ℝ) /
          (PalomarTdHost.calAReg n f * Real.exp (-(PalomarTdHost.t3 F.1 : ℝ) / n)) - 1| ≤ ε n := by
  obtain ⟨δ, t, h⟩ := TdHost.cor_1_2_regular mainII (le_max_right α 0) (max_lt hα (by norm_num))
  let X (n : ℕ) := Σ f : Upto ((n : ℝ) ^ α) (PalomarTdHost.DivRegular n), PalomarTdHost.regGraphs n f.1
  obtain ⟨ε, e, g⟩ := uniform_of_eventually (X := X)
    (fun n x => (PalomarTdHost.tdCount (PalomarTdHost.forbComplement x.2.1) : ℝ) /
      (PalomarTdHost.calAReg n x.1.1 * Real.exp (-(PalomarTdHost.t3 x.2.1 : ℝ) / n))) t (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rintro ⟨⟨f, hf, hd⟩, F⟩
    have := h n f hn hd (hf.trans (rpow_mono n α)) F.1 (regular_iff.2 F.2)
    rw [td_eq, calAReg_eq, t₃_eq] at this
    exact this)
  exact ⟨ε, e, fun n f hf hd F => g n ⟨⟨f, hf, hd⟩, F⟩⟩

/-! ### Theorem 1.3 -/

section Mean

/-- The regular graphs of the two files. -/
def regEquiv (n f : ℕ) : Reg n f ≃ PalomarTdHost.regGraphs n f := Equiv.subtypeEquivRight fun _ => regular_iff

lemma graphCount_eq (n f : ℕ) : graphCount n f = Fintype.card (PalomarTdHost.regGraphs n f) := by
  rw [graphCount, Nat.card_congr (regEquiv n f), Nat.card_eq_fintype_card]

lemma mean_eq (n f : ℕ) : meanTD n f = PalomarTdHost.meanTd n f := by
  rw [meanTD, PalomarTdHost.meanTd, graphCount_eq]
  congr 1
  refine Fintype.sum_equiv (regEquiv n f) _ _ fun G => ?_
  rw [td_eq]
  rfl

lemma packingTerm_eq (n f : ℕ) : packingTerm n f = PalomarTdHost.averageTerm n f := by
  unfold packingTerm PalomarTdHost.averageTerm Evaluation.coeff Evaluation.level PalomarTdHost.doubleFact
  rw [partialStsCount_eq_palomar]
  ring

/-- **Theorem 1.3 (a).** -/
theorem thm_1_3_a_mean (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → PalomarTdHost.DivRegular n f →
        |PalomarTdHost.meanTd n f / PalomarTdHost.calAReg n f - 1| ≤ δ n := by
  let X (n : ℕ) := Upto ((n : ℝ) ^ (1 / 3 - ε)) fun f => 1 ≤ f ∧ PalomarTdHost.DivRegular n f
  have t := TdHost.thm_1_3_a regularInput AllTests.pinning_input (ι := Σ n, X n) (l := comap Sigma.fst atTop)
    (n := Sigma.fst) (f := fun i => i.2.1) hε tendsto_comap
    (Eventually.of_forall fun i => ⟨i.2.2.2.2, i.2.2.2.1, i.2.2.1⟩)
  simp only [mean_eq, calAReg_eq] at t
  obtain ⟨δ, d, h⟩ := uniform (X := X) _ t
  exact ⟨δ, d, fun n f h1 h2 h3 => h n ⟨f, h2, h1, h3⟩⟩

/-- **Theorem 1.3 (b).** -/
theorem thm_1_3_b_compare (ε κ₀ : ℝ) (hε : 0 < ε) (hκ₀ : 0 < κ₀) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ n f : ℕ, (n : ℝ) ^ κ₀ ≤ f → (f : ℝ) ≤ (n : ℝ) ^ (1 / 3 - ε) → PalomarTdHost.DivRegular n f →
        |PalomarTdHost.calAReg n f / PalomarTdHost.averageTerm n f - 1| ≤ δ n := by
  let X (n : ℕ) := Upto ((n : ℝ) ^ (1 / 3 - ε)) fun f => (n : ℝ) ^ κ₀ ≤ f ∧ PalomarTdHost.DivRegular n f
  have t := TdHost.thm_1_3_b (ι := Σ n, X n) (l := comap Sigma.fst atTop)
    (n := Sigma.fst) (f := fun i => i.2.1) hκ₀ hε tendsto_comap
    (Eventually.of_forall fun i => ⟨i.2.2.2.2, i.2.2.2.1, i.2.2.1⟩)
  simp only [packingTerm_eq, calAReg_eq] at t
  obtain ⟨δ, d, h⟩ := uniform (X := X) _ t
  exact ⟨δ, d, fun n f h1 h2 h3 => h n ⟨f, h2, h1, h3⟩⟩

lemma cube_le {n f : ℕ} {α : ℝ} (hα : α < 1 / 200) (hn : 1 ≤ n) (h : (f : ℝ) ≤ (n : ℝ) ^ α) : f ^ 3 ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (f : ℝ) ^ 3 ≤ n := calc
    (f : ℝ) ^ 3 ≤ ((n : ℝ) ^ α) ^ 3 := by gcongr
    _ = (n : ℝ) ^ (α * (3 : ℕ)) := (Real.rpow_mul_natCast (by positivity) _ _).symm
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
    _ = n := Real.rpow_one _
  exact_mod_cast h2

/-- **Theorem 1.3 (c).** -/
theorem thm_1_3_c_typical (α : ℝ) (hα : α < 1 / 200) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → PalomarTdHost.DivRegular n f →
      ∀ η : ℝ, 0 < η →
      (Nat.card {F : PalomarTdHost.regGraphs n f // ¬(PalomarTdHost.t3 F.1 : ℝ) ≤ η * n} : ℝ) ≤
        4 / 3 * (f : ℝ) ^ 3 / (n * η) * Fintype.card (PalomarTdHost.regGraphs n f)) ∧
    ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ n f : ℕ, 1 ≤ f → (f : ℝ) ≤ (n : ℝ) ^ α → PalomarTdHost.DivRegular n f →
          ∀ F : PalomarTdHost.regGraphs n f, (PalomarTdHost.t3 F.1 : ℝ) ≤ η n * n →
          |(PalomarTdHost.tdCount (PalomarTdHost.forbComplement F.1) : ℝ) / PalomarTdHost.calAReg n f - 1| ≤
            δ n := by
  constructor
  · refine ⟨64, fun n hn f h1 h2 _ η hη => ?_⟩
    have h := thm_1_3_c_markov hn h1 (cube_le hα (by omega) h2) hη
    have e : Nat.card {F : PalomarTdHost.regGraphs n f // ¬(PalomarTdHost.t3 F.1 : ℝ) ≤ η * n} =
        (univ.filter fun G : Reg n f => η * n < t₃ G.val).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine (Nat.card_congr ((regEquiv n f).subtypeEquiv fun G => ?_)).symm
      rw [t₃_eq, not_le]
      rfl
    rw [exceptional, ← e, graphCount_eq] at h
    rcases Nat.eq_zero_or_pos (Fintype.card (PalomarTdHost.regGraphs n f)) with h0 | h0
    · have : IsEmpty (PalomarTdHost.regGraphs n f) := Fintype.card_eq_zero_iff.1 h0
      simp
    · exact (div_le_iff₀ (by exact_mod_cast h0)).1 h
  · intro η _ hη
    let X (n : ℕ) := Σ f : Upto ((n : ℝ) ^ α) (PalomarTdHost.DivRegular n),
      {F : PalomarTdHost.regGraphs n f.1 // (PalomarTdHost.t3 F.1 : ℝ) ≤ η n * n}
    have t := TdHost.thm_1_3_c (ι := Σ n, X n) (l := comap Sigma.fst atTop) (n := Sigma.fst)
      (f := fun i => i.2.1.1) regularInput (le_max_right α 0) (max_lt hα (by norm_num)) tendsto_comap
      (hη.comp tendsto_comap) (fun i => i.2.2.1.1)
      (Eventually.of_forall fun i => ⟨i.2.1.2.2, i.2.1.2.1.trans (rpow_mono _ α), regular_iff.2 i.2.2.1.2,
        by rw [t₃_eq]; exact i.2.2.2⟩)
    simp only [td_eq, calAReg_eq] at t
    obtain ⟨δ, d, h⟩ := uniform (X := X) _ t
    exact ⟨δ, d, fun n f _ h2 h3 F h4 => h n ⟨⟨f, h2, h3⟩, F, h4⟩⟩

end Mean

/-! ### Corollary 1.4 -/

section Partial

variable {n : ℕ}

lemma rep_eq (Q : Blocks n) (v : Fin n) : rep Q v = PalomarTdHost.repCount Q v := by
  unfold rep PalomarTdHost.repCount
  congr!

lemma sts_card (n : ℕ) : (sts n).card = PalomarTdHost.stsCount n := by
  rw [← (empty_model n).2, compl_bot, td_eq]
  rfl

lemma prob_eq (Q : Blocks n) : prob Q = PalomarTdHost.containProb Q := by
  rw [prob, PalomarTdHost.containProb, sts_card]
  congr 2
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun S => ⟨⟨S.1, decomp_iff.1 (mem_filter.1 (mem_filter.1 S.2).1).2⟩, (mem_filter.1 S.2).2⟩,
    fun S => ⟨S.1.1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, decomp_iff.2 S.1.2⟩, S.2⟩⟩, fun _ => rfl, fun _ => rfl⟩

lemma partialTerm_eq (Q : Blocks n) : partialTerm Q = PalomarTdHost.partialTerm Q := by
  unfold partialTerm PalomarTdHost.partialTerm correction moment
  rw [t₃_eq, covered_eq]
  simp only [rep_eq]
  congr 2
  ring

lemma sparse_of {Q : Blocks n} {α : ℝ} (h : ∀ v, (PalomarTdHost.repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) :
    Sparse Q (max α 0) := fun v => by
  rw [rep_eq]
  linarith [h v, rpow_mono n α]

/-- **Corollary 1.4.** -/
theorem cor_1_4_partial (α : ℝ) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, PalomarTdHost.Admissible n → ∀ Q : Finset (Finset (Fin n)), PalomarTdHost.IsPartialSTS Q →
        (∀ v, (PalomarTdHost.repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
          |PalomarTdHost.containProb Q / PalomarTdHost.partialTerm Q - 1| ≤ ε n := by
  obtain ⟨δ, t, h⟩ := TdHost.cor_1_4_partial mainI (le_max_right α 0) (max_lt hα (by norm_num))
  let X (n : ℕ) := {Q : Blocks n // PalomarTdHost.Admissible n ∧ PalomarTdHost.IsPartialSTS Q ∧
    ∀ v, (PalomarTdHost.repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α}
  obtain ⟨ε, e, g⟩ := uniform_of_eventually (X := X)
    (fun n x => PalomarTdHost.containProb x.1 / PalomarTdHost.partialTerm x.1) t (by
      filter_upwards [h] with n hn
      rintro ⟨Q, ha, hp, hs⟩
      have := hn ha Q (packing_iff.2 hp) (sparse_of hs) trivial
      rwa [prob_eq, partialTerm_eq] at this)
  exact ⟨ε, e, fun n ha Q hp hs => g n ⟨Q, ha, hp, hs⟩⟩

/-- **Corollary 1.4, special case.** -/
theorem cor_1_4_partial_o1 (α : ℝ) (hα : α < 1 / 300) (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, PalomarTdHost.Admissible n → ∀ Q : Finset (Finset (Fin n)), PalomarTdHost.IsPartialSTS Q →
        (∀ v, (PalomarTdHost.repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) →
        (∀ v, (Q.card : ℝ) * PalomarTdHost.repCount Q v ≤ η n * n) →
          |PalomarTdHost.containProb Q / ((n : ℝ) ^ Q.card)⁻¹ - 1| ≤ ε n := by
  let X (n : ℕ) := {Q : Blocks n // PalomarTdHost.Admissible n ∧ PalomarTdHost.IsPartialSTS Q ∧
    (∀ v, (PalomarTdHost.repCount Q v : ℝ) ≤ 1 / 2 * (n : ℝ) ^ α) ∧
    ∀ v, (Q.card : ℝ) * PalomarTdHost.repCount Q v ≤ η n * n}
  have t := TdHost.cor_1_4_partial_o1 mainI (le_max_right α 0) (max_lt hα (by norm_num))
    (ι := Σ n, X n) (l := comap Sigma.fst atTop) (n := Sigma.fst) (fun i => i.2.1) tendsto_comap
    (Eventually.of_forall fun i => ⟨i.2.2.1, packing_iff.2 i.2.2.2.1, sparse_of i.2.2.2.2.1⟩) (by
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ (hη.comp tendsto_comap)
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with i hi
      have : Nonempty (Fin i.1) := ⟨⟨0, hi⟩⟩
      obtain ⟨v, -, hv⟩ := exists_mem_eq_sup univ univ_nonempty (rep i.2.1)
      rw [maxRep, hv, rep_eq, div_le_iff₀ (by exact_mod_cast hi)]
      exact i.2.2.2.2.2 v)
  simp only [prob_eq] at t
  obtain ⟨ε, e, g⟩ := uniform (X := X) _ t
  exact ⟨ε, e, fun n ha Q hp hs hb => g n ⟨Q, ha, hp, hs, hb⟩⟩

/-! ### Corollary 1.5 -/

lemma parallelClass_iff {S P : Blocks n} (hS : S ∈ sts n) :
    PalomarTdHost.IsParallelClass S P ↔ IsParallelClass P ∧ P ⊆ S := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨fun b hb => (mem_sts.1 hS).1.1 b (h1 hb), fun x b hb c hc hx hx' =>
      (h2 x).unique ⟨hb, hx⟩ ⟨hc, hx'⟩⟩, fun x => ?_⟩, h1⟩
    obtain ⟨b, hb, -⟩ := h2 x
    exact ⟨b, hb⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h3, fun x => ?_⟩
    obtain ⟨b, hb, hx⟩ := h2 x
    exact ⟨b, ⟨hb, hx⟩, fun c hc => h1.2 x c hc.1 b hb hc.2 hx⟩

lemma parallelMean_eq (n : ℕ) : parallelMean n = PalomarTdHost.meanParallelClasses n := by
  rw [parallelMean, PalomarTdHost.meanParallelClasses, sts_card]
  congr 1
  refine sum_bij' (fun S hS => ⟨S, decomp_iff.1 (mem_filter.1 hS).2⟩) (fun S _ => S.1) (fun _ _ => mem_univ _)
    (fun S _ => mem_filter.2 ⟨mem_univ _, decomp_iff.2 S.2⟩) (fun _ _ => rfl) (fun _ _ => rfl) fun S hS => ?_
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, PalomarTdHost.parallelClassCount]
  exact Nat.card_congr ⟨fun Q => ⟨Q.1.1, (parallelClass_iff hS).2 ⟨Q.1.2, Q.2⟩⟩,
    fun Q => ⟨⟨Q.1, ((parallelClass_iff hS).1 Q.2).1⟩, ((parallelClass_iff hS).1 Q.2).2⟩, fun _ => rfl, fun _ => rfl⟩

lemma parallelTerm_eq {n : ℕ} (h : n % 6 = 3) : parallelTerm n = PalomarTdHost.parallelTerm n := by
  obtain ⟨k, rfl⟩ : 3 ∣ n := by omega
  rw [parallelTerm, PalomarTdHost.parallelTerm, Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    show ((3 * k : ℕ) : ℝ) / 3 = (k : ℕ) by push_cast; ring, Real.rpow_natCast]

/-- **Corollary 1.5.** -/
theorem cor_1_5_parallel :
    Tendsto (fun n : ℕ => PalomarTdHost.meanParallelClasses n / PalomarTdHost.parallelTerm n)
      (atTop ⊓ 𝓟 {n | n % 6 = 3}) (𝓝 1) := by
  refine (TdHost.cor_1_5_parallel mainI).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {n : ℕ | n % 6 = 3})] with n hn
  rw [parallelMean_eq, parallelTerm_eq hn]

/-! ### Corollary 1.6 -/

lemma gdd_iff {γ : Type} {grp : Fin n → γ} {B : Blocks n} :
    PalomarTdHost.IsGDD grp B ↔ IsTriangleDecomp (groupGraph grp)ᶜ B := by
  have a (u v : Fin n) : (groupGraph grp)ᶜ.Adj u v ↔ grp u ≠ grp v := by
    rw [SimpleGraph.compl_adj]
    change (u ≠ v ∧ ¬(u ≠ v ∧ grp u = grp v)) ↔ _
    constructor
    · exact fun h e => h.2 ⟨h.1, e⟩
    · exact fun h => ⟨fun e => h (congrArg grp e), fun e => h e.2⟩
  rw [decomp_iff]
  simp only [PalomarTdHost.IsGDD, PalomarTdHost.IsTriangleDecomp, a]

lemma gddCount_eq {γ : Type} (grp : Fin n → γ) :
    PalomarTdHost.gddCount grp = PalomarTdHost.tdCount (PalomarTdHost.forbComplement (groupGraph grp)) := by
  rw [PalomarTdHost.gddCount, ← Nat.card_congr (Equiv.subtypeEquivRight fun _ => gdd_iff.symm)]
  exact td_eq _

/-- For groups of size `g` the main term of Corollary 1.2 is that of Corollary 1.6. -/
lemma gddTerm_eq {γ : Type} {grp : Fin n → γ} {g : ℕ} (hn : 0 < n) (hg : 1 ≤ g) (h : Groups grp g) :
    PalomarTdHost.calAReg n (g - 1) * Real.exp (-(PalomarTdHost.t3 (groupGraph grp) : ℝ) / n) =
      PalomarTdHost.gddTerm n g := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Real.exp (((g - 1 : ℕ) : ℝ) ^ 2 / 6) * Real.exp (-(PalomarTdHost.t3 (groupGraph grp) : ℝ) / n) =
      Real.exp (((g : ℝ) - 1) / 6) := by
    rw [← t₃_eq, (group_facts grp h).2, ← Real.exp_add]
    congr 1
    obtain rfl | h2 : g = 1 ∨ 2 ≤ g := by omega
    · simp
    · rw [Nat.cast_sub hg, Nat.cast_sub h2, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      ring
  unfold PalomarTdHost.calAReg PalomarTdHost.gddTerm
  rw [mul_assoc, e, Nat.cast_sub hg, Nat.cast_one, Real.exp_add]
  ring

/-- **Corollary 1.6.** The error is uniform in the set of groups, which depends on `n` and `g`. -/
theorem cor_1_6_gdd (α : ℝ) (hα : α < 1 / 200) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n g : ℕ, 1 ≤ g → (g : ℝ) ≤ (n : ℝ) ^ α → g ∣ n → n % 2 = g % 2 → 6 ∣ n * (n - g) →
        ∀ grp : Fin n → Fin (n / g), (∀ i, (Finset.univ.filter fun v => grp v = i).card = g) →
          |(PalomarTdHost.gddCount grp : ℝ) / PalomarTdHost.gddTerm n g - 1| ≤ ε n := by
  obtain ⟨δ, t, h⟩ := cor_1_2_regular α hα
  let X (n : ℕ) := Σ g : Upto ((n : ℝ) ^ α) (fun g => 1 ≤ g ∧ g ∣ n ∧ n % 2 = g % 2 ∧ 6 ∣ n * (n - g)),
    {grp : Fin n → Fin (n / g.1) // ∀ i, (Finset.univ.filter fun v => grp v = i).card = g.1}
  obtain ⟨ε, e, r⟩ := uniform_of_eventually (X := X)
    (fun n x => (PalomarTdHost.gddCount x.2.1 : ℝ) / PalomarTdHost.gddTerm n x.1.1) t (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rintro ⟨⟨g, hs, hg, hd, par, dvd⟩, grp, hgrp⟩
      have hG : Groups grp g := fun i => by convert hgrp i
      have le : g ≤ n := Nat.le_of_dvd hn hd
      have d : PalomarTdHost.DivRegular n (g - 1) := by
        refine ⟨by omega, ?_⟩
        rw [show n * (n - 1) = n * (g - 1) + n * (n - g) by rw [← mul_add]; congr 1; omega]
        have := Nat.mod_eq_zero_of_dvd dvd
        omega
      have b := h n (g - 1) ((Nat.cast_le.2 (Nat.sub_le g 1)).trans hs) d
        ⟨groupGraph grp, regular_iff.1 (group_facts grp hG).1⟩
      rw [gddTerm_eq hn hg hG, ← gddCount_eq] at b
      exact b)
  exact ⟨ε, e, fun n g hg hs hd par dvd grp hgrp => r n ⟨⟨g, hs, hg, hd, par, dvd⟩, grp, hgrp⟩⟩

end Partial

end TdHost.Main
end
end
