module

public import TdHost.PalomarDefs
public import StsV4.Defs
public import StsV4.PalomarDefs
public import StsV4.Local.Contraction
public import StsV4.Host.Tests

/-!
# Packings with a forbidden graph and prescribed uncovered degrees

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The shared definitions for Sections 3 to 10 of *The Asymptotic Number of Triangle Decompositions of Nearly Complete
Graphs*. The library `StsV4` formalizes *The Asymptotic Number of Steiner Triple Systems*, v5.0
(Concept DOI 10.5281/zenodo.25651760, v5.0 DOI 10.5281/zenodo.25704666).

* `Omega F d` is the class `Ω(F, d)` of Section 3.1. It is `StsV4.Local.host F d`, so that everything that `StsV4`
  proves about prescriptions, tests and toggles applies without translation; `mem_Omega` spells it out.
* `freeLeave F P`: the graph `A` of the uncovered pairs outside `F`.
* `calZ a F d` and `Zcount a F d`: the packings in `Ω(F, d)` that pass the tests with multiplier `a`. The scale is
  the real mean degree `h = D / N`, as in Section 3.1.
* `forbDeg`, `meanForbDeg`, `t3`, `maxForbDeg`, `DeltaPlus`: the parameters `φ_v`, `φ̄`, `t₃`, `Δ`, `Δ₊`.
* `isTriangleDecomp_iff_mem_Omega_zero`, `tdCount_eq_card_omega_zero`: the triangle decompositions of `K_n \ F` are
  the elements of `Ω(F, 0)`.
* `stsCount_eq`, `partialStsCount_eq`: the counts of this paper are those of `StsV4` and of `PalomarStsV4`.
-/

@[expose] public section

namespace TdHost

open Finset

/-! ### The parameters of a forbidden graph -/

section Params

variable {V : Type*} [Fintype V]

/-- The degree `φ_v` of `v` in the forbidden graph. -/
noncomputable abbrev forbDeg (F : SimpleGraph V) (v : V) : ℕ := StsV4.Local.forbDeg F v

/-- The mean degree `φ̄` of the forbidden graph. -/
noncomputable def meanForbDeg (F : SimpleGraph V) : ℝ := (∑ v, (forbDeg F v : ℝ)) / Fintype.card V

/-- The maximum degree `Δ` of the forbidden graph. -/
noncomputable def maxForbDeg (F : SimpleGraph V) : ℕ := univ.sup (forbDeg F)

/-- `Δ₊ = max(Δ, 1)`. -/
noncomputable def DeltaPlus (F : SimpleGraph V) : ℕ := max (maxForbDeg F) 1

open Classical in
/-- The number `t₃(F)` of triangles. -/
noncomputable def t3 (F : SimpleGraph V) : ℕ :=
  ((univ.powersetCard 3).filter fun T : Finset V => ∀ u ∈ T, ∀ v ∈ T, u ≠ v → F.Adj u v).card

lemma forbDeg_eq_degree (F : SimpleGraph V) (v : V) [Fintype (F.neighborSet v)] : forbDeg F v = F.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold forbDeg StsV4.Local.forbDeg
  congr 1
  ext w
  simp

lemma forbDeg_le_max (F : SimpleGraph V) (v : V) : forbDeg F v ≤ maxForbDeg F := le_sup (mem_univ v)

lemma maxForbDeg_le_iff {F : SimpleGraph V} {k : ℕ} : maxForbDeg F ≤ k ↔ ∀ v, forbDeg F v ≤ k := by
  simp [maxForbDeg]

lemma maxForbDeg_le_DeltaPlus (F : SimpleGraph V) : maxForbDeg F ≤ DeltaPlus F := le_max_left _ _

lemma one_le_DeltaPlus (F : SimpleGraph V) : 1 ≤ DeltaPlus F := le_max_right _ _

@[simp] lemma forbDeg_bot (v : V) : forbDeg (⊥ : SimpleGraph V) v = 0 := by simp [forbDeg, StsV4.Local.forbDeg]

@[simp] lemma maxForbDeg_bot : maxForbDeg (⊥ : SimpleGraph V) = 0 := by
  rw [← Nat.le_zero, maxForbDeg_le_iff]; simp

@[simp] lemma meanForbDeg_bot : meanForbDeg (⊥ : SimpleGraph V) = 0 := by simp [meanForbDeg]

lemma meanForbDeg_nonneg (F : SimpleGraph V) : 0 ≤ meanForbDeg F := by unfold meanForbDeg; positivity

lemma meanForbDeg_le_max (F : SimpleGraph V) : meanForbDeg F ≤ maxForbDeg F := by
  unfold meanForbDeg
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc ∑ v, (forbDeg F v : ℝ) ≤ ∑ _v : V, (maxForbDeg F : ℝ) :=
        sum_le_sum fun v _ => by exact_mod_cast forbDeg_le_max F v
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- `∑_v φ_v = 2 m`. -/
lemma sum_forbDeg (F : SimpleGraph V) [Fintype F.edgeSet] : ∑ v, forbDeg F v = 2 * F.edgeFinset.card := by
  classical
  have h := F.sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl fun v _ => forbDeg_eq_degree F v]
  convert h

end Params

/-! ### The class `Ω(F, d)` -/

section Omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The class `Ω(F, d)`: the packings on `V` that cover no pair of `F` and for which the graph of the uncovered pairs
outside `F` has the degree list `d`. -/
noncomputable abbrev Omega (F : SimpleGraph V) (d : V → ℕ) : Finset (Finset (Finset V)) := StsV4.Local.host F d

/-- The free leave: the graph of the uncovered pairs outside `F`. -/
abbrev freeLeave (F : SimpleGraph V) (P : Finset (Finset V)) : SimpleGraph V := StsV4.Local.freeLeave F P

variable {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)}

omit [Fintype V] [DecidableEq V] in
lemma freeLeave_adj {u v : V} :
    (freeLeave F P).Adj u v ↔ (u ≠ v ∧ ∀ b ∈ P, ¬(u ∈ b ∧ v ∈ b)) ∧ ¬F.Adj u v := Iff.rfl

omit [DecidableEq V] in
lemma freeDeg_eq_degree (v : V) [Fintype ((freeLeave F P).neighborSet v)] :
    StsV4.Local.freeDeg F P v = (freeLeave F P).degree v :=
  forbDeg_eq_degree (freeLeave F P) v

/-- The definition of `Ω(F, d)` in full: `P` is a packing, no block contains an edge of `F`, and every point `v` is
in exactly `d v` uncovered pairs outside `F`. -/
theorem mem_Omega : P ∈ Omega F d ↔ StsV4.IsPacking P ∧
    (∀ b ∈ P, ∀ u ∈ b, ∀ v ∈ b, ¬F.Adj u v) ∧ ∀ v, forbDeg (freeLeave F P) v = d v := by
  rw [Omega, StsV4.Local.mem_host]
  refine and_congr_right fun _ => and_congr ⟨fun h b hb u hu v hv hF => (h hF).2 b hb ⟨hu, hv⟩, fun h => ?_⟩ Iff.rfl
  exact fun u v hF => ⟨hF.ne, fun b hb hh => h b hb u hh.1 v hh.2 hF⟩

lemma isPacking_of_mem (h : P ∈ Omega F d) : StsV4.IsPacking P := (mem_Omega.1 h).1

/-- The free leave of a packing that avoids `F` has no edges if and only if the packing is a triangle decomposition of
the complement of `F`. -/
theorem isTriangleDecomp_iff : PalomarTdHost.IsTriangleDecomp Fᶜ P ↔
    StsV4.IsPacking P ∧ (∀ b ∈ P, ∀ u ∈ b, ∀ v ∈ b, ¬F.Adj u v) ∧ freeLeave F P = ⊥ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ha : ∀ b ∈ P, ∀ u ∈ b, ∀ v ∈ b, ¬F.Adj u v := fun b hb u hu v hv hF =>
      ((SimpleGraph.compl_adj _ _ _).1 (h2 b hb u hu v hv hF.ne)).2 hF
    refine ⟨⟨h1, fun u v huv b hb b' hb' hu hv hu' hv' =>
      (h3 u v (h2 b hb u hu v hv huv)).unique ⟨hb, hu, hv⟩ ⟨hb', hu', hv'⟩⟩, ha, ?_⟩
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false, freeLeave_adj]
    rintro ⟨⟨huv, hno⟩, hF⟩
    obtain ⟨b, ⟨hb, hh⟩, -⟩ := h3 u v ((SimpleGraph.compl_adj _ _ _).2 ⟨huv, hF⟩)
    exact hno b hb hh
  · rintro ⟨hP, ha, hbot⟩
    refine ⟨hP.1, fun b hb u hu v hv huv => (SimpleGraph.compl_adj _ _ _).2 ⟨huv, ha b hb u hu v hv⟩,
      fun u v huv => ?_⟩
    obtain ⟨huv, hF⟩ := (SimpleGraph.compl_adj _ _ _).1 huv
    have hn : ¬(freeLeave F P).Adj u v := by rw [hbot]; exact id
    rw [freeLeave_adj] at hn
    push Not at hn
    by_cases hc : ∀ b ∈ P, ¬(u ∈ b ∧ v ∈ b)
    · exact absurd (hn ⟨huv, fun b hb hu hv => hc b hb ⟨hu, hv⟩⟩) hF
    · push Not at hc
      obtain ⟨b, hb, hu, hv⟩ := hc
      exact ⟨b, ⟨hb, hu, hv⟩, fun b' hb' => hP.eq_of_mem hb'.1 hb huv hb'.2.1 hb'.2.2 hu hv⟩

/-- The triangle decompositions of the complement of `F` are the elements of `Ω(F, 0)`. -/
theorem isTriangleDecomp_iff_mem_Omega_zero :
    PalomarTdHost.IsTriangleDecomp Fᶜ P ↔ P ∈ Omega F (fun _ => 0) := by
  classical
  rw [isTriangleDecomp_iff, mem_Omega]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h v => by rw [h]; exact forbDeg_bot v, fun h => ?_⟩
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  have h0 := h u
  unfold forbDeg StsV4.Local.forbDeg at h0
  exact filter_eq_empty_iff.1 (card_eq_zero.1 h0) (mem_univ v) hadj

/-- The number of blocks of a packing in `Ω(F, d)`: `6 |P| + ∑_v φ_v + ∑_v d_v = N (N - 1)`. -/
theorem card_blocks_add (h : P ∈ Omega F d) :
    6 * P.card + ∑ v, forbDeg F v + ∑ v, d v = Fintype.card V * (Fintype.card V - 1) := by
  classical
  obtain ⟨hP, ha, hd⟩ := mem_Omega.1 h
  rw [← StsV4.sum_leaveDeg_add hP, add_comm (∑ v, StsV4.leaveDeg P v), add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hle : F ≤ StsV4.leaveGraph P := fun u w hF => ⟨hF.ne, fun b hb hh => ha b hb u hh.1 w hh.2 hF⟩
  rw [← hd v]
  unfold forbDeg StsV4.Local.forbDeg StsV4.leaveDeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h1 | h1)
      · exact hle h1
      · exact h1.1
    · intro h1
      by_cases h2 : F.Adj v w
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2

end Omega

/-! ### The tests of Section 3 -/

section Tests

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tests (3.2) with multiplier `a` at the real scale `h`: `A` is disjoint from `F`, and the rectangles and the
intersections of the neighbourhoods are controlled. -/
structure PassesTests (h a : ℝ) (F A : SimpleGraph V) : Prop where
  disjoint : ∀ u v, A.Adj u v → ¬F.Adj u v
  rect : ∀ S T : Finset V, |StsV4.Host.edgesIn A S T - h / Fintype.card V * (S.card * T.card)| ≤
    a * h ^ (9 / 10 : ℝ) * √(S.card * T.card)
  rows : ∀ u v, u ≠ v → ((StsV4.Host.nbh A u ∩ StsV4.Host.nbh A v).card : ℝ) ≤ a * h ^ (7 / 10 : ℝ)
  fixed : ∀ u v, ((StsV4.Host.nbh A u ∩ StsV4.Host.nbh F v).card : ℝ) ≤ a * h ^ (7 / 10 : ℝ)

/-- At an integral scale these are the tests of `StsV4.Host`. -/
theorem passesTests_iff_goodGraph {k : ℕ} {a : ℝ} {F A : SimpleGraph V} :
    PassesTests k a F A ↔ StsV4.Host.GoodGraph k a F A :=
  ⟨fun h => ⟨h.disjoint, h.rect, h.rows, h.fixed⟩, fun h => ⟨h.disjoint, h.tests.rect, h.tests.rows, h.tests.fixed⟩⟩

lemma PassesTests.mono {h a b : ℝ} {F A : SimpleGraph V} (hh : 0 ≤ h) (hab : a ≤ b) (H : PassesTests h a F A) :
    PassesTests h b F A where
  disjoint := H.disjoint
  rect S T := (H.rect S T).trans (by gcongr)
  rows u v huv := (H.rows u v huv).trans (by gcongr)
  fixed u v := (H.fixed u v).trans (by gcongr)

open Classical in
/-- The set `𝒵_a(F, d)` of the packings in `Ω(F, d)` whose free leave passes the tests with multiplier `a`, at the
scale `h = D / N`. -/
noncomputable def calZ (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Finset (Finset (Finset V)) :=
  (Omega F d).filter fun P => PassesTests (StsV4.Local.meanDeg d) a F (freeLeave F P)

/-- `Z_a(F, d) = |𝒵_a(F, d)|`. -/
noncomputable def Zcount (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : ℕ := (calZ a F d).card

lemma mem_calZ {a : ℝ} {F : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} :
    P ∈ calZ a F d ↔ P ∈ Omega F d ∧ PassesTests (StsV4.Local.meanDeg d) a F (freeLeave F P) := by
  classical
  simp only [calZ, mem_filter]

lemma calZ_subset (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : calZ a F d ⊆ Omega F d := fun _ h => (mem_calZ.1 h).1

omit [DecidableEq V] in
lemma meanDeg_nonneg (d : V → ℕ) : 0 ≤ StsV4.Local.meanDeg d := by
  unfold StsV4.Local.meanDeg StsV4.Local.degSum; positivity

lemma calZ_mono {a b : ℝ} (hab : a ≤ b) (F : SimpleGraph V) (d : V → ℕ) : calZ a F d ⊆ calZ b F d := fun _ h =>
  mem_calZ.2 ⟨(mem_calZ.1 h).1, (mem_calZ.1 h).2.mono (meanDeg_nonneg d) hab⟩

lemma Zcount_mono {a b : ℝ} (hab : a ≤ b) (F : SimpleGraph V) (d : V → ℕ) : Zcount a F d ≤ Zcount b F d :=
  card_le_card (calZ_mono hab F d)

lemma Zcount_le (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : Zcount a F d ≤ (Omega F d).card :=
  card_le_card (calZ_subset a F d)

/-- If the mean degree is the integer `k`, then `𝒵_a(F, d)` is the class `goodHost` of `StsV4.Host`. -/
theorem calZ_eq_goodHost {k : ℕ} {a : ℝ} {F : SimpleGraph V} {d : V → ℕ} (h : StsV4.Local.meanDeg d = k) :
    calZ a F d = StsV4.Host.goodHost k a F d := by
  ext P
  rw [mem_calZ, h, passesTests_iff_goodGraph]
  classical
  simp only [StsV4.Host.goodHost, mem_filter]

end Tests

/-! ### The counts of the Palomar specification -/

section Counts

variable {n : ℕ}

/-- The bijection between the triangle decompositions of `K_n \ F` and `Ω(F, 0)`. -/
noncomputable def tdEquivOmega (F : SimpleGraph (Fin n)) :
    PalomarTdHost.TriangleDecomp (PalomarTdHost.forbComplement F) ≃ {P // P ∈ Omega F (fun _ => 0)} :=
  Equiv.subtypeEquivRight fun _ => isTriangleDecomp_iff_mem_Omega_zero

@[simp] lemma tdEquivOmega_val (F : SimpleGraph (Fin n))
    (B : PalomarTdHost.TriangleDecomp (PalomarTdHost.forbComplement F)) : (tdEquivOmega F B).1 = B.1 := rfl

/-- `TD(K_n \ F) = |Ω(F, 0)|`. -/
theorem tdCount_eq_card_omega_zero (F : SimpleGraph (Fin n)) :
    PalomarTdHost.tdCount (PalomarTdHost.forbComplement F) = (Omega F (fun _ => 0)).card := by
  rw [PalomarTdHost.tdCount, Fintype.card_congr (tdEquivOmega F), Fintype.card_coe]

/-- A Steiner triple system is a triangle decomposition of the complete graph. -/
theorem isTriangleDecomp_top_iff {α : Type*} {B : Finset (Finset α)} :
    PalomarTdHost.IsTriangleDecomp ⊤ B ↔ StsV4.IsSTS B := by
  simp only [PalomarTdHost.IsTriangleDecomp, StsV4.IsSTS, SimpleGraph.top_adj, ne_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ _ _ _ _ _ huv => huv, h.2⟩⟩

/-- `S_n` is the number of Steiner triple systems in `StsV4`. -/
theorem stsCount_eq (n : ℕ) : PalomarTdHost.stsCount n = StsV4.stsCount n :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => isTriangleDecomp_top_iff)

/-- `S_n` is the number of Steiner triple systems in the specification of `StsV4`. -/
theorem stsCount_eq_palomar (n : ℕ) : PalomarTdHost.stsCount n = PalomarStsV4.stsCount n :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => isTriangleDecomp_top_iff)

@[simp] lemma forbComplement_bot : PalomarTdHost.forbComplement (⊥ : SimpleGraph (Fin n)) = ⊤ := compl_bot

/-- `TD(K_n \ ∅) = S_n`. -/
theorem tdCount_forbComplement_bot (n : ℕ) :
    PalomarTdHost.tdCount (PalomarTdHost.forbComplement (⊥ : SimpleGraph (Fin n))) = StsV4.stsCount n := by
  rw [forbComplement_bot]; exact stsCount_eq n

/-- `S_n = |Ω(∅, 0)|`. -/
theorem stsCount_eq_card_omega (n : ℕ) :
    StsV4.stsCount n = (Omega (⊥ : SimpleGraph (Fin n)) (fun _ => 0)).card := by
  rw [← tdCount_forbComplement_bot, tdCount_eq_card_omega_zero]

/-- The partial systems of the specification are the packings of `StsV4`. -/
theorem isPartialSTS_iff {α : Type*} {Q : Finset (Finset α)} : PalomarTdHost.IsPartialSTS Q ↔ StsV4.IsPacking Q := by
  refine and_congr_right fun _ => ⟨fun h u v huv b hb b' hb' hu hv hu' hv' => ?_,
    fun h b hb b' hb' hne u v hu hu' hv hv' => ?_⟩
  · by_contra hne
    exact huv (h b hb b' hb' hne u v hu hu' hv hv')
  · by_contra huv
    exact hne (h u v huv b hb b' hb' hu hv hu' hv')

/-- `a_I(N)` is the count of `StsV4`. -/
theorem partialStsCount_eq (N I : ℕ) : PalomarTdHost.partialStsCount N I = StsV4.partialStsCount N I :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_left' isPartialSTS_iff)

/-- `a_I(N)` is the count of the specification of `StsV4`. -/
theorem partialStsCount_eq_palomar (N I : ℕ) :
    PalomarTdHost.partialStsCount N I = PalomarStsV4.partialStsCount N I :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_left' isPartialSTS_iff)

lemma vdeg_eq (F : SimpleGraph (Fin n)) (v : Fin n) : PalomarTdHost.vdeg F v = forbDeg F v := by
  classical
  rw [forbDeg_eq_degree F v]
  unfold PalomarTdHost.vdeg
  congr!

lemma t3_eq (F : SimpleGraph (Fin n)) : PalomarTdHost.t3 F = t3 F := by
  unfold PalomarTdHost.t3 t3
  congr!

lemma maxDeg_eq (F : SimpleGraph (Fin n)) : PalomarTdHost.maxDeg F = maxForbDeg F := by
  classical
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    rw [← forbDeg_eq_degree F v]
    exact forbDeg_le_max F v
  · refine maxForbDeg_le_iff.2 fun v => ?_
    rw [forbDeg_eq_degree F v]
    exact SimpleGraph.degree_le_maxDegree _ v

lemma sum_vdeg (F : SimpleGraph (Fin n)) : ∑ v, PalomarTdHost.vdeg F v = 2 * PalomarTdHost.edgeCount F := by
  classical
  simp_rw [vdeg_eq]
  exact sum_forbDeg F

/-- For `f`-regular `F` the two main terms agree: `𝒜(F) = 𝒜(n, f)`. -/
theorem calA_eq_calAReg {f : ℕ} (hn : 0 < n) (F : PalomarTdHost.regGraphs n f) :
    PalomarTdHost.calA F.1 = PalomarTdHost.calAReg n f := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : (PalomarTdHost.edgeCount F.1 : ℝ) = n * f / 2 := by
    have h := sum_vdeg F.1
    simp only [F.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    have h' : (n : ℝ) * f = 2 * PalomarTdHost.edgeCount F.1 := by exact_mod_cast h
    linarith
  have hs : Real.sqrt (3 / 2) = Real.exp (1 / 2 * Real.log (3 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hq : (n : ℝ) / Real.exp 2 = Real.exp (Real.log n - 2) := by rw [Real.exp_sub, Real.exp_log np]
  unfold PalomarTdHost.calA PalomarTdHost.calAReg PalomarTdHost.mainL PalomarTdHost.cZero
  simp only [F.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
  rw [hs, hq, ← Real.exp_mul, Real.rpow_def_of_pos np]
  simp only [← Real.exp_add]
  congr 1
  field_simp
  ring

end Counts

end TdHost

end
