module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

/-!
# Compensated Algebraic Identities, Finite Telescoping, and Abstract Decoupling / Recursion Core

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Kernel-verified finite algebraic, analytic, and abstract recursion theorems:
1. **Compensated Algebraic Sub-Steps (Section 13 compensated local-law algebraic fragment):**
   - Exact compensated fields `θ_i`, `τ`, `τ_2`, potential correction `ΔΨ_comp`, and `Φ_comp`.
   - Exact fresh-pair increment (`compPsiDelta_add_free_pair`) and all-vertex degree-weighted
     algebraic average cancellation (`weighted_avg_sigma`, `weighted_avg_forbDeg`,
     `weighted_avg_compTheta`, `compensated_marginal_cancellation_exact`).
   - *Note:* Genuine paired-toggle invariance and the full packing local law remain paper-only.
2. **Exact Finite Edge-Deletion Telescoping Identity (Section 13 edge-deletion telescoping finite core):**
   - Exact Group I (`Q_t - Q_{t-1}`) and Group II (`V_t - V_{t-1}`) step identities
     (`quadPotential_step_exact`, `varPotential_step_exact`).
   - Exact finite Abel summation-by-parts telescoping identity to `F M = ⊥`
     (`compensated_edge_deletion_telescoping_exact`). Asymptotic `O(·)` remainder bounds,
     harmonic-to-log replacement, and path independence remain paper-only.
3. **Palette Taylor Law & Invariant-Restricted Abstract Decoupling (`TD v2.1` Lemma 6.6 core):**
   - Exact self-contained scalar Taylor bounds `((k-1)²/2) log((k-1)/(k-2)) - k/2 + 1/4 =
     1/(6k) + 7/(24k²) + O(k⁻³)` (`neg_log_one_sub_bounds`, `palette_log_taylor_exact_bounds`,
     `palette_log_taylor_one_over_6k`, `palette_log_taylor_second_order`).
   - Algebraic variance corollaries assuming a second-moment estimate (`palette_variance_rate_from_moments`,
     `palette_variance_le_inv_three_k`; `TdHost.Palettes.palette_moments` is not imported here).
   - Explicit symmetry-invariance predicates (`ActionInvariant`, `actionInvariant_closure`) and
     invariant-restricted abstract decoupling induction (`decoupling_prod_induction`,
     `tuple_product_bound`, `tuple_centered_sq_product_O_g`), where `htransfer` is ONLY assumed
     for invariant nonnegative functions (matching `StsV4.Colour.Disjoint.transfer`).
4. **Bounded-Horizon Abstract Contraction Recursion (`TD v2.1` Lemma 4.10 recursion core):**
   - Finite-horizon `t`-step recursion (`bounded_horizon_contraction_iteration`,
     `bounded_horizon_contraction_geometric`) assuming the one-step contraction ONLY for
     `M + step ≤ M₀ + t * step`, plus centered finite average base vanishing
     (`centered_prescription_average_vanishing`).

**Scope boundary:** Full `TD v2.1` Lemmas 4.10 and 6.6 (deriving the one-step signed contraction
from packing marginals/chains and instantiating `TdHost`/`StsV4` palette & disjoint-transfer
theorems) remain paper-only and are NOT closed by this standalone library.
-/

@[expose] public section

namespace TdV21.CompensatedAndPalette

open Finset Real
open scoped BigOperators Classical

/-! ## Part 1: Compensated Second-Order Local Law & Exact Marginal Cancellation -/

section CompensatedLocalLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total degree sum `D = ∑_{v ∈ V} d_v`. -/
def degSum (d : V → ℝ) : ℝ := ∑ v : V, d v

/-- Mean degree `h = D / N`. -/
noncomputable def meanDeg (d : V → ℝ) : ℝ := degSum d / (Fintype.card V : ℝ)

/-- Centered degree deviation `σ_v = d_v - h`. -/
noncomputable def sigma (d : V → ℝ) (v : V) : ℝ := d v - meanDeg d

/-- Forbidden degree `φ_v = deg_F(v)`. -/
noncomputable def forbDeg (F : SimpleGraph V) (v : V) : ℝ := ((F.neighborFinset v).card : ℝ)

/-- Mean forbidden degree `φ̄ = (1 / N) ∑_v φ_v`. -/
noncomputable def meanForbDeg (F : SimpleGraph V) : ℝ :=
  (∑ v : V, forbDeg F v) / (Fintype.card V : ℝ)

/-- Degree-variance potential `V_σ = ∑_v σ_v²`. -/
noncomputable def varPotential (d : V → ℝ) : ℝ := ∑ v : V, (sigma d v) ^ 2

/-- Normalized variance parameter `β = V_σ / (N h)`. -/
noncomputable def varBeta (d : V → ℝ) : ℝ :=
  varPotential d / ((Fintype.card V : ℝ) * meanDeg d)

/-- Unordered-edge quadratic sum `∑_{uv ∈ E(F)} w_u w_v = (1/2) ∑_u ∑_{v ∈ F_u} w_u w_v`. -/
noncomputable def edgeQuadSum (F : SimpleGraph V) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v ∈ F.neighborFinset u, w u * w v

/-- Compensated vertex field `θ_i = (1/h) ∑_{l ∈ F_i} σ_l`. -/
noncomputable def compTheta (F : SimpleGraph V) (d : V → ℝ) (i : V) : ℝ :=
  (1 / meanDeg d) * ∑ l ∈ F.neighborFinset i, sigma d l

/-- Compensated linear invariant `τ = (1/(N h)) ∑_j σ_j φ_j`. -/
noncomputable def compTau (F : SimpleGraph V) (d : V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * meanDeg d)) * ∑ j : V, sigma d j * forbDeg F j

/-- Compensated bilinear invariant `τ_2 = (2/(N h²)) ∑_{uv ∈ F} σ_u σ_v`. -/
noncomputable def compTau2 (F : SimpleGraph V) (d : V → ℝ) : ℝ :=
  (2 / ((Fintype.card V : ℝ) * (meanDeg d) ^ 2)) * edgeQuadSum F (sigma d)

/-- Compensated second-order potential correction `ΔΨ_comp(S)` from the Section 13 compensated local law:
`∑_i θ_i e_i - (1/h) ∑_{uv ∈ F} e_u e_v - (2τ + τ_2) n_F`. -/
noncomputable def compPsiDelta (F : SimpleGraph V) (d : V → ℝ) (e : V → ℝ) (nF : ℝ) : ℝ :=
  (∑ i : V, compTheta F d i * e i) - (1 / meanDeg d) * edgeQuadSum F e -
    (2 * compTau F d + compTau2 F d) * nF

/-- Full compensated one-pair potential `Φ_comp(a, b; F, d)` from the Section 13 compensated local law. -/
noncomputable def phiComp (F : SimpleGraph V) (d : V → ℝ) (a b : V) : ℝ :=
  (-sigma d a * sigma d b + sigma d a + sigma d b) / meanDeg d +
    compTheta F d a + compTheta F d b - 2 * compTau F d - compTau2 F d +
    (varBeta d * (sigma d a + sigma d b) - varBeta d - (varBeta d) ^ 2) / meanDeg d

omit [DecidableEq V] in
/-- Exact centering of degree deviations: `∑_v σ_v = 0`. -/
theorem sum_sigma_eq_zero (hN : 0 < Fintype.card V) (d : V → ℝ) :
    ∑ v : V, sigma d v = 0 := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold sigma meanDeg degSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN0]
  ring

/-- Double-counting identity: `edgeQuadSum F w = ∑_{e ∈ F.edgeFinset} w(e₁) w(e₂)`. -/
theorem edgeQuadSum_eq_sum_edgeFinset (F : SimpleGraph V) (w : V → ℝ) :
    edgeQuadSum F w =
      ∑ e ∈ F.edgeFinset, Sym2.lift ⟨fun u v => w u * w v, fun _ _ => mul_comm _ _⟩ e := by
  have haux : ∀ (S : Finset (Sym2 V)), (∀ e ∈ S, ¬ e.IsDiag) →
      ∑ u : V, ∑ v : V, (if s(u, v) ∈ S then w u * w v else 0) =
      2 * ∑ e ∈ S, Sym2.lift ⟨fun u v => w u * w v, fun u v => mul_comm _ _⟩ e := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert e S he ih =>
      intro hnd
      have he_nd : ¬ e.IsDiag := hnd e (Finset.mem_insert_self e S)
      have hS_nd : ∀ e' ∈ S, ¬ e'.IsDiag := fun e' h' => hnd e' (Finset.mem_insert_of_mem h')
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro hEq; subst hEq; exact he_nd rfl
        have hstep : ∑ u : V, ∑ v : V, (if s(u, v) ∈ insert s(a, b) S then w u * w v else 0) =
            (∑ u : V, ∑ v : V, (if s(u, v) = s(a, b) then w u * w v else 0)) +
            (∑ u : V, ∑ v : V, (if s(u, v) ∈ S then w u * w v else 0)) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : s(u, v) = s(a, b)
          · simp only [Finset.mem_insert, h1, true_or, ↓reduceIte, he, add_zero]
          · by_cases h2 : s(u, v) ∈ S
            · simp only [Finset.mem_insert, h1, h2, or_true, ↓reduceIte, zero_add]
            · simp only [Finset.mem_insert, h1, h2, or_self, ↓reduceIte, add_zero]
        have hpair : ∑ u : V, ∑ v : V, (if s(u, v) = s(a, b) then w u * w v else 0) =
            2 * (w a * w b) := by
          have hcond : ∀ u v : V,
              (if s(u, v) = s(a, b) then w u * w v else 0) =
              (if u = a ∧ v = b then w a * w b else 0) +
              (if u = b ∧ v = a then w b * w a else 0) := by
            intro u v
            by_cases h1 : u = a ∧ v = b
            · rcases h1 with ⟨rfl, rfl⟩
              simp [hab]
            · by_cases h2 : u = b ∧ v = a
              · rcases h2 with ⟨rfl, rfl⟩
                simp [hab.symm, Sym2.eq_swap]
              · have hs : s(u, v) ≠ s(a, b) := by
                  intro heq
                  rw [Sym2.eq_iff] at heq
                  exact heq.elim h1 h2
                simp only [hs, h1, h2, ↓reduceIte, add_zero]
          simp_rw [hcond, Finset.sum_add_distrib]
          have hsum1 : ∑ u : V, ∑ v : V, (if u = a ∧ v = b then w a * w b else 0) = w a * w b := by
            simp [ite_and]
          have hsum2 : ∑ u : V, ∑ v : V, (if u = b ∧ v = a then w b * w a else 0) = w b * w a := by
            simp [ite_and]
          rw [hsum1, hsum2]; ring
        rw [hstep, hpair, ih hS_nd, Finset.sum_insert he]
        simp only [Sym2.lift_mk]
        ring
  have hF := haux F.edgeFinset (fun e he => F.not_isDiag_of_mem_edgeFinset he)
  have hneigh : ∑ u : V, ∑ v ∈ F.neighborFinset u, w u * w v =
      ∑ u : V, ∑ v : V, (if s(u, v) ∈ F.edgeFinset then w u * w v else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset]
  unfold edgeQuadSum
  rw [hneigh, hF]
  ring

/-- **Exact Fresh-Pair Increment of `ΔΨ_comp` (Section 13 compensated local-law algebraic sub-step).**
Adding a fresh non-forbidden pair `ij` (`i ≠ j`, `¬ F.Adj i j`) increases `ΔΨ_comp` by
`θ_i + θ_j - (1/h) ∑_{l ∈ F_i} e_l - (1/h) ∑_{l ∈ F_j} e_l - (2τ + τ_2)` identically. -/
theorem compPsiDelta_add_free_pair (F : SimpleGraph V) (d : V → ℝ) (e : V → ℝ) (nF : ℝ)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ F.Adj i j) :
    let e' := fun v => e v + (if v = i then 1 else 0) + (if v = j then 1 else 0)
    compPsiDelta F d e' (nF + 1) - compPsiDelta F d e nF =
      compTheta F d i + compTheta F d j -
      (1 / meanDeg d) * (∑ l ∈ F.neighborFinset i, e l) -
      (1 / meanDeg d) * (∑ l ∈ F.neighborFinset j, e l) -
      (2 * compTau F d + compTau2 F d) := by
  dsimp only
  set e' : V → ℝ := fun v => e v + (if v = i then 1 else 0) + (if v = j then 1 else 0)
  have hlin : (∑ v : V, compTheta F d v * e' v) - (∑ v : V, compTheta F d v * e v) =
      compTheta F d i + compTheta F d j := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, compTheta F d v * e' v - compTheta F d v * e v =
        (if v = i then compTheta F d v else 0) + (if v = j then compTheta F d v else 0) := by
      intro v; dsimp only [e']; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  have hquad : edgeQuadSum F e' - edgeQuadSum F e =
      (∑ l ∈ F.neighborFinset i, e l) + (∑ l ∈ F.neighborFinset j, e l) := by
    unfold edgeQuadSum
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ u : V, (∑ v ∈ F.neighborFinset u, e' u * e' v) -
        (∑ v ∈ F.neighborFinset u, e u * e v) =
        (if u = i then ∑ v ∈ F.neighborFinset u, e v else 0) +
        (if u = j then ∑ v ∈ F.neighborFinset u, e v else 0) +
        (∑ v ∈ F.neighborFinset u, if v = i then e u else 0) +
        (∑ v ∈ F.neighborFinset u, if v = j then e u else 0) := by
      intro u
      rw [← Finset.sum_sub_distrib]
      have hinner : ∀ v ∈ F.neighborFinset u,
          e' u * e' v - e u * e v =
          (if u = i then e v else 0) + (if u = j then e v else 0) +
          (if v = i then e u else 0) + (if v = j then e u else 0) := by
        intro v hv
        have hadj : F.Adj u v := (SimpleGraph.mem_neighborFinset F u v).mp hv
        have hne : u ≠ v := hadj.ne
        dsimp only [e']
        by_cases hui : u = i
        · subst hui
          have hvi : v ≠ u := hne.symm
          have hvj : v ≠ j := fun h => by subst h; exact hnadj hadj
          simp [hij, hvi, hvj]; ring
        · by_cases huj : u = j
          · subst huj
            have hvi : v ≠ i := fun h => by subst h; exact hnadj hadj.symm
            have hvj : v ≠ u := hne.symm
            simp [hij.symm, hvi, hvj]; ring
          · by_cases hvi : v = i
            · subst hvi; simp [hui, huj, hij]; ring
            · by_cases hvj : v = j
              · subst hvj; simp [hui, huj, hij.symm]; ring
              · simp [hui, huj, hvi, hvj]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      by_cases hui : u = i <;> by_cases huj : u = j <;> simp [hui, huj]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hs1 : ∑ u : V, (if u = i then ∑ v ∈ F.neighborFinset u, e v else 0) =
        ∑ l ∈ F.neighborFinset i, e l := by simp
    have hs2 : ∑ u : V, (if u = j then ∑ v ∈ F.neighborFinset u, e v else 0) =
        ∑ l ∈ F.neighborFinset j, e l := by simp
    have hs3 : ∑ u : V, ∑ v ∈ F.neighborFinset u, (if v = i then e u else 0) =
        ∑ l ∈ F.neighborFinset i, e l := by
      have hsub : ∀ u : V, ∑ v ∈ F.neighborFinset u, (if v = i then e u else 0) =
          if u ∈ F.neighborFinset i then e u else 0 := by
        intro u
        rw [Finset.sum_ite_eq']
        by_cases h : i ∈ F.neighborFinset u
        · have h' : u ∈ F.neighborFinset i := by
            simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using h
          simp [h, h']
        · have h' : u ∉ F.neighborFinset i := by
            simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using h
          simp [h, h']
      simp_rw [hsub]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hs4 : ∑ u : V, ∑ v ∈ F.neighborFinset u, (if v = j then e u else 0) =
        ∑ l ∈ F.neighborFinset j, e l := by
      have hsub : ∀ u : V, ∑ v ∈ F.neighborFinset u, (if v = j then e u else 0) =
          if u ∈ F.neighborFinset j then e u else 0 := by
        intro u
        rw [Finset.sum_ite_eq']
        by_cases h : j ∈ F.neighborFinset u
        · have h' : u ∈ F.neighborFinset j := by
            simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using h
          simp [h, h']
        · have h' : u ∉ F.neighborFinset j := by
            simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm] using h
          simp [h, h']
      simp_rw [hsub]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hs1, hs2, hs3, hs4]
    ring
  have hrew : compPsiDelta F d e' (nF + 1) - compPsiDelta F d e nF =
      ((∑ v : V, compTheta F d v * e' v) - (∑ v : V, compTheta F d v * e v)) -
      (1 / meanDeg d) * (edgeQuadSum F e' - edgeQuadSum F e) -
      (2 * compTau F d + compTau2 F d) := by
    unfold compPsiDelta; ring
  rw [hrew, hlin, hquad]
  ring

omit [DecidableEq V] in
/-- Weighted average of `1` under degree weights `(h + σ_{j'})/(N h)` equals `1`. -/
theorem weighted_avg_one (hN : 0 < Fintype.card V) {d : V → ℝ} (hh : meanDeg d ≠ 0) :
    ∑ j : V, (meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d) = 1 := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_sigma_eq_zero hN d, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact div_self (mul_ne_zero hN0 hh)

omit [DecidableEq V] in
/-- **Exact Degree-Weighted Mean of `σ_{j'}`:** `∑ ((h + σ_j)/(N h)) σ_j = β`. -/
theorem weighted_avg_sigma (hN : 0 < Fintype.card V) {d : V → ℝ} :
    ∑ j : V, ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * sigma d j =
      varBeta d := by
  unfold varBeta varPotential
  have hrewrite : ∀ j : V,
      ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * sigma d j =
      (meanDeg d * sigma d j + (sigma d j) ^ 2) / ((Fintype.card V : ℝ) * meanDeg d) := by
    intro j; ring
  simp_rw [hrewrite, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sigma_eq_zero hN d, mul_zero, zero_add]

omit [DecidableEq V] in
/-- **Exact Degree-Weighted Mean of `φ_{j'}`:** `∑ ((h + σ_j)/(N h)) φ_j = φ̄ + τ`. -/
theorem weighted_avg_forbDeg (hN : 0 < Fintype.card V) (F : SimpleGraph V) {d : V → ℝ}
    (hh : meanDeg d ≠ 0) :
    ∑ j : V, ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * forbDeg F j =
      meanForbDeg F + compTau F d := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold meanForbDeg compTau
  have hrewrite : ∀ j : V,
      ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * forbDeg F j =
      forbDeg F j / (Fintype.card V : ℝ) +
      (1 / ((Fintype.card V : ℝ) * meanDeg d)) * (sigma d j * forbDeg F j) := by
    intro j
    field_simp [hN0, hh]
  simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]

omit [DecidableEq V] in
/-- **Exact Degree-Weighted Mean of `θ_{j'}`:** `∑ ((h + σ_j)/(N h)) θ_j = τ + τ_2`. -/
theorem weighted_avg_compTheta (hN : 0 < Fintype.card V) (F : SimpleGraph V) {d : V → ℝ}
    (hh : meanDeg d ≠ 0) :
    ∑ j : V, ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * compTheta F d j =
      compTau F d + compTau2 F d := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hswap1 : ∑ j : V, ∑ l ∈ F.neighborFinset j, sigma d l =
      ∑ l : V, sigma d l * forbDeg F l := by
    have h1 : ∑ j : V, ∑ l ∈ F.neighborFinset j, sigma d l =
        ∑ j : V, ∑ l : V, (if l ∈ F.neighborFinset j then sigma d l else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsym : ∀ j : V, (if l ∈ F.neighborFinset j then sigma d l else 0) =
        if j ∈ F.neighborFinset l then sigma d l else 0 := by
      intro j
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    simp_rw [hsym]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, forbDeg, mul_comm]
  have hsplit : ∀ j : V,
      ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) * compTheta F d j =
      (1 / ((Fintype.card V : ℝ) * meanDeg d)) * (∑ l ∈ F.neighborFinset j, sigma d l) +
      (1 / ((Fintype.card V : ℝ) * (meanDeg d) ^ 2)) *
        (∑ l ∈ F.neighborFinset j, sigma d j * sigma d l) := by
    intro j
    unfold compTheta
    rw [← Finset.mul_sum]
    field_simp [hN0, hh]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap1]
  unfold compTau compTau2 edgeQuadSum
  have hquad_eq : ∑ j : V, sigma d j * ∑ l ∈ F.neighborFinset j, sigma d l =
      ∑ j : V, ∑ l ∈ F.neighborFinset j, sigma d j * sigma d l :=
    Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [← hquad_eq]
  ring

omit [DecidableEq V] in
/-- **All-Vertex Algebraic Average Cancellation Sub-Step (Section 13 compensated local-law algebraic fragment).**
Averaging the compensated one-pair term `(φ_i + φ_{j'} - φ̄) + Φ_comp(i, j'; F, d)` over **all**
`j' ∈ V` (including `j' = i` and forbidden neighbors `j' ∈ F_i`) with degree weights
`(h + σ_{j'}) / (N h)` cancels `β, β², β σ_i, τ, τ_2` identically, leaving `σ_i / h + φ_i + θ_i`.

**Scope note:** This is strictly the all-vertex algebraic average sub-step. It omits the constant
`1`, the codegree term `-|F_i ∩ F_{j'}|`, the restriction to allowed fresh/unoccupied vertices,
and the uniform probabilistic error bounds of the full packing local law in Section 13. -/
theorem compensated_marginal_cancellation_exact (hN : 0 < Fintype.card V)
    (F : SimpleGraph V) {d : V → ℝ} (hh : meanDeg d ≠ 0) (i : V) :
    ∑ j : V, ((meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)) *
        ((forbDeg F i + forbDeg F j - meanForbDeg F) + phiComp F d i j) =
      sigma d i / meanDeg d + forbDeg F i + compTheta F d i := by
  set w : V → ℝ := fun j => (meanDeg d + sigma d j) / ((Fintype.card V : ℝ) * meanDeg d)
  set c_const : ℝ := forbDeg F i - meanForbDeg F + sigma d i / meanDeg d +
    compTheta F d i - 2 * compTau F d - compTau2 F d +
    (varBeta d * sigma d i - varBeta d - (varBeta d) ^ 2) / meanDeg d
  set c_sig : ℝ := (-sigma d i + 1 + varBeta d) / meanDeg d
  have hdecomp : ∀ j : V,
      w j * ((forbDeg F i + forbDeg F j - meanForbDeg F) + phiComp F d i j) =
      c_const * w j + c_sig * (w j * sigma d j) + w j * forbDeg F j + w j * compTheta F d j := by
    intro j
    unfold phiComp
    dsimp only [c_const, c_sig]
    ring
  have hsum : ∑ j : V, w j * ((forbDeg F i + forbDeg F j - meanForbDeg F) + phiComp F d i j) =
      c_const * (∑ j : V, w j) + c_sig * (∑ j : V, w j * sigma d j) +
      (∑ j : V, w j * forbDeg F j) + (∑ j : V, w j * compTheta F d j) := by
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ∑ j : V, w j * ((forbDeg F i + forbDeg F j - meanForbDeg F) + phiComp F d i j) = _
  rw [hsum]
  dsimp only [w]
  rw [weighted_avg_one hN hh, weighted_avg_sigma hN, weighted_avg_forbDeg hN F hh,
    weighted_avg_compTheta hN F hh]
  dsimp only [c_const, c_sig]
  ring

end CompensatedLocalLaw

/-! ## Part 2: Exact Finite Edge-Deletion Telescoping Identity (Section 13) -/

section ExactTelescoping

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Abel summation-by-parts identity over `t ∈ Finset.range M`. -/
theorem abel_summation_by_parts (A B : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range M, (A (t + 1) - A t) * B (t + 1) =
      A M * B M - A 0 * B 0 - ∑ t ∈ Finset.range M, A t * (B (t + 1) - B t) := by
  have htele : ∑ t ∈ Finset.range M, (A (t + 1) * B (t + 1) - A t * B t) =
      A M * B M - A 0 * B 0 :=
    Finset.sum_range_sub (fun t => A t * B t) M
  have hsplit : ∑ t ∈ Finset.range M, (A (t + 1) * B (t + 1) - A t * B t) =
      (∑ t ∈ Finset.range M, (A (t + 1) - A t) * B (t + 1)) +
      (∑ t ∈ Finset.range M, A t * (B (t + 1) - B t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- One edge-deletion step relating `(F_prev, d_prev)` to `(F_next, d_next)` along edge `ab`. -/
structure EdgeDeletionStep (F_prev F_next : SimpleGraph V) (d_prev d_next : V → ℝ) (a b : V) :
    Prop where
  hab : a ≠ b
  hadj : F_prev.Adj a b
  hF : ∀ u v, F_next.Adj u v ↔ F_prev.Adj u v ∧ s(u, v) ≠ s(a, b)
  hd : ∀ v, d_next v = d_prev v + (if v = a then 1 else 0) + (if v = b then 1 else 0)

theorem EdgeDeletionStep.meanDeg_eq {F_prev F_next : SimpleGraph V} {d_prev d_next : V → ℝ}
    {a b : V} (hs : EdgeDeletionStep F_prev F_next d_prev d_next a b) :
    meanDeg d_next = meanDeg d_prev + 2 / (Fintype.card V : ℝ) := by
  unfold meanDeg degSum
  have hsum : ∑ v : V, d_next v = (∑ v : V, d_prev v) + 2 := by
    simp_rw [hs.hd, Finset.sum_add_distrib]
    simp; ring
  rw [hsum, add_div]

theorem EdgeDeletionStep.sigma_prev_eq {F_prev F_next : SimpleGraph V} {d_prev d_next : V → ℝ}
    {a b : V} (hs : EdgeDeletionStep F_prev F_next d_prev d_next a b) (v : V) :
    sigma d_prev v = sigma d_next v -
      ((if v = a then 1 else 0) + (if v = b then 1 else 0) - 2 / (Fintype.card V : ℝ)) := by
  unfold sigma
  rw [hs.hd v, hs.meanDeg_eq]
  ring

/-- **Exact Group I (`Q_t - Q_{t-1}`) Step Identity (Section 13 Group I).** -/
theorem quadPotential_step_exact (hN : 0 < Fintype.card V)
    {F_prev F_next : SimpleGraph V} {d_prev d_next : V → ℝ} {a b : V}
    (hs : EdgeDeletionStep F_prev F_next d_prev d_next a b)
    (hh : meanDeg d_next ≠ 0) :
    let N : ℝ := (Fintype.card V : ℝ)
    let h := meanDeg d_next
    let Q_prev := edgeQuadSum F_prev (sigma d_prev)
    let Q_next := edgeQuadSum F_next (sigma d_next)
    let R₁ := (2 * (sigma d_next a + sigma d_next b) -
        2 * (forbDeg F_next a + forbDeg F_next b) - 4) / (N ^ 2 * h) +
      (4 * (F_next.edgeFinset.card : ℝ) + 4) / (N ^ 3 * h)
    ((-sigma d_next a * sigma d_next b + sigma d_next a + sigma d_next b) / h +
      compTheta F_next d_next a + compTheta F_next d_next b -
      2 * compTau F_next d_next - compTau2 F_next d_next) / N =
    (Q_next - Q_prev) / (N * h) - compTau2 F_next d_next / N + 1 / (N * h) + R₁ := by
  dsimp only
  set N : ℝ := (Fintype.card V : ℝ)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set h := meanDeg d_next
  set δ : V → ℝ := fun v => (if v = a then 1 else 0) + (if v = b then 1 else 0) - 2 / N
  have hsplit_prev : edgeQuadSum F_prev (sigma d_prev) =
      sigma d_prev a * sigma d_prev b + edgeQuadSum F_next (sigma d_prev) := by
    rw [edgeQuadSum_eq_sum_edgeFinset, edgeQuadSum_eq_sum_edgeFinset]
    have hnotmem : s(a, b) ∉ F_next.edgeFinset := by
      simp [SimpleGraph.mem_edgeFinset, hs.hF]
    have hins : F_prev.edgeFinset = insert s(a, b) F_next.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert, hs.hF]
        constructor
        · intro huv
          by_cases hEq : s(u, v) = s(a, b)
          · exact Or.inl hEq
          · exact Or.inr ⟨huv, hEq⟩
        · rintro (hEq | ⟨huv, _⟩)
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hs.hadj
            · exact hs.hadj.symm
          · exact huv
    rw [hins, Finset.sum_insert hnotmem]
    simp only [Sym2.lift_mk]
  have hdiff_next : edgeQuadSum F_next (sigma d_next) - edgeQuadSum F_next (sigma d_prev) =
      h * (compTheta F_next d_next a + compTheta F_next d_next b - 2 * compTau F_next d_next) +
      (2 / N) * (forbDeg F_next a + forbDeg F_next b) -
      (4 / N ^ 2) * (F_next.edgeFinset.card : ℝ) := by
    have hnotadj_next : ¬ F_next.Adj a b := by simp [hs.hF]
    have hterm : ∀ u : V, ∀ v ∈ F_next.neighborFinset u,
        sigma d_next u * sigma d_next v - sigma d_prev u * sigma d_prev v =
        δ u * sigma d_next v + δ v * sigma d_next u - δ u * δ v := by
      intro u v _
      rw [hs.sigma_prev_eq u, hs.sigma_prev_eq v]
      dsimp only [δ, N]
      ring
    have hS1 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v =
        h * (compTheta F_next d_next a + compTheta F_next d_next b - 2 * compTau F_next d_next) := by
      have h1 : ∀ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v =
          (if u = a then ∑ v ∈ F_next.neighborFinset u, sigma d_next v else 0) +
          (if u = b then ∑ v ∈ F_next.neighborFinset u, sigma d_next v else 0) -
          (2 / N) * ∑ v ∈ F_next.neighborFinset u, sigma d_next v := by
        intro u
        rw [← Finset.mul_sum]
        dsimp only [δ]
        rcases eq_or_ne u a with rfl | hua
        · simp [hs.hab]; ring
        · rcases eq_or_ne u b with rfl | hub
          · simp [hs.hab.symm]; ring
          · simp [hua, hub]
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, sigma d_next v =
          ∑ v : V, sigma d_next v * forbDeg F_next v := by
        have h' : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, sigma d_next v =
            ∑ u : V, ∑ v : V, (if v ∈ F_next.neighborFinset u then sigma d_next v else 0) :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h', Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : ∀ u : V, (if v ∈ F_next.neighborFinset u then sigma d_next v else 0) =
            if u ∈ F_next.neighborFinset v then sigma d_next v else 0 := fun u => by
          simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        simp_rw [hsym]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, forbDeg, mul_comm]
      rw [hswap]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold compTheta compTau
      have hN0' : (Fintype.card V : ℝ) ≠ 0 := hN0
      have hh' : meanDeg d_next ≠ 0 := hh
      dsimp only [h, N]
      field_simp [hN0', hh']

    have hS2 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ v * sigma d_next u =
        ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v := by
      have h1 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ v * sigma d_next u =
          ∑ u : V, ∑ v : V, (if v ∈ F_next.neighborFinset u then δ v * sigma d_next u else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h2 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v =
          ∑ u : V, ∑ v : V, (if v ∈ F_next.neighborFinset u then δ u * sigma d_next v else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    have hS3 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * δ v =
        -(4 / N) * (forbDeg F_next a + forbDeg F_next b) +
        (8 / N ^ 2) * (F_next.edgeFinset.card : ℝ) := by
      have hpt : ∀ u : V, ∀ v ∈ F_next.neighborFinset u,
          δ u * δ v =
          -(2 / N) * ((if u = a then 1 else 0) + (if u = b then 1 else 0)) -
          (2 / N) * ((if v = a then 1 else 0) + (if v = b then 1 else 0)) + 4 / N ^ 2 := by
        intro u v hv
        have hadj : F_next.Adj u v := (SimpleGraph.mem_neighborFinset F_next u v).mp hv
        have hne : u ≠ v := hadj.ne
        set Iu : ℝ := (if u = a then 1 else 0) + (if u = b then 1 else 0)
        set Iv : ℝ := (if v = a then 1 else 0) + (if v = b then 1 else 0)
        have hzero : Iu * Iv = 0 := by
          dsimp only [Iu, Iv]
          by_cases hua : u = a
          · subst hua
            have hva : v ≠ u := hne.symm
            have hvb : v ≠ b := fun h => by subst h; exact hnotadj_next hadj
            simp [hva, hvb]
          · by_cases hub : u = b
            · subst hub
              have hva : v ≠ a := fun h => by subst h; exact hnotadj_next hadj.symm
              have hvb : v ≠ u := hne.symm
              simp [hva, hvb]
            · simp [hua, hub]
        have hδu : δ u = Iu - 2 / N := rfl
        have hδv : δ v = Iv - 2 / N := rfl
        rw [hδu, hδv]
        calc (Iu - 2 / N) * (Iv - 2 / N)
            = Iu * Iv - (2 / N) * Iu - (2 / N) * Iv + 4 / N ^ 2 := by ring
          _ = -(2 / N) * Iu - (2 / N) * Iv + 4 / N ^ 2 := by rw [hzero]; ring
      have hrew : ∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * δ v =
          ∑ u : V, ∑ v ∈ F_next.neighborFinset u,
            (-(2 / N) * ((if u = a then 1 else 0) + (if u = b then 1 else 0)) -
            (2 / N) * ((if v = a then 1 else 0) + (if v = b then 1 else 0)) + 4 / N ^ 2) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => hpt u v hv
      rw [hrew]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ u : V, ∑ _v ∈ F_next.neighborFinset u,
          (-(2 / N) * ((if u = a then (1 : ℝ) else 0) + (if u = b then 1 else 0))) =
          -(2 / N) * (forbDeg F_next a + forbDeg F_next b) := by
        have h1 : ∀ u : V, ∑ _v ∈ F_next.neighborFinset u,
            (-(2 / N) * ((if u = a then (1 : ℝ) else 0) + (if u = b then 1 else 0))) =
            (if u = a then -(2 / N) * forbDeg F_next u else 0) +
            (if u = b then -(2 / N) * forbDeg F_next u else 0) := by
          intro u
          rw [Finset.sum_const, nsmul_eq_mul, ← forbDeg]
          rcases eq_or_ne u a with rfl | hua
          · simp [hs.hab]; ring
          · rcases eq_or_ne u b with rfl | hub
            · simp [hs.hab.symm]; ring
            · simp [hua, hub]
        simp_rw [h1, Finset.sum_add_distrib]
        simp; ring
      have hB : ∑ u : V, ∑ v ∈ F_next.neighborFinset u,
          ((2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0))) =
          (2 / N) * (forbDeg F_next a + forbDeg F_next b) := by
        have h1 : ∑ u : V, ∑ v ∈ F_next.neighborFinset u,
            ((2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0))) =
            ∑ u : V, ∑ v : V, (if v ∈ F_next.neighborFinset u then
              (2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0)) else 0) :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1, Finset.sum_comm]
        have h2 : ∀ v : V, ∑ u : V, (if v ∈ F_next.neighborFinset u then
            (2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0)) else 0) =
            (if v = a then (2 / N) * forbDeg F_next v else 0) +
            (if v = b then (2 / N) * forbDeg F_next v else 0) := by
          intro v
          have hsym : ∀ u : V, (if v ∈ F_next.neighborFinset u then
              (2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0)) else 0) =
              if u ∈ F_next.neighborFinset v then
              (2 / N) * ((if v = a then (1 : ℝ) else 0) + (if v = b then 1 else 0)) else 0 := by
            intro u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
          simp_rw [hsym]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← forbDeg]
          rcases eq_or_ne v a with rfl | hva
          · simp [hs.hab]; ring
          · rcases eq_or_ne v b with rfl | hvb
            · simp [hs.hab.symm]; ring
            · simp [hva, hvb]
        simp_rw [h2, Finset.sum_add_distrib]
        simp; ring
      have hC : ∑ u : V, ∑ _v ∈ F_next.neighborFinset u, (4 / N ^ 2 : ℝ) =
          (8 / N ^ 2) * (F_next.edgeFinset.card : ℝ) := by
        have hdeg : ∑ u : V, ((F_next.neighborFinset u).card : ℝ) =
            2 * (F_next.edgeFinset.card : ℝ) := by
          have h1 := edgeQuadSum_eq_sum_edgeFinset F_next (fun _ => (1 : ℝ))
          unfold edgeQuadSum at h1
          have hrhs : ∑ e ∈ F_next.edgeFinset,
              Sym2.lift ⟨fun _ _ => (1 : ℝ) * 1, fun _ _ => mul_comm _ _⟩ e =
              (F_next.edgeFinset.card : ℝ) := by
            have : ∀ e ∈ F_next.edgeFinset,
                Sym2.lift ⟨fun _ _ => (1 : ℝ) * 1, fun _ _ => mul_comm _ _⟩ e = (1 : ℝ) := by
              intro e _; induction e using Sym2.ind with | _ x y => simp
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hlhs : ∑ u : V, ∑ _v ∈ F_next.neighborFinset u, ((1 : ℝ) * 1) =
              ∑ u : V, ((F_next.neighborFinset u).card : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => by simp
          rw [hlhs, hrhs] at h1
          linarith
        calc ∑ u : V, ∑ _v ∈ F_next.neighborFinset u, (4 / N ^ 2 : ℝ)
            = ∑ u : V, ((F_next.neighborFinset u).card : ℝ) * (4 / N ^ 2) :=
              Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (∑ u : V, ((F_next.neighborFinset u).card : ℝ)) * (4 / N ^ 2) := by
              rw [Finset.sum_mul]
          _ = (2 * (F_next.edgeFinset.card : ℝ)) * (4 / N ^ 2) := by rw [hdeg]
          _ = (8 / N ^ 2) * (F_next.edgeFinset.card : ℝ) := by ring
      rw [hA, hB, hC]
      ring
    unfold edgeQuadSum
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hrew : ∑ u : V, ((∑ v ∈ F_next.neighborFinset u, sigma d_next u * sigma d_next v) -
        (∑ v ∈ F_next.neighborFinset u, sigma d_prev u * sigma d_prev v)) =
        (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v) +
        (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ v * sigma d_next u) -
        (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * δ v) := by
      calc ∑ u : V, ((∑ v ∈ F_next.neighborFinset u, sigma d_next u * sigma d_next v) -
              (∑ v ∈ F_next.neighborFinset u, sigma d_prev u * sigma d_prev v))
          = ∑ u : V, ∑ v ∈ F_next.neighborFinset u,
              (δ u * sigma d_next v + δ v * sigma d_next u - δ u * δ v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v hv => hterm u v hv
        _ = (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * sigma d_next v) +
            (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ v * sigma d_next u) -
            (∑ u : V, ∑ v ∈ F_next.neighborFinset u, δ u * δ v) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrew, hS2, hS1, hS3]
    ring
  have hremoved : -sigma d_prev a * sigma d_prev b =
      -sigma d_next a * sigma d_next b + sigma d_next a + sigma d_next b - 1 -
      (2 / N) * (sigma d_next a + sigma d_next b) + 4 / N - 4 / N ^ 2 := by
    have ha : sigma d_prev a = sigma d_next a - (1 - 2 / N) := by
      have := hs.sigma_prev_eq a
      simp [hs.hab] at this
      dsimp only [N]
      linarith
    have hb : sigma d_prev b = sigma d_next b - (1 - 2 / N) := by
      have := hs.sigma_prev_eq b
      simp [hs.hab.symm] at this
      dsimp only [N]
      linarith
    rw [ha, hb]
    ring
  have hQdiff : edgeQuadSum F_next (sigma d_next) - edgeQuadSum F_prev (sigma d_prev) =
      (-sigma d_next a * sigma d_next b + sigma d_next a + sigma d_next b) +
      h * (compTheta F_next d_next a + compTheta F_next d_next b - 2 * compTau F_next d_next) - 1 +
      (2 / N) * (forbDeg F_next a + forbDeg F_next b - sigma d_next a - sigma d_next b + 2) -
      (4 / N ^ 2) * ((F_next.edgeFinset.card : ℝ) + 1) := by
    have hcomb : edgeQuadSum F_next (sigma d_next) - edgeQuadSum F_prev (sigma d_prev) =
        (edgeQuadSum F_next (sigma d_next) - edgeQuadSum F_next (sigma d_prev)) +
        (-sigma d_prev a * sigma d_prev b) := by
      rw [hsplit_prev]; ring
    rw [hcomb, hdiff_next, hremoved]
    ring
  rw [hQdiff]
  field_simp [hN0, hh]
  ring

/-- **Exact Group II (`V_t - V_{t-1}` and `β`-Term) Step Identity (Section 13 Group II).** -/
theorem varPotential_step_exact (hN : 0 < Fintype.card V)
    {F_prev F_next : SimpleGraph V} {d_prev d_next : V → ℝ} {a b : V}
    (hs : EdgeDeletionStep F_prev F_next d_prev d_next a b)
    (hh : meanDeg d_next ≠ 0) :
    let N : ℝ := (Fintype.card V : ℝ)
    let h := meanDeg d_next
    let V_prev := varPotential d_prev
    let V_next := varPotential d_next
    V_next - V_prev = 2 * (sigma d_next a + sigma d_next b) - 2 + 4 / N ∧
    (varBeta d_next * (sigma d_next a + sigma d_next b) - varBeta d_next - (varBeta d_next) ^ 2) /
      (N * h) =
    (V_next ^ 2 - V_prev ^ 2) / (4 * N ^ 2 * h ^ 2) - V_next ^ 2 / (N ^ 3 * h ^ 3) +
      (V_next - V_prev) ^ 2 / (4 * N ^ 2 * h ^ 2) - 2 * V_next / (N ^ 3 * h ^ 2) := by
  dsimp only
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set δ : V → ℝ := fun v =>
    (if v = a then 1 else 0) + (if v = b then 1 else 0) - 2 / (Fintype.card V : ℝ)
  have hVdiff : varPotential d_next - varPotential d_prev =
      2 * (sigma d_next a + sigma d_next b) - 2 + 4 / (Fintype.card V : ℝ) := by
    unfold varPotential
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, (sigma d_next v) ^ 2 - (sigma d_prev v) ^ 2 =
        2 * sigma d_next v * δ v - (δ v) ^ 2 := by
      intro v; rw [hs.sigma_prev_eq v]; dsimp only [δ]; ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    have hlin : ∑ v : V, 2 * sigma d_next v * δ v = 2 * (sigma d_next a + sigma d_next b) := by
      have h1 : ∀ v : V, 2 * sigma d_next v * δ v =
          (if v = a then 2 * sigma d_next v else 0) +
          (if v = b then 2 * sigma d_next v else 0) -
          (4 / (Fintype.card V : ℝ)) * sigma d_next v := by
        intro v; dsimp only [δ]
        rcases eq_or_ne v a with rfl | hva
        · simp [hs.hab]; ring
        · rcases eq_or_ne v b with rfl | hvb
          · simp [hs.hab.symm]; ring
          · simp [hva, hvb]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_sigma_eq_zero hN d_next]
      simp; ring
    have hsq : ∑ v : V, (δ v) ^ 2 = 2 - 4 / (Fintype.card V : ℝ) := by
      have h1 : ∀ v : V, (δ v) ^ 2 =
          (if v = a then 1 - 4 / (Fintype.card V : ℝ) else 0) +
          (if v = b then 1 - 4 / (Fintype.card V : ℝ) else 0) +
          4 / (Fintype.card V : ℝ) ^ 2 := by
        intro v; dsimp only [δ]
        rcases eq_or_ne v a with rfl | hva
        · simp [hs.hab]; ring
        · rcases eq_or_ne v b with rfl | hvb
          · simp [hs.hab.symm]; ring
          · simp [hva, hvb]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp [hN0]
      ring
    rw [hlin, hsq]; ring
  refine ⟨hVdiff, ?_⟩
  have hsig : sigma d_next a + sigma d_next b - 1 =
      (varPotential d_next - varPotential d_prev) / 2 - 2 / (Fintype.card V : ℝ) := by
    rw [hVdiff]; ring
  unfold varBeta
  rw [show (varPotential d_next / ((Fintype.card V : ℝ) * meanDeg d_next) *
        (sigma d_next a + sigma d_next b) -
      varPotential d_next / ((Fintype.card V : ℝ) * meanDeg d_next) -
      (varPotential d_next / ((Fintype.card V : ℝ) * meanDeg d_next)) ^ 2) /
      ((Fintype.card V : ℝ) * meanDeg d_next) =
      (varPotential d_next / ((Fintype.card V : ℝ) * meanDeg d_next) *
        (sigma d_next a + sigma d_next b - 1) -
      (varPotential d_next / ((Fintype.card V : ℝ) * meanDeg d_next)) ^ 2) /
      ((Fintype.card V : ℝ) * meanDeg d_next) by ring]
  rw [hsig]
  field_simp [hN0, hh]
  ring

/-- **Exact Finite Edge-Deletion Telescoping Identity (Section 13 edge-deletion telescoping finite core).**
Along any sequence of `M` edge deletions from `F 0` to `F M = ⊥`, the finite sum
`∑_{t=0}^{M-1} Φ_comp(a_t, b_t; F_{t+1}, d_{t+1}) / N` equals the boundary potentials
`-Q_0 / (N h_0) + V_M² / (4 N² h_M²) - V_0² / (4 N² h_0²)` plus the harmonic sum
`∑ 1/(N h_{t+1})` and three explicit path-dependent remainder sums `R₁`, `R_abel_Q`, `R_abel_V`.

**Scope note:** This theorem proves the exact finite algebraic identity only. It does NOT prove
uniform `O(·)` bounds on the three remainder sums, harmonic-to-logarithm replacement, residual
endpoint potentials when `F M ≠ ⊥`, or path independence of the original sum. -/
theorem compensated_edge_deletion_telescoping_exact (hN : 0 < Fintype.card V) (M : ℕ)
    (F : ℕ → SimpleGraph V) (d : ℕ → V → ℝ) (a b : ℕ → V)
    (hsteps : ∀ t < M, EdgeDeletionStep (F t) (F (t + 1)) (d t) (d (t + 1)) (a t) (b t))
    (hFM : F M = ⊥)
    (hh : ∀ t ≤ M, meanDeg (d t) ≠ 0) :
    let N : ℝ := (Fintype.card V : ℝ)
    let Q := fun t => edgeQuadSum (F t) (sigma (d t))
    let Vs := fun t => varPotential (d t)
    let ht := fun t => meanDeg (d t)
    let R₁ := fun t =>
      (2 * (sigma (d (t + 1)) (a t) + sigma (d (t + 1)) (b t)) -
        2 * (forbDeg (F (t + 1)) (a t) + forbDeg (F (t + 1)) (b t)) - 4) / (N ^ 2 * ht (t + 1)) +
      (4 * ((F (t + 1)).edgeFinset.card : ℝ) + 4) / (N ^ 3 * ht (t + 1))
    let R_abel_Q := fun t =>
      2 * Q t / (N ^ 2 * ht t * ht (t + 1)) - compTau2 (F (t + 1)) (d (t + 1)) / N
    let R_abel_V := fun t =>
      Vs t ^ 2 / (4 * N ^ 2) * (1 / ht t ^ 2 - 1 / ht (t + 1) ^ 2) -
      Vs (t + 1) ^ 2 / (N ^ 3 * ht (t + 1) ^ 3) +
      (Vs (t + 1) - Vs t) ^ 2 / (4 * N ^ 2 * ht (t + 1) ^ 2) -
      2 * Vs (t + 1) / (N ^ 3 * ht (t + 1) ^ 2)
    ∑ t ∈ Finset.range M, phiComp (F (t + 1)) (d (t + 1)) (a t) (b t) / N =
      (∑ t ∈ Finset.range M, 1 / (N * ht (t + 1))) -
      Q 0 / (N * ht 0) +
      Vs M ^ 2 / (4 * N ^ 2 * ht M ^ 2) -
      Vs 0 ^ 2 / (4 * N ^ 2 * ht 0 ^ 2) +
      (∑ t ∈ Finset.range M, R₁ t) +
      (∑ t ∈ Finset.range M, R_abel_Q t) +
      (∑ t ∈ Finset.range M, R_abel_V t) := by
  dsimp only
  set N : ℝ := (Fintype.card V : ℝ)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  set Q := fun t => edgeQuadSum (F t) (sigma (d t))
  set Vs := fun t => varPotential (d t)
  set ht := fun t => meanDeg (d t)
  have hQM : Q M = 0 := by
    dsimp only [Q]
    rw [hFM]
    unfold edgeQuadSum
    simp
  have hstep_sum : ∀ t ∈ Finset.range M,
      phiComp (F (t + 1)) (d (t + 1)) (a t) (b t) / N =
      (Q (t + 1) - Q t) * (1 / (N * ht (t + 1))) +
      (Vs (t + 1) ^ 2 - Vs t ^ 2) * (1 / (4 * N ^ 2 * ht (t + 1) ^ 2)) +
      1 / (N * ht (t + 1)) +
      ((2 * (sigma (d (t + 1)) (a t) + sigma (d (t + 1)) (b t)) -
          2 * (forbDeg (F (t + 1)) (a t) + forbDeg (F (t + 1)) (b t)) - 4) /
          (N ^ 2 * ht (t + 1)) +
        (4 * ((F (t + 1)).edgeFinset.card : ℝ) + 4) / (N ^ 3 * ht (t + 1))) -
      compTau2 (F (t + 1)) (d (t + 1)) / N -
      Vs (t + 1) ^ 2 / (N ^ 3 * ht (t + 1) ^ 3) +
      (Vs (t + 1) - Vs t) ^ 2 / (4 * N ^ 2 * ht (t + 1) ^ 2) -
      2 * Vs (t + 1) / (N ^ 3 * ht (t + 1) ^ 2) := by
    intro t htM
    have htlt : t < M := Finset.mem_range.mp htM
    have hs := hsteps t htlt
    have hh1 : ht (t + 1) ≠ 0 := hh (t + 1) (Nat.succ_le_of_lt htlt)
    have h1 := quadPotential_step_exact hN hs hh1
    have h2 := (varPotential_step_exact hN hs hh1).2
    have hphi : phiComp (F (t + 1)) (d (t + 1)) (a t) (b t) / N =
        ((-sigma (d (t + 1)) (a t) * sigma (d (t + 1)) (b t) +
            sigma (d (t + 1)) (a t) + sigma (d (t + 1)) (b t)) / ht (t + 1) +
          compTheta (F (t + 1)) (d (t + 1)) (a t) +
          compTheta (F (t + 1)) (d (t + 1)) (b t) -
          2 * compTau (F (t + 1)) (d (t + 1)) -
          compTau2 (F (t + 1)) (d (t + 1))) / N +
        (varBeta (d (t + 1)) * (sigma (d (t + 1)) (a t) + sigma (d (t + 1)) (b t)) -
          varBeta (d (t + 1)) - (varBeta (d (t + 1))) ^ 2) / (N * ht (t + 1)) := by
      unfold phiComp; dsimp only [ht]; ring
    rw [hphi, h1, h2]
    dsimp only [Q, Vs, ht]
    ring
  have hAbelQ : ∑ t ∈ Finset.range M, (Q (t + 1) - Q t) * (1 / (N * ht (t + 1))) =
      -Q 0 / (N * ht 0) + ∑ t ∈ Finset.range M, 2 * Q t / (N ^ 2 * ht t * ht (t + 1)) := by
    have hA := abel_summation_by_parts Q (fun t => 1 / (N * ht t)) M
    rw [hQM, zero_mul, zero_sub] at hA
    have hdiff : ∀ t ∈ Finset.range M,
        -(Q t * (1 / (N * ht (t + 1)) - 1 / (N * ht t))) =
        2 * Q t / (N ^ 2 * ht t * ht (t + 1)) := by
      intro t htM
      have htlt : t < M := Finset.mem_range.mp htM
      have h0 : ht t ≠ 0 := hh t (le_of_lt htlt)
      have h1 : ht (t + 1) ≠ 0 := hh (t + 1) (Nat.succ_le_of_lt htlt)
      have hstep_h : ht (t + 1) = ht t + 2 / N := (hsteps t htlt).meanDeg_eq
      have hsub_h : ht (t + 1) - ht t = 2 / N := by linarith
      have hbase : -(Q t * (1 / (N * ht (t + 1)) - 1 / (N * ht t))) =
          Q t * (ht (t + 1) - ht t) / (N * ht t * ht (t + 1)) := by
        field_simp [hN0, h0, h1]
        ring
      rw [hbase, hsub_h]
      field_simp [hN0, h0, h1]

    rw [hA, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl hdiff]
    ring
  have hAbelV : ∑ t ∈ Finset.range M,
        (Vs (t + 1) ^ 2 - Vs t ^ 2) * (1 / (4 * N ^ 2 * ht (t + 1) ^ 2)) =
      Vs M ^ 2 / (4 * N ^ 2 * ht M ^ 2) - Vs 0 ^ 2 / (4 * N ^ 2 * ht 0 ^ 2) +
      ∑ t ∈ Finset.range M, Vs t ^ 2 / (4 * N ^ 2) * (1 / ht t ^ 2 - 1 / ht (t + 1) ^ 2) := by
    have hA := abel_summation_by_parts (fun t => Vs t ^ 2)
      (fun t => 1 / (4 * N ^ 2 * ht t ^ 2)) M
    rw [hA, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hdiff : ∀ t ∈ Finset.range M,
        -(Vs t ^ 2 * (1 / (4 * N ^ 2 * ht (t + 1) ^ 2) - 1 / (4 * N ^ 2 * ht t ^ 2))) =
        Vs t ^ 2 / (4 * N ^ 2) * (1 / ht t ^ 2 - 1 / ht (t + 1) ^ 2) := by
      intro t _; ring
    rw [Finset.sum_congr rfl hdiff]
    ring
  rw [Finset.sum_congr rfl hstep_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hAbelQ, hAbelV]
  ring

end ExactTelescoping

/-! ## Part 3: Palette Variance Corollaries, Invariant-Restricted Decoupling & Taylor Expansion -/

section PaletteAndDecoupling

/-- Uniform finite expectation `uExp f = (∑ x, f x) / |α|` matching `StsV4.Prob.Finite.uExp`. -/
noncomputable def uExp {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

theorem uExp_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uExp (fun _ : α => c) = c := by
  unfold uExp
  have hpos : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c hpos]

/-- **Algebraic Palette Variance Rate from an Assumed Second-Moment Estimate (algebraic sub-step).**
Rewrites `uExp[(f - 1)²] = uExp[f²] - 1` when `uExp f = 1` and propagates the assumed
`1/(6(k-1)) ± 7/(k-1)²` bound. Does NOT import `TdHost.Palettes.palette_moments` or prove the
second-moment estimate on a concrete palette class. -/
theorem palette_variance_rate_from_moments {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (k : ℝ)
    (hmean : uExp f = 1)
    (hmom : |uExp (fun x => (f x) ^ 2) - (1 + 1 / (6 * (k - 1)))| ≤ 7 / (k - 1) ^ 2) :
    |uExp (fun x => (f x - 1) ^ 2) - 1 / (6 * (k - 1))| ≤ 7 / (k - 1) ^ 2 := by
  have hvar : uExp (fun x => (f x - 1) ^ 2) = uExp (fun x => (f x) ^ 2) - 1 := by
    have hpos : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hexp : ∀ x : α, (f x - 1) ^ 2 = (f x) ^ 2 - 2 * f x + 1 := fun x => by ring
    unfold uExp at hmean ⊢
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hsumf : ∑ x : α, f x = (Fintype.card α : ℝ) := by
      have := congrArg (· * (Fintype.card α : ℝ)) hmean
      rwa [div_mul_cancel₀ _ hpos, one_mul] at this
    rw [hsumf]
    field_simp [hpos]
    ring
  rw [hvar]
  have heq : uExp (fun x => (f x) ^ 2) - 1 - 1 / (6 * (k - 1)) =
      uExp (fun x => (f x) ^ 2) - (1 + 1 / (6 * (k - 1))) := by ring
  rwa [heq]

/-- Uniform upper bound `E[(f - 1)²] ≤ 1 / (3k)` for `k ≥ 152` from an assumed second-moment bound
(algebraic sub-step; `TdHost.Palettes.palette_moments` is not imported here). -/
theorem palette_variance_le_inv_three_k {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (k : ℝ) (hk : 152 ≤ k)
    (hmean : uExp f = 1)
    (hmom : |uExp (fun x => (f x) ^ 2) - (1 + 1 / (6 * (k - 1)))| ≤ 7 / (k - 1) ^ 2) :
    uExp (fun x => (f x - 1) ^ 2) ≤ 1 / (3 * k) := by
  have hrate := palette_variance_rate_from_moments f k hmean hmom
  have hup : uExp (fun x => (f x - 1) ^ 2) ≤ 1 / (6 * (k - 1)) + 7 / (k - 1) ^ 2 := by
    linarith [(abs_le.mp hrate).2]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hnum : 1 / (6 * (k - 1)) + 7 / (k - 1) ^ 2 ≤ 1 / (3 * k) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact le_trans hup hnum

/-- Pointwise invariance of a real-valued observable under a symmetry action `act : G → α → α`
(abstracting relabelling invariance `Invariant H ψ` in `StsV4.Colour.Disjoint.transfer`). -/
def ActionInvariant {G α : Type*} (act : G → α → α) (f : α → ℝ) : Prop :=
  ∀ σ : G, ∀ x : α, f (act σ x) = f x

/-- Non-vacuity and closure check for `ActionInvariant`: any symmetry action satisfies post-composition
closure on each coordinate, constant-`1` invariance on tuples, and closure under multiplying a
diagonal-invariant tuple observable by an invariant coordinate lift. -/
theorem actionInvariant_closure {G J : Type*} {X : J → Type*}
    (act : G → ∀ i : J, X i → X i) :
    let diagAct : G → (∀ j : J, X j) → (∀ j : J, X j) := fun σ t j => act σ j (t j)
    (∀ (i : J) (g : X i → ℝ) (h : ℝ → ℝ),
      ActionInvariant (fun σ => act σ i) g →
      ActionInvariant (fun σ => act σ i) (fun x => h (g x))) ∧
    ActionInvariant diagAct (fun _ => (1 : ℝ)) ∧
    (∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      ActionInvariant (fun σ => act σ i) ψ →
      ActionInvariant diagAct φ →
      ActionInvariant diagAct (fun t => ψ (t i) * φ t)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i g h hg σ x
    exact congrArg h (hg σ x)
  · intro _ _
    rfl
  · intro i ψ φ hψ hφ σ t
    dsimp only
    rw [hψ σ (t i), hφ σ t]

/-- **Invariant-Restricted 1-Step Decoupling Induction (abstract recursion; transfer step assumed).**
Restricts the assumed single-coordinate transfer inequality `htransfer` strictly to `InvCoord`-invariant
nonnegative coordinate functions `ψ` and `InvTuple`-invariant nonnegative tuple functions `φ`
(matching `StsV4.Colour.Disjoint.transfer`, where invariance is required on `ψ` and `φ`). Note that `InvTuple := fun _ => True` recovers the case where `transfer`
requires invariance only on `ψ`. Does NOT prove `htransfer` on concrete edge-disjoint degree classes. -/
theorem decoupling_prod_induction {J : Type*} [DecidableEq J]
    {X : J → Type*} {T : Set (∀ i : J, X i)} [Fintype T] [Nonempty T]
    (InvCoord : ∀ i : J, (X i → ℝ) → Prop)
    (InvTuple : ((∀ j : J, X j) → ℝ) → Prop)
    (hinv_one : InvTuple (fun _ => 1))
    (hinv_mul : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → InvTuple φ → InvTuple (fun t => ψ (t i) * φ t))
    (μ : ∀ i : J, (X i → ℝ) → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (htransfer : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → (∀ x, 0 ≤ ψ x) →
      InvTuple φ → (∀ t, 0 ≤ φ t) →
      (∀ t y, φ (Function.update t i y) = φ t) →
      uExp (fun t : T => ψ (t.val i) * φ t.val) ≤
        c * μ i ψ * uExp (fun t : T => φ t.val))
    (ψ : ∀ i : J, X i → ℝ)
    (hinv : ∀ i, InvCoord i (ψ i))
    (hnn : ∀ i x, 0 ≤ ψ i x) (hμnn : ∀ i, 0 ≤ μ i (ψ i)) :
    ∀ s : Finset J,
      uExp (fun t : T => ∏ i ∈ s, ψ i (t.val i)) ≤ c ^ s.card * ∏ i ∈ s, μ i (ψ i) := by
  have hprod_inv : ∀ s : Finset J, InvTuple (fun t : ∀ j : J, X j => ∏ i ∈ s, ψ i (t i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using hinv_one
    | @insert a s ha ih =>
      have hfun : (fun t : ∀ j : J, X j => ∏ i ∈ insert a s, ψ i (t i)) =
          (fun t => ψ a (t a) * ∏ i ∈ s, ψ i (t i)) := by
        ext t; exact Finset.prod_insert ha
      rw [hfun]
      exact hinv_mul a (ψ a) (fun t => ∏ i ∈ s, ψ i (t i)) (hinv a) ih
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
    rw [uExp_const]
  | @insert a s ha ih =>
    have hprod_eq : (fun t : T => ∏ i ∈ insert a s, ψ i (t.val i)) =
        (fun t : T => ψ a (t.val a) * (∏ i ∈ s, ψ i (t.val i))) := by
      ext t; exact Finset.prod_insert ha
    rw [hprod_eq]
    have hφ_nn : ∀ t : ∀ j : J, X j, 0 ≤ ∏ i ∈ s, ψ i (t i) := fun t =>
      Finset.prod_nonneg fun i _ => hnn i (t i)
    have hφ_upd : ∀ (t : ∀ j : J, X j) (y : X a),
        (∏ i ∈ s, ψ i (Function.update t a y i)) = ∏ i ∈ s, ψ i (t i) := by
      intro t y
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Function.update_of_ne hne]
    have hstep := htransfer a (ψ a) (fun t => ∏ i ∈ s, ψ i (t i))
      (hinv a) (hnn a) (hprod_inv s) hφ_nn hφ_upd
    have hfac_nn : 0 ≤ c * μ a (ψ a) := mul_nonneg hc (hμnn a)
    calc uExp (fun t : T => ψ a (t.val a) * ∏ i ∈ s, ψ i (t.val i))
        ≤ c * μ a (ψ a) * uExp (fun t : T => ∏ i ∈ s, ψ i (t.val i)) := hstep
      _ ≤ c * μ a (ψ a) * (c ^ s.card * ∏ i ∈ s, μ i (ψ i)) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = c ^ (insert a s).card * ∏ i ∈ insert a s, μ i (ψ i) := by
          rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha]
          ring

/-- **Invariant-Restricted `|J|`-Fold Product Bound (abstract recursion; transfer step assumed).**
Instantiates `decoupling_prod_induction` at `c = 1 + 6/k` and `s = Finset.univ`. Concrete
edge-disjoint degree classes and `StsV4.Colour.Disjoint.transfer` are not imported here. -/
theorem tuple_product_bound {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} {T : Set (∀ i : J, X i)} [Fintype T] [Nonempty T]
    (InvCoord : ∀ i : J, (X i → ℝ) → Prop)
    (InvTuple : ((∀ j : J, X j) → ℝ) → Prop)
    (hinv_one : InvTuple (fun _ => 1))
    (hinv_mul : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → InvTuple φ → InvTuple (fun t => ψ (t i) * φ t))
    (μ : ∀ i : J, (X i → ℝ) → ℝ) (k : ℝ) (hk : 0 < k)
    (htransfer : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → (∀ x, 0 ≤ ψ x) →
      InvTuple φ → (∀ t, 0 ≤ φ t) →
      (∀ t y, φ (Function.update t i y) = φ t) →
      uExp (fun t : T => ψ (t.val i) * φ t.val) ≤
        (1 + 6 / k) * μ i ψ * uExp (fun t : T => φ t.val))
    (ψ : ∀ i : J, X i → ℝ)
    (hinv : ∀ i, InvCoord i (ψ i))
    (hnn : ∀ i x, 0 ≤ ψ i x) (hμnn : ∀ i, 0 ≤ μ i (ψ i)) :
    uExp (fun t : T => ∏ i : J, ψ i (t.val i)) ≤
      (1 + 6 / k) ^ Fintype.card J * ∏ i : J, μ i (ψ i) := by
  have hc : 0 ≤ 1 + 6 / k := by positivity
  simpa [Finset.card_univ] using
    decoupling_prod_induction InvCoord InvTuple hinv_one hinv_mul μ (1 + 6 / k) hc htransfer ψ
      hinv hnn hμnn Finset.univ

/-- **Invariant-Restricted Centered-Square Product Bound (abstract recursion; transfer & moments assumed).**
Combines invariant-restricted `tuple_product_bound` (assuming `htransfer` on invariant nonnegative
functions) with `palette_variance_le_inv_three_k` (assuming `hmean` and `hmom`).
**Scope note:** Full `TD v2.1` Lemma 6.6 (including `E[∏ f_i²] = 1 + o(1)` and concrete `TdHost`/
`StsV4` palette & disjoint-transfer instantiations) remains paper-only here. -/
theorem tuple_centered_sq_product_O_g {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {T : Set (∀ i : J, X i)} [Fintype T] [Nonempty T]
    (InvCoord : ∀ i : J, (X i → ℝ) → Prop)
    (InvTuple : ((∀ j : J, X j) → ℝ) → Prop)
    (hinv_comp : ∀ (i : J) (g : X i → ℝ) (h : ℝ → ℝ),
      InvCoord i g → InvCoord i (fun x => h (g x)))
    (hinv_one : InvTuple (fun _ => 1))
    (hinv_mul : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → InvTuple φ → InvTuple (fun t => ψ (t i) * φ t))
    (g : ℕ) (hg : Fintype.card J = g - 1) (k : ℝ) (hk : 152 ≤ k)
    (htransfer : ∀ (i : J) (ψ : X i → ℝ) (φ : (∀ j : J, X j) → ℝ),
      InvCoord i ψ → (∀ x, 0 ≤ ψ x) →
      InvTuple φ → (∀ t, 0 ≤ φ t) →
      (∀ t y, φ (Function.update t i y) = φ t) →
      uExp (fun t : T => ψ (t.val i) * φ t.val) ≤
        (1 + 6 / k) * uExp ψ * uExp (fun t : T => φ t.val))
    (f : ∀ i : J, X i → ℝ)
    (hinv_f : ∀ i, InvCoord i (f i))
    (hmean : ∀ i, uExp (f i) = 1)
    (hmom : ∀ i, |uExp (fun x => (f i x) ^ 2) - (1 + 1 / (6 * (k - 1)))| ≤ 7 / (k - 1) ^ 2) :
    uExp (fun t : T => ∏ i : J, (f i (t.val i) - 1) ^ 2) ≤
      (1 + 6 / k) ^ (g - 1) * (1 / (3 * k)) ^ (g - 1) := by
  have hk0 : 0 < k := by linarith
  have hinv_sq : ∀ i : J, InvCoord i (fun x : X i => (f i x - 1) ^ 2) := fun i =>
    hinv_comp i (f i) (fun r => (r - 1) ^ 2) (hinv_f i)
  have hnn : ∀ (i : J) (x : X i), 0 ≤ (f i x - 1) ^ 2 := fun _ _ => sq_nonneg _
  have hμnn : ∀ i : J, 0 ≤ uExp (fun x : X i => (f i x - 1) ^ 2) := fun i => by
    unfold uExp
    exact div_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hprod := tuple_product_bound InvCoord InvTuple hinv_one hinv_mul
    (fun i => @uExp (X i) _) k hk0 htransfer (fun i x => (f i x - 1) ^ 2) hinv_sq hnn hμnn
  have hvar_each : ∀ i : J, uExp (fun x : X i => (f i x - 1) ^ 2) ≤ 1 / (3 * k) := fun i =>
    palette_variance_le_inv_three_k (f i) k hk (hmean i) (hmom i)
  have hvar_prod : ∏ i : J, uExp (fun x : X i => (f i x - 1) ^ 2) ≤
      (1 / (3 * k)) ^ Fintype.card J := by
    have haux : ∀ s : Finset J,
        ∏ i ∈ s, uExp (fun x : X i => (f i x - 1) ^ 2) ≤ (1 / (3 * k)) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hvar_each a) ih
          (Finset.prod_nonneg fun i _ => hμnn i) (by positivity)
    simpa [Finset.card_univ] using haux Finset.univ
  have hc_nn : 0 ≤ (1 + 6 / k) ^ Fintype.card J := by positivity
  rw [← hg]
  exact le_trans hprod (mul_le_mul_of_nonneg_left hvar_prod hc_nn)

/-! ### Exact Taylor Expansion: `((k - 1)² / 2) log((k - 1)/(k - 2)) - k/2 + 1/4 = 1/(6k) + O(k⁻²)` -/

/-- Exact two-sided 5th-order Taylor bracket for `-log(1 - u)` on `[0, 1/2]`:
`u + u²/2 + u³/3 + u⁴/4 ≤ -log(1 - u) ≤ u + u²/2 + u³/3 + u⁴/4 + u⁵/2`. -/
theorem neg_log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 ≤ -Real.log (1 - u) ∧
    -Real.log (1 - u) ≤ u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 2 := by
  have hIcc_lt1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 - t := fun t ht => by linarith [ht.2]
  constructor
  · let F : ℝ → ℝ := fun t => -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt F (t ^ 4 / (1 - t)) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := ne_of_gt (hIcc_lt1 t ht)
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun x => -Real.log (1 - x)) (1 / (1 - t)) t := by
        convert (h1.log h1t).neg using 1
        field_simp [h1t]
      have hpoly : HasDerivAt (fun x => x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4)
          (1 + t + t ^ 2 + t ^ 3) t := by
        have hp1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
          convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
        have hp4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
          convert ((hasDerivAt_pow 4 t).div_const 4) using 1; ring
        exact ((hp1.add hp2).add hp3).add hp4
      convert hlog.sub hpoly using 1
      field_simp [h1t]; ring
    have hmono : MonotoneOn F (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        exact div_nonneg (by positivity) (le_of_lt (hIcc_lt1 t ht'))
    have h0 : F 0 ≤ F u := hmono ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0] at h0
    dsimp only [F] at h0
    linarith
  · let G : ℝ → ℝ := fun t =>
      (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 2) + Real.log (1 - t)
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt G (t ^ 4 * (3 / 2 - 5 / 2 * t) / (1 - t)) t := by
      intro t ht
      have h1t : 1 - t ≠ 0 := ne_of_gt (hIcc_lt1 t ht)
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t :=
        h1.log h1t
      have hpoly : HasDerivAt (fun x => x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 2)
          (1 + t + t ^ 2 + t ^ 3 + 5 / 2 * t ^ 4) t := by
        have hp1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        have hp3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
          convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
        have hp4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
          convert ((hasDerivAt_pow 4 t).div_const 4) using 1; ring
        have hp5 : HasDerivAt (fun x : ℝ => x ^ 5 / 2) (5 / 2 * t ^ 4) t := by
          convert ((hasDerivAt_pow 5 t).div_const 2) using 1; ring
        exact (((hp1.add hp2).add hp3).add hp4).add hp5
      convert hpoly.add hlog using 1
      field_simp [h1t]; ring
    have hmono : MonotoneOn G (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        have hlin : 0 ≤ 3 / 2 - 5 / 2 * t := by linarith [ht'.2]
        have ht4 : 0 ≤ t ^ 4 := by positivity
        exact div_nonneg (mul_nonneg ht4 hlin) (le_of_lt (hIcc_lt1 t ht'))
    have h0 : G 0 ≤ G u := hmono ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0] at h0
    dsimp only [G] at h0
    linarith

/-- **Exact Non-Asymptotic Two-Sided Bracket for the TD v2.1 Palette Logarithm (all `k ≥ 3`).** -/
theorem palette_log_taylor_exact_bounds {k : ℝ} (hk : 3 ≤ k) :
    1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) ≤
      (k - 1) ^ 2 / 2 * Real.log ((k - 1) / (k - 2)) - k / 2 + 1 / 4 ∧
    (k - 1) ^ 2 / 2 * Real.log ((k - 1) / (k - 2)) - k / 2 + 1 / 4 ≤
      1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) := by
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 < k - 2 := by linarith
  set u := 1 / (k - 1)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    dsimp only [u]
    rw [div_le_div_iff₀ hk1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog : Real.log ((k - 1) / (k - 2)) = -Real.log (1 - u) := by
    have h1mu : 1 - u = (k - 2) / (k - 1) := by
      dsimp only [u]; field_simp [ne_of_gt hk1]; ring
    rw [h1mu, Real.log_div (ne_of_gt hk1) (ne_of_gt hk2),
      Real.log_div (ne_of_gt hk2) (ne_of_gt hk1)]
    ring
  have hbounds := neg_log_one_sub_bounds hu0 hu1
  have hfac : 0 ≤ (k - 1) ^ 2 / 2 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hbounds.1 hfac
  have hhi := mul_le_mul_of_nonneg_left hbounds.2 hfac
  have hlo_id : (k - 1) ^ 2 / 2 * (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4) - k / 2 + 1 / 4 =
      1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) := by
    dsimp only [u]; field_simp [ne_of_gt hk1]; ring
  have hhi_id : (k - 1) ^ 2 / 2 * (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 2) -
        k / 2 + 1 / 4 =
      1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) := by
    dsimp only [u]; field_simp [ne_of_gt hk1]; ring
  rw [hlog]
  constructor <;> linarith

/-- **Exact Quantitative Taylor Identity `((k-1)²/2) log((k-1)/(k-2)) - k/2 + 1/4 = 1/(6k) + O(k⁻²)`.**
Explicit error `≤ 1 / k²` for every real `k ≥ 3`. -/
theorem palette_log_taylor_one_over_6k {k : ℝ} (hk : 3 ≤ k) :
    |(k - 1) ^ 2 / 2 * Real.log ((k - 1) / (k - 2)) - k / 2 + 1 / 4 - 1 / (6 * k)| ≤
      1 / k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ⟨hlo, hhi⟩ := palette_log_taylor_exact_bounds hk
  rw [abs_le]
  constructor
  · have hpos : 1 / (6 * k) ≤ 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) := by
      have h1 : 1 / (6 * k) ≤ 1 / (6 * (k - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : 0 ≤ 1 / (8 * (k - 1) ^ 2) := by positivity
      linarith
    have hneg : -(1 / k ^ 2) ≤ 0 := by
      have : 0 ≤ 1 / k ^ 2 := by positivity
      linarith
    linarith
  · have hbound : 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) -
        1 / (6 * k) ≤ 1 / k ^ 2 := by
      have hrew : 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) - 1 / (6 * k) =
          (7 * k ^ 2 - 5 * k + 4) / (24 * k * (k - 1) ^ 3) := by
        field_simp [ne_of_gt hk0, ne_of_gt hk1]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 24 * k * (k - 1) ^ 3 - (7 * k ^ 2 - 5 * k + 4) * k ^ 2 =
          k * (17 * k ^ 3 - 67 * k ^ 2 + 68 * k - 24) := by ring
      have hpoly : 0 ≤ 17 * k ^ 3 - 67 * k ^ 2 + 68 * k - 24 := by
        have : 17 * k ^ 3 - 67 * k ^ 2 + 68 * k - 24 =
            17 * (k - 3) ^ 3 + 86 * (k - 3) ^ 2 + 125 * (k - 3) + 36 := by ring
        rw [this]
        have hk3 : 0 ≤ k - 3 := by linarith
        positivity
      nlinarith
    linarith

/-- **Second-Order Taylor Refinement (`1/(6k) + 7/(24k²) + O(k⁻³)` for all `k ≥ 4`).** -/
theorem palette_log_taylor_second_order {k : ℝ} (hk : 4 ≤ k) :
    |(k - 1) ^ 2 / 2 * Real.log ((k - 1) / (k - 2)) - k / 2 + 1 / 4 -
        (1 / (6 * k) + 7 / (24 * k ^ 2))| ≤ 2 / k ^ 3 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ⟨hlo, hhi⟩ := palette_log_taylor_exact_bounds (by linarith : 3 ≤ k)
  rw [abs_le]
  constructor
  · have h1 : 1 / (6 * k) + 7 / (24 * k ^ 2) ≤
        1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) := by
      have hrew : 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) - (1 / (6 * k) + 7 / (24 * k ^ 2)) =
          (10 * k - 7) / (24 * k ^ 2 * (k - 1) ^ 2) := by
        field_simp [ne_of_gt hk0, ne_of_gt hk1]; ring
      have hpos : 0 ≤ (10 * k - 7) / (24 * k ^ 2 * (k - 1) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hneg : -(2 / k ^ 3) ≤ 0 := by
      have : 0 ≤ 2 / k ^ 3 := by positivity
      linarith
    linarith
  · have h2 : 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) -
        (1 / (6 * k) + 7 / (24 * k ^ 2)) ≤ 2 / k ^ 3 := by
      have hrew : 1 / (6 * (k - 1)) + 1 / (8 * (k - 1) ^ 2) + 1 / (4 * (k - 1) ^ 3) -
          (1 / (6 * k) + 7 / (24 * k ^ 2)) =
          (16 * k ^ 2 - 17 * k + 7) / (24 * k ^ 2 * (k - 1) ^ 3) := by
        field_simp [ne_of_gt hk0, ne_of_gt hk1]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 2 * (24 * k ^ 2 * (k - 1) ^ 3) - (16 * k ^ 2 - 17 * k + 7) * k ^ 3 =
          k ^ 2 * (32 * k ^ 3 - 127 * k ^ 2 + 137 * k - 48) := by ring
      have hpoly : 0 ≤ 32 * k ^ 3 - 127 * k ^ 2 + 137 * k - 48 := by
        have : 32 * k ^ 3 - 127 * k ^ 2 + 137 * k - 48 =
            32 * (k - 4) ^ 3 + 257 * (k - 4) ^ 2 + 657 * (k - 4) + 516 := by ring
        rw [this]
        have hk4 : 0 ≤ k - 4 := by linarith
        positivity
      nlinarith
    linarith

end PaletteAndDecoupling

/-! ## Part 4: Bounded-Horizon Abstract Contraction Recursion (Contraction Step Assumed) -/

section SignedContractionCore

/-- **Bounded-Horizon Abstract Contraction Recursion (contraction step assumed).**
Given any prescription type `α` with size `sz : α → ℕ`, weights `w : α → ℝ`, an initial bound
`|D S| ≤ A₀ * w S` up to the finite horizon `B = M₀ + t * step`, and a one-step contraction
hypothesis `hstep_rec` assumed **only** within the finite horizon `M + step ≤ M₀ + t * step`
iterating `t` times yields
`|D S| ≤ (ρ^t * A₀ + (∑ r < t, ρ^r) * err) * w S` for every `S` with `sz S ≤ M₀`.

**Scope note:** This is strictly a bounded-horizon abstract recursion with the contraction step
assumed. Deriving `hstep_rec` from approximate marginals, paired-toggle discrepancy, and centered
alternating-chain estimates (`TD v2.1` Lemma 4.10) remains paper-only. -/
theorem bounded_horizon_contraction_iteration {α : Type*} (sz : α → ℕ) (w D : α → ℝ)
    (step t M₀ : ℕ) (ρ A₀ err : ℝ) (hρ : 0 ≤ ρ) (hA₀ : 0 ≤ A₀) (herr : 0 ≤ err)
    (hstep_rec : ∀ (M : ℕ) (A : ℝ), M + step ≤ M₀ + t * step → 0 ≤ A →
      (∀ S, sz S ≤ M + step → |D S| ≤ A * w S) →
      ∀ S, sz S ≤ M → |D S| ≤ (ρ * A + err) * w S)
    (hinit : ∀ S, sz S ≤ M₀ + t * step → |D S| ≤ A₀ * w S) :
    ∀ S, sz S ≤ M₀ →
      |D S| ≤ (ρ ^ t * A₀ + (∑ r ∈ Finset.range t, ρ ^ r) * err) * w S := by
  induction t generalizing M₀ with
  | zero =>
    intro S hS
    simp only [zero_mul, add_zero] at hinit
    simpa using hinit S hS
  | succ t ih =>
    intro S hS
    have hhor : M₀ + step + t * step = M₀ + (t + 1) * step := by ring
    have hstep_rec' : ∀ (M : ℕ) (A : ℝ), M + step ≤ (M₀ + step) + t * step → 0 ≤ A →
        (∀ S', sz S' ≤ M + step → |D S'| ≤ A * w S') →
        ∀ S', sz S' ≤ M → |D S'| ≤ (ρ * A + err) * w S' := by
      intro M A hM hA hprev
      exact hstep_rec M A (hhor ▸ hM) hA hprev
    have hinit' : ∀ S', sz S' ≤ (M₀ + step) + t * step → |D S'| ≤ A₀ * w S' := by
      intro S' hS'
      exact hinit S' (hhor ▸ hS')
    have hmid := ih (M₀ + step) hstep_rec' hinit'
    have hA_nn : 0 ≤ ρ ^ t * A₀ + (∑ r ∈ Finset.range t, ρ ^ r) * err := by
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range t, ρ ^ r :=
        Finset.sum_nonneg fun r _ => pow_nonneg hρ r
      positivity
    have hM0_le : M₀ + step ≤ M₀ + (t + 1) * step := by
      have : step ≤ (t + 1) * step := Nat.le_mul_of_pos_left step (Nat.succ_pos t)
      omega
    have hone := hstep_rec M₀ _ hM0_le hA_nn hmid S hS
    have hcoeff : ρ * (ρ ^ t * A₀ + (∑ r ∈ Finset.range t, ρ ^ r) * err) + err =
        ρ ^ (t + 1) * A₀ + (∑ r ∈ Finset.range (t + 1), ρ ^ r) * err := by
      have hsum_succ : ∑ r ∈ Finset.range (t + 1), ρ ^ r =
          1 + ρ * ∑ r ∈ Finset.range t, ρ ^ r := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']
      rw [hsum_succ, pow_succ']
      ring
    rwa [hcoeff] at hone

/-- **Bounded-Horizon Geometric-Series Corollary (contraction step assumed).**
Under `ρ ≤ 1/2`, `ρ^t * A₀ ≤ err`, and `hstep_rec` restricted to `M + step ≤ M₀ + t * step`,
concludes `|D S| ≤ 3 * err * w S` for all `sz S ≤ M₀`. -/
theorem bounded_horizon_contraction_geometric {α : Type*} (sz : α → ℕ) (w D : α → ℝ)
    (step t M₀ : ℕ) (ρ A₀ err : ℝ) (hρ0 : 0 ≤ ρ) (hρ_half : ρ ≤ 1 / 2)
    (hA₀ : 0 ≤ A₀) (herr : 0 ≤ err) (hw_nn : ∀ S, 0 ≤ w S)
    (hkill : ρ ^ t * A₀ ≤ err)
    (hstep_rec : ∀ (M : ℕ) (A : ℝ), M + step ≤ M₀ + t * step → 0 ≤ A →
      (∀ S, sz S ≤ M + step → |D S| ≤ A * w S) →
      ∀ S, sz S ≤ M → |D S| ≤ (ρ * A + err) * w S)
    (hinit : ∀ S, sz S ≤ M₀ + t * step → |D S| ≤ A₀ * w S) :
    ∀ S, sz S ≤ M₀ → |D S| ≤ 3 * err * w S := by
  intro S hS
  have hiter := bounded_horizon_contraction_iteration sz w D step t M₀ ρ A₀ err hρ0 hA₀ herr
    hstep_rec hinit S hS
  have hgeom : ∑ r ∈ Finset.range t, ρ ^ r ≤ 2 := by
    have hmul : (1 - ρ) * (∑ r ∈ Finset.range t, ρ ^ r) = 1 - ρ ^ t := by
      have := geom_sum_mul_neg ρ t
      linarith
    have h1ρ : 1 / 2 ≤ 1 - ρ := by linarith
    have hρt : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range t, ρ ^ r :=
      Finset.sum_nonneg fun r _ => pow_nonneg hρ0 r
    nlinarith
  have hcoeff : ρ ^ t * A₀ + (∑ r ∈ Finset.range t, ρ ^ r) * err ≤ 3 * err := by nlinarith
  exact le_trans hiter (mul_le_mul_of_nonneg_right hcoeff (hw_nn S))

/-- **Centered Finite Prescription-Average Base Vanishing (algebraic sub-step).**
For any centered observable `ψ` on a finite set `Ω` (`∑_{P ∈ Ω} ψ P = 0`), the finite average
`D S = (∑_{P ∈ Ω} if Holds P S then ψ P else 0) / |Ω|` satisfies `D emptyPres = 0` and
`D S = 0` for every incompatible `S`. Does NOT establish packing existence, marginal errors, or
the spectral-chain hypotheses of `TD v2.1` Lemma 4.10. -/
theorem centered_prescription_average_vanishing {Ω_elem Pres : Type*} [DecidableEq Ω_elem]
    (Ω : Finset Ω_elem) (Holds : Ω_elem → Pres → Prop) (emptyPres : Pres)
    (Compatible : Pres → Prop) (ψ : Ω_elem → ℝ)
    (hempty : ∀ P ∈ Ω, Holds P emptyPres)
    (hcompat : ∀ P ∈ Ω, ∀ S, Holds P S → Compatible S)
    (hcenter : ∑ P ∈ Ω, ψ P = 0) :
    let D : Pres → ℝ := fun S => (∑ P ∈ Ω, if Holds P S then ψ P else 0) / (Ω.card : ℝ)
    D emptyPres = 0 ∧ (∀ S, ¬ Compatible S → D S = 0) := by
  dsimp only
  constructor
  · have hsum : ∑ P ∈ Ω, (if Holds P emptyPres then ψ P else 0) = ∑ P ∈ Ω, ψ P :=
      Finset.sum_congr rfl fun P hP => by simp [hempty P hP]
    rw [hsum, hcenter, zero_div]
  · intro S hnc
    have hsum : ∑ P ∈ Ω, (if Holds P S then ψ P else 0) = 0 :=
      Finset.sum_eq_zero fun P hP => by
        have hnh : ¬ Holds P S := fun hh => hnc (hcompat P hP S hh)
        simp [hnh]
    rw [hsum, zero_div]

end SignedContractionCore

end TdV21.CompensatedAndPalette
