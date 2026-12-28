module

public import TdHost.Pinning.Ratio
public import TdHost.Inputs

/-!
# Section 5.1. Telescoping and normalization on the window

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open StsV4.Pinning.Concentration (cls mem_host_iff)
open StsV4.PathFlips (Level)
open scoped Classical

variable {κ σ : ℝ}

/-- Lemma 2.2 transported to the level type of the exchange argument. -/
lemma typical (h0 : 0 < κ) :
    ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ N ≥ n, ∀ l : ℕ, (N : ℝ)^κ ≤ Typical.h N l →
      Nonempty (Level N l) ∧
      StsV4.Prob.Finite.uProb (fun P : Level N l => ¬StsV4.Partial.Typical.T1 C P) ≤ C * (N : ℝ)⁻¹ := by
  let a := min κ (1 / 2)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C,n,hC,ht⟩ := Inputs.degree_concentration ha ha' one_pos
  obtain ⟨m,hm⟩ := Inputs.packing_exists ha ha'
  refine ⟨C,max n (max m 1),hC,fun N hn l hlo => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have hh : (N : ℝ)^a ≤ Inputs.meanLeave N l := by
    rw [Inputs.meanLeave_eq]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.2.2) (min_le_left _ _)).trans hlo
  have hne := (hm N hn.2.1 l hh).map (StsV4.Interop.levelEquiv N l)
  refine ⟨hne, ?_⟩
  have hp : (0 : ℝ) < Nat.card (Level N l) := by exact_mod_cast Nat.card_pos
  rw [StsV4.Colour.Pairing.prob_as_card, div_le_iff₀ hp]
  have t := ht N hn.1 l hh
  rw [Real.rpow_neg_one, Inputs.meanLeave_eq] at t
  have e := (StsV4.Interop.levelEquiv N l).subtypeEquiv
    (p := fun P => ¬∀ i, |(StsV4.leaveDeg P.val i : ℝ) - Typical.h N l| ≤ C * √(Typical.h N l * Real.log N))
    (q := fun P => ¬StsV4.Partial.Typical.T1 C P) (fun P => by
      simp only [StsV4.Partial.Typical.T1, StsV4.Partial.Typical.degree_eq])
  rw [← Nat.card_congr e, ← Nat.card_congr (StsV4.Interop.levelEquiv N l)]
  rw [Nat.card_eq_fintype_card (α := StsV4.PartialSTS N l)]
  exact t

/-- The uniform path error before taking the limit. -/
lemma path_bound {N l : ℕ} {c C h : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C)
    (hn : 2 ≤ N) (h6 : 6 * l ≤ N * (N - 1)) (hh : Typical.h N l = h)
    (hstep : ∀ (d d' : Fin N → ℕ) (u v : Fin N), meanDeg d = h →
      (∀ i, |(d i : ℝ) - h| ≤ c * √(h * Real.log N)) →
      (∀ i, |(d' i : ℝ) - h| ≤ c * √(h * Real.log N)) →
      Step d d' u v → (Omega ⊥ d).Nonempty →
      (Omega ⊥ d').Nonempty ∧ |F d' - F d| ≤ C * (h / N)^2) :
    ∀ d ∈ lists N l c, ∀ d' ∈ lists N l c, (Omega ⊥ d).Nonempty →
      (Omega ⊥ d').Nonempty ∧ |F d' - F d| ≤
        2 * c * C * √(h * Real.log N) * h^2 / N := by
  subst h
  set h := Typical.h N l
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set L := Real.log N
  set e := C * (h / N)^2 with he
  have he0 : 0 ≤ e := by positivity
  set ρ := c * √(h * L) with hρ
  intro d hd d' hd' hned
  have hw := (mem_lists.1 hd).2
  have hw' := (mem_lists.1 hd').2
  obtain ⟨t1,t2⟩ := telescope (h := h) (ρ := ρ) (e := e) he0 hstep _ d d' rfl
    (mean_of_lists hn h6 hd).2
    ((mean_of_lists (by omega) h6 hd).1.trans (mean_of_lists (by omega) h6 hd').1.symm) hw hw'
    (fun i => ((mem_lists.1 hd).1.2 i).trans ((mem_lists.1 hd').1.2 i).symm) hned
  refine ⟨t1, t2.trans ?_⟩
  have b1 : (l1 d d' : ℝ) ≤ N * (2 * ρ) := by
    unfold l1
    rw [Nat.cast_sum]
    calc _ ≤ ∑ _i : Fin N, 2 * ρ := sum_le_sum fun i _ => by
          rw [Nat.cast_natAbs]
          push_cast
          have a1 := abs_le.1 (hw i)
          have a2 := abs_le.1 (hw' i)
          rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ N * (2 * ρ) * e := mul_le_mul_of_nonneg_right b1 he0
       _ = _ := by rw [he,hρ]; field_simp

/-- Equation (5.5). The same threshold works for every level and every target. -/
theorem normalized_window (T : EmptyTestsInput) (J : EmptyLocalLawInput)
    (h0 : 0 < κ) (hσ : 0 < σ) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ,
      (N : ℝ) ^ κ ≤ Typical.h N l → Typical.h N l ≤ (N : ℝ) ^ (1 / 3 - σ) → ∀ δ ∈ lists N l c,
        (Omega ⊥ δ).Nonempty ∧ 0 < PalomarStsV4.degreeProb N l δ ∧
          |PalomarStsV4.degreeProb N l δ * ((∑ d ∈ lists N l c, Ups d) / Ups δ) - 1| ≤ ε := by
  classical
  obtain ⟨C, N₁, hC0, htyp⟩ := typical h0
  refine ⟨max C 1, le_max_right _ _, fun c hc ε hε => ?_⟩
  have hcC : C ≤ c := (le_max_left _ _).trans hc
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  obtain ⟨C₈, N₂, hC₈, h48⟩ := lemma_5_2 T J h0 hσ hc1
  set η₀ := min (ε / 4) 1 with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  obtain ⟨N₄, hlarge⟩ := large h0 hσ (2 * C₈ / η₀) 0
  obtain ⟨N₅, hthin⟩ := band_thin h0 hσ hc1 0 le_rfl
  obtain ⟨N₆, hN₆⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop (2 * C / min ε 1)))
  refine ⟨max N₁ (max N₂ (max N₄ (max N₅ N₆))), fun N hN l hlo hhi δ hδ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1,g2,g4,g5,g6⟩ := hN
  have j2 := hN₆ N g6
  obtain ⟨hN4, hthin'⟩ := hthin N g5
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hh0 : 0 < Typical.h N l := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hlo
  have h6 := six_le (by omega) hh0
  obtain ⟨hne,htyp'⟩ := htyp N g1 l hlo
  set h := Typical.h N l with hh
  -- lists in the window
  have hmean : ∀ d ∈ lists N l c, meanDeg d = h := fun d hd => (mean_of_lists (by omega) h6 hd).2
  have hwin : ∀ d ∈ lists N l c, Band κ σ c d := fun d hd =>
    ⟨by rw [hmean d hd]; exact hlo, by rw [hmean d hd]; exact hhi,
      by rw [hmean d hd]; exact (mem_lists.1 hd).2⟩
  -- the number of packings in the window
  set cnt := StsV4.Partial.Rare.count N l with hcnt
  have hcnt0 : 0 < cnt := by rw [hcnt, StsV4.Partial.Rare.count]; exact_mod_cast Fintype.card_pos
  set S := ∑ d ∈ lists N l c, ((cls l d).card : ℝ) with hS
  set ν := C * (N : ℝ)⁻¹ with hν
  obtain ⟨hSge, hSle⟩ := window_count (N := N) (l := l) (ν := ν) hcC htyp'
  rw [← hS, ← hcnt] at hSge hSle
  have hν1 : ν ≤ min ε 1 / 2 := by
    have : 0 < min ε 1 := by positivity
    rw [hν, mul_inv_le_iff₀ hN0]
    have j2' : 2 * C / min ε 1 ≤ N := j2
    rw [div_le_iff₀ this] at j2'
    linarith
  have hν2 : ν ≤ 1 / 2 := hν1.trans (by have := min_le_right ε 1; linarith)
  have hν3 : ν ≤ ε / 2 := hν1.trans (by have := min_le_left ε 1; linarith)
  have hS0 : 0 < S := lt_of_lt_of_le (mul_pos (by linarith) hcnt0) hSge
  -- a nonempty class
  obtain ⟨d₀, hd₀, hne₀⟩ : ∃ d₀ ∈ lists N l c, (host (⊥ : SimpleGraph (Fin N)) d₀).Nonempty := by
    by_contra hcon
    push Not at hcon
    have : S = 0 := sum_eq_zero fun d hd => by
      rw [Nat.cast_eq_zero, card_eq_zero]
      refine eq_empty_of_forall_notMem fun P hP => ?_
      have h2 := (mem_host_iff (d := d) P).2 hP
      rw [hcon d hd] at h2
      exact absurd h2 (notMem_empty _)
    linarith
  -- telescoping
  obtain ⟨-, k2, k3⟩ := hlarge N g4 h hlo hhi
  have HH := (hthin' δ (hwin δ hδ)).1
  rw [hmean δ hδ] at HH
  have hL := HH.log1
  have hh1 := HH.h1
  rw [pow_zero, mul_one] at k3
  have tel : ∀ d ∈ lists N l c, ∀ d' ∈ lists N l c, (Omega ⊥ d).Nonempty →
      (Omega ⊥ d').Nonempty ∧ |F d' - F d| ≤ η₀ := by
    intro d hd d' hd' hned
    obtain ⟨t1,t2⟩ := path_bound hc1 hC₈ (by omega) h6 hh (by
      intro d d' u v hm hw hw' hs hne
      have hm' := hs.meanDeg.trans hm
      obtain ⟨r1, r2⟩ := h48 N g2 d d' u v ⟨by rw [hm]; exact hlo, by rw [hm]; exact hhi,
        by rw [hm]; exact hw⟩ ⟨by rw [hm']; exact hlo, by rw [hm']; exact hhi,
        by rw [hm']; exact hw'⟩ hs hne
      refine ⟨r1, ?_⟩
      rw [hm, Real.log_div (by exact_mod_cast r1.card_pos.ne') (by exact_mod_cast hne.card_pos.ne')] at r2
      refine le_trans (le_of_eq ?_) r2
      congr 1
      unfold F
      ring) d hd d' hd' hned
    refine ⟨t1, t2.trans ?_⟩
    rw [div_le_iff₀ hN0]
    calc _ = 2 * C₈ * (c * √(h * Real.log N)) * h^2 := by ring
         _ ≤ 2 * C₈ * h * h^2 := by gcongr; exact HH.uh
         _ = η₀ * (2 * C₈ / η₀ * h^3) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left k3 hη₀0.le
  have hall : ∀ d ∈ lists N l c, (host (⊥ : SimpleGraph (Fin N)) d).Nonempty := fun d hd =>
    (tel d₀ hd₀ d hd hne₀).1
  -- the size of a class
  have hsize : ∀ d ∈ lists N l c, ((cls l d).card : ℝ) = Real.exp (F d) * Ups d := by
    intro d hd
    have h2 := hall d hd
    have h3 : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d).card := by exact_mod_cast h2.card_pos
    rw [← card_host_eq h6 hd h2, F, Real.exp_sub, Real.exp_log h3, Real.exp_log (Ups_pos d)]
    have := Ups_pos d
    field_simp
  have hη1 : η₀ ≤ 1 := min_le_right _ _
  have hηε : η₀ ≤ ε / 4 := min_le_left _ _
  set T := ∑ d ∈ lists N l c, Ups d with hT
  have up : Real.exp (F δ) * T ≤ Real.exp η₀ * S := by
    rw [hT, hS, mul_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [hsize d hd, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ups_pos d).le
    linarith [(abs_le.1 (tel δ hδ d hd (hall δ hδ)).2).1]
  have lo : Real.exp (-η₀) * S ≤ Real.exp (F δ) * T := by
    rw [hT, hS, mul_sum, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [hsize d hd, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Ups_pos d).le
    linarith [(abs_le.1 (tel δ hδ d hd (hall δ hδ)).2).2]
  have hδ0 := Ups_pos δ
  rw [degreeProb_eq, ← hcnt, hsize δ hδ]
  refine ⟨hall δ hδ, by positivity, ?_⟩
  have e1 : Real.exp (F δ) * Ups δ / cnt * (T / Ups δ) = Real.exp (F δ) * T / cnt := by field_simp
  rw [e1]
  exact squeeze hη₀0 hη1 hηε hν2 hν3 hcnt0 hSge hSle up lo

#print axioms typical
#print axioms path_bound
#print axioms normalized_window

end TdHost.Pinning
end
end
