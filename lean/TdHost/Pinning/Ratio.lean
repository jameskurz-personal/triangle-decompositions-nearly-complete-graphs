module

public import TdHost.Pinning.Window

/-!
# Section 5.1. Block exchange and the neighbouring class ratio

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open StsV4.Pinning.Concentration (Hyp)
variable {κ ε c : ℝ}

open Classical in
/-- Unordered marks are represented by their increasing enumerations. -/
def marks {N : ℕ} (u v : Fin N) :=
  (univ : Finset (Fin N × Fin N)).filter fun p => Dist u v p.1 p.2 ∧ p.1 < p.2

/-- Equation (5.4), including the case where a class is empty. -/
theorem exchange {N : ℕ} {d d' : Fin N → ℕ} {u v : Fin N} (hs : Step d d' u v) :
    ((Omega ⊥ d).card : ℝ) * ∑ p ∈ marks u v, prob ⊥ (Omega ⊥ d) (mv u v p.1 p.2) =
    ((Omega ⊥ d').card : ℝ) * ∑ p ∈ marks u v, prob ⊥ (Omega ⊥ d') (mv v u p.1 p.2) := by
  classical
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hD : Dist u v p.1 p.2 := (mem_filter.mp hp).2.1
  rw [mul_comm, mul_comm ((Omega ⊥ d').card : ℝ),
    ← StsV4.Host.card_holds, ← StsV4.Host.card_holds]
  exact_mod_cast card_mv_eq hD hs

/-- Retain the denominator n²h² in the cancellation from StsV4.Pinning.Ratio.algebra.
The numerator is bounded by 752 b h and b ≤ h, eliminating the logarithmic loss. -/
lemma exchange_error {n h ρ b V θ X : ℝ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hb : 1 ≤ b) (hρ0 : 0 ≤ ρ) (hρb : ρ ^ 2 = b * h)
    (hρh : ρ ≤ h) (hV0 : 0 ≤ V) (hV : V ≤ n * ρ ^ 2) (hθ : |θ| ≤ 4 * ρ) (hX : |X| ≤ 14 * ρ) :
    |((-1 / 4 - V / (n * h) / (2 * h)) * X - (-1 / 4 - (V + 4 * θ) / (n * h) / (2 * h)) * (X - 4 * θ) -
      2 * ((V / (n * h)) ^ 2 - ((V + 4 * θ) / (n * h)) ^ 2) / h) / n +
      (((V + 4 * θ) / (4 * n) + (V + 4 * θ) ^ 2 / (4 * n ^ 2 * h ^ 2)) -
        (V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2)))| ≤ 752 * (h / n) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hh0 : 0 < h := by linarith
  set β := V / (n * h) with hβ
  have hVβ : V = β * (n * h) := by rw [hβ]; field_simp
  have hβ0 : 0 ≤ β := by positivity
  have hβb : β ≤ b := by
    rw [hβ, div_le_iff₀ (by positivity)]
    calc V ≤ n * ρ ^ 2 := hV
      _ = b * (n * h) := by rw [hρb]; ring
  have e : (((-1 / 4 - V / (n * h) / (2 * h)) * X - (-1 / 4 - (V + 4 * θ) / (n * h) / (2 * h)) *
      (X - 4 * θ) - 2 * ((V / (n * h)) ^ 2 - ((V + 4 * θ) / (n * h)) ^ 2) / h) / n +
      (((V + 4 * θ) / (4 * n) + (V + 4 * θ) ^ 2 / (4 * n ^ 2 * h ^ 2)) -
        (V / (4 * n) + V ^ 2 / (4 * n ^ 2 * h ^ 2)))) =
      (2 * θ * X - 4 * θ ^ 2 + 8 * θ * (2 * β + 4 * θ / (n * h))) / (n ^ 2 * h ^ 2) := by
    rw [hVβ]
    field_simp
    ring
  rw [← hβ] at e
  rw [e, abs_div, abs_of_pos (by positivity : 0 < n ^ 2 * h ^ 2), div_le_iff₀ (by positivity)]
  have a1 : |2 * θ * X| ≤ 112 * ρ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |θ| * |X| ≤ 2 * (4 * ρ) * (14 * ρ) := by gcongr
      _ = _ := by ring
  have a2 : |4 * θ ^ 2| ≤ 64 * ρ ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |θ| ^ 2 ≤ 4 * (4 * ρ) ^ 2 := by gcongr
      _ = _ := by ring
  have a3 : |4 * θ / (n * h)| ≤ 16 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity : 0 < n * h),
      div_le_iff₀ (by positivity)]
    calc 4 * |θ| ≤ 4 * (4 * h) := by linarith
      _ = 16 * (1 * h) := by ring
      _ ≤ 16 * (n * h) := by gcongr
  have a4 : |8 * θ * (2 * β + 4 * θ / (n * h))| ≤ 576 * b * h := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have : |2 * β + 4 * θ / (n * h)| ≤ 18 * b := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * β)]
      linarith
    calc 8 * |θ| * |2 * β + 4 * θ / (n * h)| ≤ 8 * (4 * h) * (18 * b) := by gcongr; linarith
      _ = _ := by ring
  have a5 : |2 * θ * X - 4 * θ ^ 2 + 8 * θ * (2 * β + 4 * θ / (n * h))| ≤ 752 * b * h := by
    refine (abs_add_le _ _).trans ?_
    have := (abs_sub (2 * θ * X) (4 * θ ^ 2))
    rw [hρb] at a1 a2
    linarith
  refine a5.trans ?_

  have hbh : b ≤ h := by nlinarith
  calc 752 * b * h ≤ 752 * h * h := by gcongr
       _ ≤ 752 * h * h * h ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh)
       _ = _ := by field_simp

/-- Lemma 5.2. The proof uses the pointwise bijection (5.4) before summing
over the marks. Nonemptiness is propagated by the forward prescription. -/
theorem lemma_5_2 (T : EmptyTestsInput) (L : EmptyLocalLawInput)
    (h0 : 0 < κ) (he : 0 < ε) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N ≥ N₀, ∀ (d d' : Fin N → ℕ) (u v : Fin N), Band κ ε c d →
      Band κ ε c d' → Step d d' u v → (host (⊥ : SimpleGraph (Fin N)) d).Nonempty →
      (host (⊥ : SimpleGraph (Fin N)) d').Nonempty ∧
      |Real.log ((host (⊥ : SimpleGraph (Fin N)) d').card / (host (⊥ : SimpleGraph (Fin N)) d).card) -
        (Real.log (Ups d') - Real.log (Ups d))| ≤ C * (meanDeg d / N) ^ 2 := by
  obtain ⟨C, N₁, hC1, hlaw⟩ := full_law T L h0 he hc
  set K₂ := cPsi 2 3 + 64 * C with hK₂
  have hcP := cPsi_nonneg (K := 2) (B := 3) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := band_thin h0 he hc K₂ (by rw [hK₂]; positivity)
  refine ⟨752 + 2 * (64 * C + 2 * K₂ ^ 2), max N₁ N₂, by positivity, ?_⟩
  intro N hN d d' u v hW hW' hs hne
  obtain ⟨hN4, hN₂'⟩ := hN₂ N ((le_max_right _ _).trans hN)
  have hN₁' := (le_max_left _ _).trans hN
  obtain ⟨H, hK, hlo⟩ := hN₂' d hW
  obtain ⟨H', hK', hlo'⟩ := hN₂' d' hW'
  obtain ⟨x, y, hD⟩ := exists_dist hN4 hs.ne
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hhN : ∀ {d : Fin N → ℕ}, Hyp d (meanDeg d) c → meanDeg d ≤ N := fun H => by
    have := H.cube; have := H.h1; nlinarith
  obtain ⟨m1, p1, e1⟩ := log_prob (S := mv u v x y) (size_mv hD).le (compat_mv hD) H.h1 hN1 (hhN H) hlo
    H.deg_le (by linarith) hK₂ hK ((hlaw N hN₁' d hW hne) _ (size_mv hD).le (compat_mv hD))
  -- the neighbouring class is nonempty
  have hne' := nonempty_of_pos hD hs p1
  refine ⟨hne', ?_⟩
  obtain ⟨m2, p2, e2⟩ := log_prob (S := mv v u x y) (size_mv hD.swap).le (compat_mv hD.swap) H'.h1 hN1
    (hhN H') hlo' H'.deg_le (by linarith) hK₂ hK' ((hlaw N hN₁' d' hW' hne') _ (size_mv hD.swap).le (compat_mv hD.swap))
  have hmul := card_mul_prob hD hs hne hne'
  have hΩ : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d).card := by exact_mod_cast hne.card_pos
  have hΩ' : (0 : ℝ) < (host (⊥ : SimpleGraph (Fin N)) d').card := by exact_mod_cast hne'.card_pos
  have hmean := hs.meanDeg
  rw [hmean] at e2
  set h := meanDeg d with hh
  set P₁ := prob ⊥ (host ⊥ d) (mv u v x y)
  set P₂ := prob ⊥ (host ⊥ d') (mv v u x y)
  have k1 : Real.log ((host (⊥ : SimpleGraph (Fin N)) d').card / (host (⊥ : SimpleGraph (Fin N)) d).card) =
      Real.log P₁ - Real.log P₂ := by
    have h2 := congrArg Real.log hmul
    rw [Real.log_mul hΩ.ne' p1.ne', Real.log_mul hΩ'.ne' p2.ne'] at h2
    rw [Real.log_div hΩ'.ne' hΩ.ne']
    linarith
  -- the leading terms
  have hDpos : 0 < degSum d := by
    have h2 := degSum_eq H.h1
    rw [Fintype.card_fin] at h2
    have := H.h1
    rw [h2]; positivity
  have hdpos : ∀ w, (4 : ℝ) ≤ d w := fun w => by
    have h2 := hlo w; have h3 := H.h1; push_cast at h2
    have h4 : (3 : ℝ) < d w := by linarith
    have h5 : 3 < d w := by exact_mod_cast h4
    exact_mod_cast h5
  have hdv : (d v : ℝ) = d' v + 2 := by exact_mod_cast hs.down
  have hdu : (d' u : ℝ) = d u + 2 := by exact_mod_cast hs.up
  have hd'v : (0 : ℝ) ≤ d' v := Nat.cast_nonneg _
  have k2 : Real.log (mainTerm ⊥ d (mv u v x y)) - Real.log (mainTerm ⊥ d' (mv v u x y)) =
      -(∑ i, Real.log ((d' i).factorial) - ∑ i, Real.log ((d i).factorial)) := by
    have f1 : ∀ n : ℕ, Real.log ((n + 2).factorial) =
        Real.log (((n : ℝ) + 2) * (n + 1)) + Real.log (n.factorial) := by
      intro n
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 := hs.sum_sub fun n => Real.log (n.factorial)
    simp only [f1] at f2
    rw [f2, mainTerm_mv hD, mainTerm_mv hD.swap, hs.degSum, hs.other x hD.ux.symm hD.vx.symm,
      hs.other y hD.uy.symm hD.vy.symm, hdu, hdv, ← Real.log_div]
    · have g1 : (0 : ℝ) < d x := by linarith [hdpos x]
      have g2 : (0 : ℝ) < d y := by linarith [hdpos y]
      have g3 : (0 : ℝ) < d u := by linarith [hdpos u]
      have e : (N : ℝ)⁻¹ * (((d' v : ℝ) + 2) * (d' v + 2 - 1) * d x * d y) / degSum d ^ 2 /
          ((N : ℝ)⁻¹ * (((d u : ℝ) + 2) * (d u + 2 - 1) * d x * d y) / degSum d ^ 2) =
          (((d' v : ℝ) + 2) * (d' v + 1)) / (((d u : ℝ) + 2) * (d u + 1)) := by
        have g4 : (d u : ℝ) + 2 - 1 = d u + 1 := by ring
        have g5 : (d' v : ℝ) + 2 - 1 = d' v + 1 := by ring
        rw [g4, g5]
        field_simp
      rw [e, Real.log_div (by positivity) (by positivity)]
      ring
    · rw [mainTerm_mv hD, hdv] at m1; exact m1.ne'
    · rw [mainTerm_mv hD.swap, hs.degSum, hs.other x hD.ux.symm hD.vx.symm,
        hs.other y hD.uy.symm hD.vy.symm, hdu] at m2
      exact m2.ne'
  -- the second-order terms
  have hL := H.log1
  have hh1 := H.h1
  have hu1 := H.u1
  set ρ := c * √(h * Real.log N) with hρ
  have hρ2 : ρ ^ 2 = c ^ 2 * Real.log N * h := by
    rw [hρ, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hwin : ∀ i, |(d i : ℝ) - h| ≤ ρ := H.win
  have k3 := exchange_error (n := N) (h := h) (ρ := ρ) (b := c ^ 2 * Real.log N) (V := degVar d)
    (θ := th d u v) (X := ∑ w, resid d (mv u v x y) w ^ 2 - degVar d) hN1 hh1
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hL) (by linarith) hρ2 H.uh
    (sum_nonneg fun _ _ => sq_nonneg _) (by
      have : ∀ i ∈ (univ : Finset (Fin N)), ((d i : ℝ) - h) ^ 2 ≤ ρ ^ 2 := fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hwin i) 2
      have h2 := sum_le_card_nsmul _ _ _ this
      rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2)
    (by
      have a1 := abs_le.1 (hwin u)
      have a2 := abs_le.1 (hwin v)
      rw [th, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
    (by
      rw [sum_resid_mv hD]
      have a1 := abs_le.1 (hwin x)
      have a2 := abs_le.1 (hwin v)
      have a3 := abs_le.1 (hwin y)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2])
  have hDe : degSum d = N * h := by have h2 := degSum_eq H.h1; rwa [Fintype.card_fin] at h2
  have k4 : psi d (mv u v x y) / N - psi d' (mv v u x y) / N + (U d' - U d) =
      ((-1 / 4 - degVar d / (N * h) / (2 * h)) * (∑ w, resid d (mv u v x y) w ^ 2 - degVar d) -
        (-1 / 4 - (degVar d + 4 * th d u v) / (N * h) / (2 * h)) *
          ((∑ w, resid d (mv u v x y) w ^ 2 - degVar d) - 4 * th d u v) -
        2 * ((degVar d / (N * h)) ^ 2 - ((degVar d + 4 * th d u v) / (N * h)) ^ 2) / h) / N +
      (((degVar d + 4 * th d u v) / (4 * N) + (degVar d + 4 * th d u v) ^ 2 / (4 * N ^ 2 * h ^ 2)) -
        (degVar d / (4 * N) + degVar d ^ 2 / (4 * N ^ 2 * h ^ 2))) := by
    rw [← sub_div, psi_mv_sub hD hs, U, U, hs.degVar, hs.meanDeg, gammaOf, gammaOf, betaOf, betaOf,
      hs.degVar, hs.degSum, hs.meanDeg, hDe, ← hh]
    ring
  rw [← k4] at k3
  rw [k1, log_Ups, log_Ups]
  have e3 : Real.log P₁ - Real.log P₂ - (-U d' - ∑ i, Real.log ((d' i).factorial) -
      (-U d - ∑ i, Real.log ((d i).factorial))) =
      (Real.log P₁ - Real.log (mainTerm ⊥ d (mv u v x y)) - psi d (mv u v x y) / N) -
        (Real.log P₂ - Real.log (mainTerm ⊥ d' (mv v u x y)) - psi d' (mv v u x y) / N) +
        (psi d (mv u v x y) / N - psi d' (mv v u x y) / N + (U d' - U d)) := by
    linarith
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) k3).trans ?_)
  exact le_of_eq (by ring)

/-- The ratio on (5.1) for any positive window constant. -/
theorem ratio (T : EmptyTestsInput) (L : EmptyLocalLawInput)
    (hk : 0 < κ) (he : 0 < ε) (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ N ≥ n, ∀ D (d d' : Fin N → ℕ) (u v : Fin N),
      Window κ ε c D d → Window κ ε c D d' → Step d d' u v → (Omega ⊥ d).Nonempty →
      (Omega ⊥ d').Nonempty ∧
      |Real.log ((Omega ⊥ d').card / (Omega ⊥ d).card) -
        (Real.log (Upsilon d') - Real.log (Upsilon d))| ≤ C * ((D : ℝ) / N / N)^2 := by
  obtain ⟨C,n,hC,step⟩ := lemma_5_2 T L hk he (by linarith : 1 ≤ 1+c)
  refine ⟨C,n,hC,fun N hn D d d' u v hd hd' hs hne => ?_⟩
  have widen : ∀ {a : Fin N → ℕ}, Window κ ε c D a → Band κ ε (1+c) a :=
    fun w => ⟨w.band.lo,w.band.hi,fun i => (w.band.win i).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩
  have h := step N hn d d' u v (widen hd) (widen hd') hs hne
  rw [hd.mean] at h
  exact h

#print axioms exchange
#print axioms exchange_error
#print axioms ratio
#print axioms lemma_5_2

end TdHost.Pinning
end
end
