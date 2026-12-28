module

public import TdHost.LocalLaw.Chains

/-!
# Paired exchanges, stability of the tests, and the crude estimate

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


namespace RealScale
open StsV4 StsV4.Host
open scoped Matrix.Norms.L2Operator

theorem counts_scale {a c : ℝ} (hc : 1 ≤ c) (ha : 0 < a) (R b₀ : ℕ) {m : ℕ} (hm : minLinks R ≤ m) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℝ} {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ} {P : Finset (Finset V)}, Scale R t k (Fintype.card V) → T ≤ t → Setting c t k F d →
      P ∈ host F d → Tests k a (nbh F) (StsV4.Local.freeLeave F P) →
      Counts F P k m b₀ (k ^ (m + 1 + 1) / Fintype.card V)
        (k ^ (m + 1) / Fintype.card V) := by
  obtain ⟨T₁, hT₁, h1⟩ := chain_count_scale (R := R) (B := b₀) hc ha hm
  obtain ⟨T₂, hT₂, h2⟩ := chain_count_scale (R := R) (B := b₀) (m := m + 1) hc ha (Nat.le_succ_of_le hm)
  refine ⟨max T₁ (max T₂ (max (2 * chainErr a c b₀ m) (max (2 * chainErr a c b₀ (m + 1))
    (2 * (c + 2 * b₀ + 2 * a) + 2 * (2 * b₀ + 1 + 2 * c))))), hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ k t F d P hs hTt hS hP hT
  simp only [max_le_iff] at hTt
  obtain ⟨g1, g2, g3, g4, g5⟩ := hTt
  have ht := hs.pos
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have ht6 : t ≤ t ^ 6 := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 6 := pow_le_pow_right₀ h1t (by norm_num)
  have htk : t ≤ k := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have hb0 : (0 : ℝ) ≤ b₀ := Nat.cast_nonneg _
  have e1 : chainErr a c b₀ m / t ^ 6 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e2 : chainErr a c b₀ (m + 1) / t ^ 6 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hckk : c * t ^ 14 ≤ k := by
    rw [← hs.pow]
    calc c * t ^ 14 ≤ t * t ^ 14 := by gcongr; linarith
      _ = t ^ 15 := by ring
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  have ht14 : t ^ 14 ≤ k := by
    rw [← hs.pow]; exact pow_le_pow_right₀ h1t (by norm_num)
  have L0 : 0 ≤ k ^ (m + 1) / Fintype.card V := by positivity
  have L1 : 0 ≤ k ^ (m + 1 + 1) / Fintype.card V := by positivity
  refine ⟨(mem_host.1 hP).1, L1, L0, fun u => ?_, fun x X hx hX u v hu hv => ?_,
    fun x X hx hX u v hu hv => ?_, fun x X hx hX u v hu hv => ?_, fun x X hx hX => ?_,
    fun x X hx hX u hu => ?_⟩
  · rw [sum_adj_univ, card_nbh_free hP]; linarith [(abs_le.1 (hS.deg u)).2]
  · have h3 := (abs_le.1 (h2 hs g2 hS hP hT hx hX u v hu hv)).2
    have h4 := mul_le_mul_of_nonneg_right e2 L1
    unfold chains
    linarith
  · have h3 := (abs_le.1 (h2 hs g2 hS hP hT hx hX u v hu hv)).1
    have h4 := mul_le_mul_of_nonneg_right e2 L1
    unfold chains
    linarith
  · have h3 := (abs_le.1 (h1 hs g1 hS hP hT hx hX u v hu hv)).2
    have h4 := mul_le_mul_of_nonneg_right e1 L0
    unfold chains
    linarith
  · have h3 := card_matched hS hP hx
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : 2 * (2 * b₀ + 1 + 2 * c) * k ≤ Fintype.card V := by
      refine le_trans ?_ hs.k_mul_le
      rw [mul_comm k]
      refine mul_le_mul_of_nonneg_right ?_ hk.le
      calc 2 * (2 * b₀ + 1 + 2 * c) ≤ t ^ 1 := by rw [pow_one]; linarith
        _ ≤ t ^ 40 := pow_le_pow_right₀ h1t (by norm_num)
    have h5 : 2 * (X.card : ℝ) + (k + c * t ^ 14) + c * k ≤ (2 * b₀ + 1 + 2 * c) * k := by
      have := hs.one_le_k
      nlinarith [mul_le_mul_of_nonneg_left ht14 (by linarith : 0 ≤ c)]
    linarith
  · have h3 := (abs_le.1 (row_matched hs hS hP hT hx hu)).1
    have hX' : (X.card : ℝ) ≤ b₀ := by exact_mod_cast hX
    have h4 : ∑ v : matched P x X, freeMatrix F P u v =
        ((nbh (StsV4.Local.freeLeave F P) u ∩ matched P x X).card : ℝ) := by
      rw [sum_coe_sort (matched P x X) fun v => freeMatrix F P u v, ← sum_adj]
      exact sum_congr rfl fun v _ => freeMatrix_eq F P u v
    rw [h4] at h3
    have h5 : c * t ^ 14 + 2 * X.card + 2 * a * t ^ 14 ≤ k / 2 := by
      have h6 : (1 : ℝ) ≤ t ^ 14 := one_le_pow₀ h1t
      calc c * t ^ 14 + 2 * (X.card : ℝ) + 2 * a * t ^ 14 ≤ c * t ^ 14 + 2 * b₀ * 1 + 2 * a * t ^ 14 := by linarith
        _ ≤ c * t ^ 14 + 2 * b₀ * t ^ 14 + 2 * a * t ^ 14 := by gcongr
        _ = (c + 2 * b₀ + 2 * a) * t ^ 14 := by ring
        _ ≤ t / 2 * t ^ 14 := by gcongr; linarith
        _ = t ^ 15 / 2 := by ring
        _ ≤ t ^ 20 / 2 := by
            have := pow_le_pow_right₀ h1t (by norm_num : 15 ≤ 20)
            linarith
        _ = _ := by rw [hs.pow]
    linarith

variable {R : ℕ} {t a : ℝ}

lemma tests_of_mem {P : Finset (Finset V)} (hP : P ∈ calZ a F d) :
    Tests (meanDeg d) a (nbh F) (TdHost.freeLeave F P) := by
  have H := (mem_calZ.1 hP).2
  exact ⟨H.rect,H.rows,H.fixed⟩

theorem norm_bound (hs : Scale R t (meanDeg d) (Fintype.card V))
    (ha : 0 < a) (hlog : 8 * a * Real.log (2 * Fintype.card V) ≤ t)
    {P : Finset (Finset V)} (hP : P ∈ calZ a F d) :
    ‖centredMatrix (meanDeg d) F P‖ ≤ t⁻¹ := by
  have ht := hs.pos
  have hh := hs.k_pos
  have hN := hs.N_pos
  refine (norm_of_rect _ (by positivity : 0 < a / t ^ 2) fun S T => ?_).trans ?_
  · have h1 := (tests_of_mem hP).rect S T
    rw [hs.rpow_rect] at h1
    have e1 : ∑ i ∈ S, ∑ j ∈ T, centredMatrix (meanDeg d) F P i j =
        (meanDeg d)⁻¹ * (edgesIn (TdHost.freeLeave F P) S T -
          meanDeg d / Fintype.card V * (S.card * T.card)) := by
      simp only [centredMatrix, freeMatrix_eq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        edgesIn,TdHost.freeLeave]
      field_simp
    rw [e1,abs_mul,abs_of_pos (inv_pos.2 hh),inv_mul_le_iff₀ hh]
    refine h1.trans (le_of_eq ?_)
    rw [← hs.pow]
    field_simp
  · calc _ = 8 * a * Real.log (2 * Fintype.card V) / t ^ 2 := by ring
         _ ≤ t / t ^ 2 := by gcongr
         _ = _ := by field_simp

theorem paired (hs : Scale R t (meanDeg d) (Fintype.card V))
    (ha : 0 < a) (hz : 2 * (4 * (B : ℝ)) / a ≤ t)
    {K : ℕ} {C : ℝ} (sm : SmoothingInput (a/2) a F d K C)
    (hE : SwapEquiv S T) (hSB : S.size ≤ B) :
    Mhat F d S = Mhat F d T ∧
    |prob F (calZ a F d) S - prob F (calZ a F d) T| ≤ C * ((Fintype.card V : ℝ)^K)⁻¹ := by
  have sub := calZ_mono (show a/2 ≤ a by linarith) F d
  have hmap : ∀ U U' : Prescription V, SwapEquiv U U' → U.size ≤ B →
      ∀ P ∈ calZ (a/2) F d, Holds F P U → swapBlocks U U' P ∈ calZ a F d := by
    intro U U' he hUB P hP hPU
    have hPh := calZ_subset _ _ _ hP
    obtain ⟨h1,h2,-⟩ := mem_host.1 hPh
    have hm : ∀ u v, s(u,v) ∉ U.free ∪ U'.free →
        ((TdHost.freeLeave F (swapBlocks U U' P)).Adj u v ↔ (TdHost.freeLeave F P).Adj u v) := by
      intro u v huv
      rw [mem_union,not_or] at huv
      rw [TdHost.freeLeave,freeLeave_swap_adj_iff he h1 hPU ((he.compatible_iff F).1
        (hPU.compatible h1 h2))]
      simp [huv.1,huv.2,TdHost.freeLeave]
    have e : ((U.free ∪ U'.free).card : ℝ) ≤ 2 * B := by
      have h3 := card_union_le U.free U'.free
      rw [← he.free_eq] at h3
      rw [size] at hUB
      exact_mod_cast (by omega : (U.free ∪ U'.free).card ≤ 2 * B)
    have hT := Tests.perturb hs (tests_of_mem hP) (change_card hm) (δ := a / 2) (by
      rw [div_le_iff₀ ha] at hz
      have h3 : t ≤ t ^ 14 := by
        calc t = t ^ 1 := (pow_one t).symm
          _ ≤ t ^ 14 := pow_le_pow_right₀ hs.one_le (by norm_num)
      have h4 : t * a ≤ t ^ 14 * a := by gcongr
      linarith)
    rw [add_halves] at hT
    exact mem_calZ.2 ⟨(swap_mem_host he hPh hPU).1,fun _ _ h => h.2,hT.rect,hT.rows,hT.fixed⟩
  refine ⟨swap_Mhat F d hE,(hE.prob_approx (calZ_subset a F d) sub (hmap S T hE hSB)
    (hmap T S hE.symm (hE.size_eq ▸ hSB))).trans ?_⟩
  have h := sm.boundary
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at h
  exact h


def swapSize (m B : ℕ) := 2 * B + 2 * (2 * (m + 1) + 3)
def smoothPower (m B : ℕ) := 4 * (m + 1) + 4 + 2 * B + 1

theorem crude_bound_scale {c a : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (R B m : ℕ)
    (hm : minLinks R ≤ m) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {t : ℝ} {F : SimpleGraph V}
      {d : V → ℕ}, Scale R t (meanDeg d) (Fintype.card V) → T ≤ t →
      Setting c t (meanDeg d) F d →
      SmoothingInput (a/2) a F d (smoothPower m B) 1 →
      (calZ a F d).Nonempty → ∀ S : Prescription V, S.size ≤ B →
        prob F (calZ a F d) S ≤ 1025 ^ (6 * B) * weight (meanDeg d) S := by
  set b₀ := 6 * B + 3 + 2 * m + 8 with hb₀
  set B₂ := swapSize m B with hB₂
  set Q := smoothPower m B with hQ
  obtain ⟨T₁,hT₁,hcounts⟩ := counts_scale hc ha R b₀ hm
  refine ⟨max T₁ (max (4 * (6 * (B : ℝ) + 3)) (max (2 * (4 * (B₂ : ℝ)) / a) 6)),
    hT₁.trans (le_max_left _ _), ?_⟩
  intro V _ _ t F d hs hTt hS sm hne S hSB
  simp only [max_le_iff] at hTt
  obtain ⟨g1,g5,g6,g7⟩ := hTt
  have h1t := hs.one_le
  have hN := hs.N_pos
  have hk := hs.k_pos
  have hkN := hs.k_le_N
  have hh1 := hs.one_le_k
  have hN1 := hh1.trans hkN
  have htk : t ≤ meanDeg d := by
    rw [← hs.pow]
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ 20 := pow_le_pow_right₀ h1t (by norm_num)
  set N := (Fintype.card V : ℝ)
  set ν := (N ^ Q)⁻¹
  have hfam : Family F (calZ a F d) (meanDeg d) ((meanDeg d) ^ (m + 1 + 1) / N)
      ((meanDeg d) ^ (m + 1) / N) ν m b₀ B₂ := by
    refine ⟨hne, fun P hP => ?_, fun P hP => ?_, by positivity, fun U U' hE hTB => ?_⟩
    · obtain ⟨h1,h2,-⟩ := mem_host.1 (calZ_subset a F d hP); exact ⟨h1,h2⟩
    · exact hcounts hs g1 hS (calZ_subset a F d hP) (tests_of_mem hP)
    · simpa only [one_mul] using (paired hs ha g6 sm hE hTB).2
  have hΛ : 1 ≤ (meanDeg d) ^ (m + 1 + 1) / N := by
    rw [one_le_div hN, ← hs.pow, ← pow_mul]
    refine hs.hi.trans (pow_le_pow_right₀ h1t ?_)
    unfold minLinks at hm; omega
  have h1 := crude_bound hfam hN1 hk.le hk hkN (by linarith) (by linarith) (B := B) (by linarith) (by linarith) hΛ
    (by rw [pow_succ (meanDeg d) (m + 1)]; ring) le_rfl le_rfl (fun S hS' => by
      refine le_trans ?_ (weight_ge hN1 hh1 (2 * B) hS')
      have hNQ : N ^ Q = N ^ (4 * (m + 1) + 4) * N ^ (2 * B) * N := by
        rw [hQ, smoothPower, pow_succ, pow_add N (4 * (m + 1) + 4) (2 * B)]
      calc N ^ (4 * (m + 1) + 4) * ν ≤ N ^ (4 * (m + 1) + 4) * (N ^ Q)⁻¹ := le_rfl
        _ = (N ^ (2 * B))⁻¹ * N⁻¹ := by rw [hNQ]; field_simp
        _ ≤ (N ^ (2 * B))⁻¹ * 1 := by gcongr; exact inv_le_one_of_one_le₀ hN1
        _ = _ := mul_one _) S.blocks.card S.free.card S rfl rfl (by rw [size] at hSB; omega)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by rw [size] at hSB; omega)) (weight_nonneg hk.le S))

end RealScale

end TdHost.LocalLaw
end
end
