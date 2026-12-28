module

public import TdHost.LocalLaw.Law

/-!
# The uniform second-order local law

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


open RealScale
open StsV4.Host (expo minLinks)
variable {κ c a X : ℝ}

structure Window (κ c : ℝ) (F : SimpleGraph V) (d : V → ℕ) (X : ℝ) : Prop where
  lo : (Fintype.card V : ℝ)^κ ≤ meanDeg d
  hi : meanDeg d ≤ (Fintype.card V : ℝ)^(1/3 : ℝ)
  forb : (maxForbDeg F : ℝ) ≤ c * meanDeg d
  one : 1 ≤ X
  dev : ∀ v, |sigma d v| ≤ X
  cap : X ≤ c * √(meanDeg d * Real.log (Fintype.card V))

def root (d : V → ℕ) := meanDeg d ^ (1/20 : ℝ)
def links (κ : ℝ) := ⌈1000 / κ⌉₊ + 99
def rounds (κ : ℝ) := 40 * expo κ
def budget (κ : ℝ) (B : ℕ) := B + rounds κ * (4 * links κ + 10)
def power (κ : ℝ) (B : ℕ) := smoothPower (links κ) (budget κ B)
def lawBound (κ c : ℝ) (B : ℕ) :=
  let C := inputConst (max 1 c) (budget κ B)
  (rounds κ + 1 : ℝ) * iterConst (links κ) (iterationConst (links κ) C + 2*C) (rounds κ) B

lemma links_le (hk : 0 < κ) : minLinks (expo κ) ≤ links κ := by
  have := StsV4.Host.minLinks_le_paper hk
  unfold links; omega

lemma large_scale (hk : 0 < κ) (T : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {c X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X →
      Scale (expo κ) (root d) (meanDeg d) (Fintype.card V) ∧ T ≤ root d ∧
      X ≤ max 1 c * root d ^ 14 := by
  obtain ⟨L,_,hl⟩ := log_le_scale 1 (expo κ)
  let T' := max 1 (max T L)
  have ht : 1 ≤ T' := le_max_left _ _
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ)^κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hk).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.1 (htend.eventually_ge_atTop (T'^20))
  refine ⟨max 1 N₁, ?_⟩
  intro V _ _ F d c X hn h
  have hN1 : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_left _ _).trans hn
  have hN := zero_lt_one.trans_le hN1
  have hkT := (hN₁ _ ((le_max_right _ _).trans hn)).trans h.lo
  have hh := (one_le_pow₀ ht).trans hkT
  have hh0 := zero_lt_one.trans_le hh
  have ht0 : 0 < root d := Real.rpow_pos_of_pos hh0 _
  have hp : root d ^ 20 = meanDeg d := by
    rw [root,← Real.rpow_natCast,← Real.rpow_mul hh0.le]; norm_num
  have ht' : T' ≤ root d := le_of_pow_le_pow_left₀ (n := 20) (by norm_num) ht0.le (hkT.trans hp.ge)
  have h1 := ht.trans ht'
  have hs : Scale (expo κ) (root d) (meanDeg d) (Fintype.card V) := by
    refine ⟨h1,hp,?_,?_⟩
    · calc root d ^ 60 = meanDeg d ^ 3 := by rw [← hp,← pow_mul]
           _ ≤ ((Fintype.card V : ℝ)^(1/3 : ℝ))^3 := by gcongr; exact h.hi
           _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hN.le]; norm_num
    · calc (Fintype.card V : ℝ) = ((Fintype.card V : ℝ)^κ)^(1/κ) := by
              rw [← Real.rpow_mul hN.le,mul_one_div_cancel hk.ne',Real.rpow_one]
           _ ≤ meanDeg d ^ (1/κ) := Real.rpow_le_rpow (by positivity) h.lo (by positivity)
           _ ≤ meanDeg d ^ ((expo κ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hh
              ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hk.le).trans (Nat.le_ceil _))
           _ = _ := by rw [Real.rpow_natCast,pow_mul,hp]
  have hT := (le_max_right 1 (max T L)).trans ht'
  have hlog := hl _ _ _ hs ((le_max_right _ _).trans hT)
  rw [one_mul] at hlog
  have hl' : Real.log (Fintype.card V) ≤ root d :=
    (Real.log_le_log hN (by linarith)).trans hlog
  refine ⟨hs,(le_max_left _ _).trans hT,h.cap.trans (mul_le_mul (le_max_right _ _) ?_
    (Real.sqrt_nonneg _) (zero_le_one.trans (le_max_left _ _)))⟩
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hl' hh0.le).trans ?_⟩
  rw [← hp,← pow_succ,← pow_mul]
  exact pow_le_pow_right₀ h1 (by norm_num)

lemma SmoothingInput.tighten {a' C : ℝ} {K : ℕ}
    (sm : SmoothingInput a a' F d (K+1) C) (hN : (0:ℝ) < Fintype.card V)
    (hC : C ≤ Fintype.card V) : SmoothingInput a a' F d K 1 := by
  refine ⟨sm.boundary.trans ?_⟩
  calc _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)^(K+1))⁻¹ := by gcongr
       _ = _ := by rw [pow_succ]; field_simp

/-- A common threshold for both chain lengths and all prescriptions up to B. -/
theorem uniform_hyp (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → SmoothingInput (a/2) a F d (smoothPower (links κ) B) 1 →
      0 < Zcount a F d →
      CleanFactor F (meanDeg d) (Mhat F d) B (inputConst (max 1 c) B) (root d)⁻¹ ∧
      (∀ T : Prescription V, T.size ≤ B →
        prob F (calZ a F d) T ≤ inputConst (max 1 c) B * weight (meanDeg d) T) ∧
      IterHyp (law a F d) d (links κ) B (iterationConst (links κ) (inputConst (max 1 c) B))
        (root d)⁻¹ (epsStar F d X) ∧ (root d)⁻¹ ^ rounds κ ≤ epsStar F d X := by
  obtain ⟨T,_,cr⟩ := crude_bound_scale ha (le_max_left 1 c) (expo κ) B (links κ) (links_le hk)
  obtain ⟨L,_,hl⟩ := log_le_scale (8*a) (expo κ)
  obtain ⟨N,hN⟩ := large_scale hk (max T (max L (2 * (4 * (B : ℝ)) / a)))
  refine ⟨N,?_⟩
  intro V _ _ F d X hn h sm hz
  obtain ⟨hs,ht,hX⟩ := hN hn h
  simp only [max_le_iff] at ht
  have hf := h.forb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) hs.k_pos.le)
  have hne : (calZ a F d).Nonempty := card_pos.1 hz
  have hset : Setting (max 1 c) (root d) (meanDeg d) F d :=
    ⟨fun v => (Nat.cast_le.2 (forbDeg_le_max F v)).trans hf,fun v => (h.dev v).trans hX⟩
  obtain ⟨h1,h2,h3⟩ := hypotheses hs (links_le hk) ha (le_max_left _ _) h.one hf h.dev hX
    (hl _ _ _ hs ht.2.1) ht.2.2 sm hne (cr hs ht.1 hset sm hne)
  exact ⟨h1,h2,h3,scale_rate hs h.one F le_rfl⟩

/-- Theorem 4.1. The error constant and threshold precede the choice of graph and list. -/
theorem local_law (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ} {X : ℝ},
      N₀ ≤ Fintype.card V → Window κ c F d X → SmoothingInput (a/2) a F d (power κ B) 1 →
      0 < Zcount a F d → ∀ S : Prescription V, S.size ≤ B →
      |prob F (calZ a F d) S - Mhat F d S| ≤ lawBound κ c B * (weight (meanDeg d) S * epsStar F d X) := by
  obtain ⟨N,hN⟩ := uniform_hyp hk ha c (budget κ B)
  refine ⟨N,?_⟩
  intro V _ _ F d X hn h sm hz S hS
  obtain ⟨hM,hcr,H,hi⟩ := hN hn h sm hz
  exact iterateLaw (m := links κ) (i := rounds κ) (le_max_left _ _) hM hcr H hi hS

end TdHost.LocalLaw
end
end
