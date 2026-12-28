module

public import TdHost.Pinning.Window
public import StsV4.Pinning.Theorem13

/-!
# Section 5.2. Parity-conditioned Poisson normalization and variance tilt

James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.Pinning

open Finset StsV4.Local StsV4.Pinning StsV4.Pinning.Ratio
open StsV4.Partial (Typical.h)


open StsV4.Pinning.Theorem13
open scoped Nat

variable {κ ε : ℝ}

/-- One parity-conditioned Poisson coordinate with real parameter H. -/
def mass (H : ℝ) (r j : ℕ) : ℝ := pw H r j / G H r

lemma mass_hasSum {H : ℝ} {r : ℕ} (hH : 1 ≤ H) (hr : r < 2) :
    HasSum (mass H r) 1 := by
  have a := (hasSum_pw hr H).div_const (G H r)
  rwa [div_self (G_pos hH _).ne'] at a

lemma mass_nonneg {H : ℝ} (hH : 1 ≤ H) (r j : ℕ) : 0 ≤ mass H r j :=
  div_nonneg (pw_nonneg (by linarith) _ _) (G_pos hH r).le

def sumMass (N D : ℕ) (H : ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ piAntidiag (univ : Finset (Fin N)) D, ∏ i, mass H r (d i)

lemma G_factor (H : ℝ) (r : ℕ) :
    G H r = Real.exp H / 2 * (1 + (-1) ^ r * Real.exp (-(2 * H))) := by
  have e : Real.exp (-H) = Real.exp H * Real.exp (-(2 * H)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [G, e]; ring

/-- Equation (5.6), for either parity and arbitrary real H. -/
theorem poisson {N : ℕ} (H : ℝ) (r : ℕ) (d : Fin N → ℕ) (hd : ∀ i, d i % 2 = r) :
    ∏ i, mass H r (d i) =
      (2 * Real.exp (-H) / (1 + (-1) ^ r * Real.exp (-(2 * H)))) ^ N *
        H ^ (∑ i, d i) * wt d := by
  have a : 2 * Real.exp (-H) / (1 + (-1) ^ r * Real.exp (-(2 * H))) = (G H r)⁻¹ := by
    rw [G_factor, Real.exp_neg, mul_inv, inv_div, div_eq_mul_inv, div_eq_mul_inv]
  rw [a, wt, ← prod_pow_eq_pow_sum]
  have e : (G H r)⁻¹ ^ N = ∏ _i : Fin N, (G H r)⁻¹ := by simp
  rw [e, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mass, pw, ite_eq_left (hd i)]
  ring

lemma sumMass_eq (N D : ℕ) (H : ℝ) (r : ℕ) :
    sumMass N D H r = H ^ D * Zs N D r / G H r ^ N := by
  rw [sumMass, Zs, parityLists, sum_filter, mul_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = D := by simpa using hd
  simp only [mass]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  by_cases h2 : ∀ i, d i % 2 = r
  · rw [ite_eq_left h2, wt, ← h1, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [pw, ite_eq_left (h2 i), div_eq_mul_inv]
  · rw [ite_eq_right h2, mul_zero]
    push Not at h2
    obtain ⟨i, hi⟩ := h2
    exact prod_eq_zero (mem_univ i) (by rw [pw, ite_eq_right hi])

/-- The parity multinomial estimate with its exponentially small error, uniform in D. -/
lemma parity_estimate {N D r : ℕ} {H : ℝ} (hn : 1 ≤ N) (hr : r < 2)
    (hp : D % 2 = (r * N) % 2) (hd : (D : ℝ) = N * H) (hl : Real.log N ≤ H) :
    |Zs N D r / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) - 1| ≤ 2 * (N : ℝ)⁻¹ ∧
    N * Real.exp (-(2 * H)) ≤ (N : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hn
  have h : N * Real.exp (-(2 * H)) ≤ (N : ℝ)⁻¹ := by
    calc _ ≤ N * Real.exp (-(2 * Real.log N)) := by gcongr
         _ = _ := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; field_simp
  exact ⟨Zs_asymp hn hr hp hd hl (by linarith), h⟩

/-- Lemma 5.3. Uniform even for H as small as log N. -/
theorem lemma_5_3 : ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D r : ℕ, ∀ H : ℝ,
    r < 2 → D % 2 = (r * N) % 2 → (D : ℝ) = N * H → Real.log N ≤ H →
    |sumMass N D H r / (2 / √(2 * Real.pi * N * H)) - 1| ≤ η := by
  intro η hη
  set ζ := min (η / 16) (1 / 16) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ ≤ 1 / 16 := min_le_right _ _
  have hζη : ζ ≤ η / 16 := min_le_left _ _
  obtain ⟨n₁, hst1, hst⟩ := stirling hζ0
  obtain ⟨n₂, hlog⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 1))
  refine ⟨max n₁ (max n₂ ⌈8 / ζ⌉₊), fun N hn D r H hr hp hd hl => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have hN := hst1.trans hn.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hH : 1 ≤ H := (hlog N hn.2.1).trans hl
  have hH0 : 0 < H := by linarith
  have hDN : N ≤ D := by exact_mod_cast (show (N : ℝ) ≤ D by rw [hd]; nlinarith)
  have hsmall : (N : ℝ)⁻¹ ≤ ζ / 8 := by
    rw [inv_le_comm₀ hN0 (by positivity), inv_div]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn.2.2)
  obtain ⟨b, hexp⟩ := parity_estimate hN hr hp hd hl
  have b1 := b.trans (show 2 * (N : ℝ)⁻¹ ≤ ζ by linarith)
  have b2 := hst D (hn.1.trans hDN)
  have den : √(2 * D * Real.pi) * ((D : ℝ) / Real.exp 1)^D =
      (N : ℝ)^D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H)) * H ^ D) := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, hd, mul_pow, Real.exp_neg,
      show 2 * (N * H : ℝ) * Real.pi = 2 * Real.pi * N * H by ring]
    ring
  rw [den] at b2
  have hπ := Real.pi_pos
  set z := (-1 : ℝ) ^ r * Real.exp (-(2 * H)) with hz
  have hGz : G H r = Real.exp H / 2 * (1 + z) := G_factor H r
  have hz1 : |z| = Real.exp (-(2 * H)) := by
    rw [hz, abs_mul, abs_sign, one_mul, abs_of_pos (Real.exp_pos _)]
  have hNz : N * |z| ≤ ζ / 8 := by rw [hz1]; exact hexp.trans hsmall
  have hz2 : |z| ≤ ζ / 8 := (le_mul_of_one_le_left (abs_nonneg _) hN1).trans hNz
  have hz3 : |z| ≤ 1 / 2 := by linarith
  have h1z : 0 < 1 + z := by linarith [(abs_le.1 hz3).1]
  have b3 : |(1 + z) ^ N - 1| ≤ ζ := by
    have e1 : (1 + z) ^ N = Real.exp (N * Real.log (1 + z)) := by
      rw [Real.exp_natCast_mul, Real.exp_log h1z]
    have e2 : |Real.log (1 + z)| ≤ 2 * |z| := by
      have e3 := log_approx hz3
      have e4 := abs_sub_abs_le_abs_sub (Real.log (1 + z)) z
      have e5 : 2 * z ^ 2 ≤ |z| := by rw [← sq_abs]; nlinarith [abs_nonneg z]
      linarith
    have e3 : |N * Real.log (1 + z)| ≤ ζ / 4 := by
      rw [abs_mul, abs_of_pos hN0]
      have := mul_le_mul_of_nonneg_left e2 hN0.le
      linarith
    rw [e1]
    have e4 := Real.abs_exp_sub_one_le (e3.trans (by linarith : ζ / 4 ≤ 1))
    linarith
  -- the quotient
  set s := (D ! : ℝ) / ((N : ℝ) ^ D * (√(2 * Real.pi * N * H) * Real.exp (-(N * H : ℝ)) * (H : ℝ) ^ D)) with hs
  set a := Zs N D r / (2 * (N : ℝ) ^ D / (2 ^ N * D !)) with ha
  have hF : (0 : ℝ) < D ! := by positivity
  have key : sumMass N D H r / (2 / √(2 * Real.pi * N * H)) = a / (s * (1 + z) ^ N) := by
    have e1 : √(2 * Real.pi * N * H) ≠ 0 := by positivity
    have e2 : Real.exp (-(N * H : ℝ)) = (Real.exp H ^ N)⁻¹ := by
      rw [Real.exp_neg, Real.exp_natCast_mul]
    rw [sumMass_eq, hGz, mul_pow, div_pow, ha, hs, e2]
    have e3 : (1 + z) ^ N ≠ 0 := by positivity
    field_simp
  rw [key]
  have b4 : |s * (1 + z) ^ N - 1| ≤ 3 * ζ := by
    have e1 : s * (1 + z) ^ N - 1 = (s - 1) * (1 + z) ^ N + ((1 + z) ^ N - 1) := by ring
    have e2 : |(1 + z) ^ N| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; linarith [(abs_le.1 b3).2]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul b2 e2 (abs_nonneg _) hζ0.le
    linarith
  have := quot_bound (ζ := 3 * ζ) (by linarith) (b1.trans (by linarith)) b4
  linarith

/- The finite tail bounds of StsV4 work at any mean. Use the two endpoint
estimates in large to set the truncation and deviation parameters uniformly. -/
set_option maxHeartbeats 1000000 in
/-- Lemma 5.4. The conditional weights are wt d / Zs by (5.6). -/
theorem lemma_5_4 (h0 : 0 < κ) (he : 0 < ε) {c : ℝ} (hc : 6 ≤ c) :
    ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ l : ℕ, (N : ℝ) ^ κ ≤ Typical.h N l →
      Typical.h N l ≤ (N : ℝ) ^ (1 / 3 - ε) →
        0 < Zs N (N * (N - 1) - 6 * l) ((N - 1) % 2) ∧
        |(∑ d ∈ lists N l c, Real.exp (-U d) * wt d) / Zs N (N * (N - 1) - 6 * l) ((N - 1) % 2) /
          Real.exp (-(Typical.h N l + 1) / 4) - 1| ≤ η := by
  classical
  intro η hη
  obtain ⟨D₀, -, hst⟩ := stirling one_pos
  set δ := min (η / 8) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδη : δ ≤ η / 8 := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := large h0 he (64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2) 3
  refine ⟨max N₁ (max (D₀ + 2) ⌈1000 / δ⌉₊), fun N hN l hlo hhi => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨g1, g2, g3⟩ := hN
  obtain ⟨k1, k2, k3⟩ := hN₁ N g1 _ hlo hhi
  have hNδ : 1000 ≤ δ * N := by
    have := (Nat.le_ceil (1000 / δ)).trans (by exact_mod_cast g3 : ((⌈1000 / δ⌉₊ : ℕ) : ℝ) ≤ N)
    rwa [div_le_iff₀' hδ0] at this
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1000 : (1000 : ℝ) ≤ N := by nlinarith
  have hc2 : (36 : ℝ) ≤ c ^ 2 := by nlinarith
  have hMpos : 0 < 64 * c ^ 4 / δ ^ 2 := by positivity
  set h := Typical.h N l with hh
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by linarith
  have hL3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hcL : 16 * c ^ 2 * L ≤ h := by
    refine le_trans ?_ k2
    have : 0 < L := by linarith
    calc 16 * c ^ 2 * L ≤ (64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2) * L := by gcongr; linarith
      _ ≤ _ := by gcongr
  have hLh : 576 * L ≤ h := by nlinarith
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hh3 : h ^ 3 ≤ N := by
    refine le_trans ?_ k3
    have e1 : 1 ≤ 64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2 := by linarith
    have e2 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    calc h ^ 3 = 1 * h ^ 3 * 1 := by ring
      _ ≤ _ := by gcongr
  have hh2 : h ^ 2 ≤ N := (pow_le_pow_right₀ hh1 (by norm_num)).trans hh3
  have hhN : h ≤ N := by nlinarith
  have h6 := six_le hN2 hh0
  set D := N * (N - 1) - 6 * l with hD
  set ε := (N - 1) % 2 with hε
  have hDh : (D : ℝ) = N * h := (mul_h hN2 h6).symm
  have hε2 : ε < 2 := Nat.mod_lt _ (by norm_num)
  have hpar : D % 2 = (ε * N) % 2 := by
    have e1 : (N * (N - 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self N)
    have e2 : (ε * N) % 2 = 0 := by
      rw [hε, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]; exact e1
    omega
  have hexpL : Real.exp (-L) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]
  have hexp2 : Real.exp (-(2 * h)) ≤ (N : ℝ)⁻¹ ^ 2 := by
    rw [← hexpL, ← Real.exp_natCast_mul, Real.exp_le_exp]; push_cast; linarith
  have hexp3 : N * Real.exp (-(2 * h)) ≤ (N : ℝ)⁻¹ := by
    calc _ ≤ N * (N : ℝ)⁻¹ ^ 2 := by gcongr
      _ = _ := by field_simp
  have hNinv : (N : ℝ)⁻¹ ≤ δ / 1000 := by
    rw [inv_le_comm₀ hN0 (by positivity), inv_div, div_le_iff₀' hδ0]; exact hNδ
  have hDN : D₀ ≤ D := by
    have e1 : (D₀ : ℝ) ≤ D := by
      have : (D₀ : ℝ) ≤ N := by exact_mod_cast (by omega : D₀ ≤ N)
      rw [hDh]; nlinarith
    exact_mod_cast e1
  have hsc : Scale N D ε h := scale_of (by omega) hε2 hpar hDh hh1 (by linarith) hhN
    (by linarith) (hst D hDN)
  have hZ : 0 < Zs N D ε := by
    have h2 := hsc.poly
    have h3 : 0 < G h ε ^ N := pow_pos (G_pos hh1 ε) N
    by_contra h4
    push Not at h4
    have : 12 * (N : ℝ) ^ 2 * (h ^ D * Zs N D ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4)
    linarith
  refine ⟨hZ, ?_⟩
  -- the parameters
  set r := c * √(h * L) with hr
  set θ := √(L / h) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = L / h := Real.sq_sqrt (by positivity)
  have hhθ : h * θ ^ 2 = L := by rw [hθ2]; field_simp
  have hθr : θ * r = c * L := by
    have e1 : √(L / h) * √(h * L) = L := by
      rw [← Real.sqrt_mul (by positivity), show L / h * (h * L) = L ^ 2 by field_simp,
        Real.sqrt_sq (by linarith)]
    rw [hr, hθ]
    calc _ = c * (√(L / h) * √(h * L)) := by ring
      _ = _ := by rw [e1]
  have hθ1 : 2 * θ ≤ 1 := by
    have : θ ≤ 1 / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hh0]; linarith
    linarith
  have hr2 : r ^ 2 = c ^ 2 * (h * L) := by rw [hr, mul_pow, Real.sq_sqrt (by positivity)]
  -- the mean of the truncated square
  obtain ⟨M, hM, hM'⟩ := mean_Zt (κ₀ := δ / 4) (r := r) hε2 hh1 hθ0 hθ1
    (num1 hL1 hc hθ0 hN0 hexpL hhθ hθr (by linarith) hh2 hhN (by linarith))
  have hcL1 : 1 ≤ c ^ 2 * L := one_le_mul_of_one_le_of_one_le (by linarith) hL1
  have hB : ∀ j, |Zt h r j - h| ≤ c ^ 2 * (h * L) := by
    intro j
    have e1 := Zt_nonneg h r j
    have e2 := Zt_le h (r := r) j
    rw [hr2] at e2
    have e3 : h ≤ c ^ 2 * (h * L) := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hB1 : 1 ≤ c ^ 2 * (h * L) := by nlinarith
  -- the exceptional sets
  have t1 := tail_window hsc (r := r) hθ0.le (by linarith)
  have t2 := tail_var hsc (r := r) hδ0 hM hM' hB (by linarith)
  set Z := Zs N D ε with hZd
  set A := Real.exp (-(h + 1) / 4) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have t1' : ∑ d ∈ (parityLists N D ε).filter (fun d => ¬∀ i, |(d i : ℝ) - h| ≤ r), wt d ≤ δ * Z := by
    refine t1.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    exact num0 hL1 hc hN0 hexpL hhθ hθr (by linarith) (by linarith)
  have t2' : ∑ d ∈ (parityLists N D ε).filter (fun d => (∀ i, |(d i : ℝ) - h| ≤ r) ∧
      N * δ < |∑ i, ((d i : ℝ) - h) ^ 2 - N * h|), wt d ≤ δ * A * Z := by
    refine t2.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
    refine num2 hh1 hL1 hδ0 (by linarith) hN0 hexpL (by linarith) ?_
    refine le_trans ?_ k3
    have e1 : 64 * c ^ 4 / δ ^ 2 ≤ 64 * c ^ 4 / δ ^ 2 + 16 * c ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 (by positivity)) (by positivity)
  exact combine hN2 h6 hh.symm hr.symm hh1 hδ0 hδ1 hδη hD hε hZ t1' t2'

/-- The finite conditional expectation in Lemma 5.4. -/
def conditionalTilt (N l : ℕ) (c : ℝ) : ℝ :=
  (∑ d ∈ lists N l c, Real.exp (-U d) * ∏ i, mass (Typical.h N l) ((N-1)%2) (d i)) /
    sumMass N (N*(N-1)-6*l) (Typical.h N l) ((N-1)%2)

/-- Conditioning on the total cancels all common Poisson factors exactly. -/
theorem conditionalTilt_eq {N l : ℕ} {c : ℝ} (hh : 1 ≤ Typical.h N l) :
    conditionalTilt N l c = (∑ d ∈ lists N l c, Ups d) /
      Zs N (N*(N-1)-6*l) ((N-1)%2) := by
  set H := Typical.h N l
  set D := N*(N-1)-6*l
  set r := (N-1)%2
  have hp : 0 < H := by linarith
  have hg := G_pos hh r
  have eq : ∀ d ∈ lists N l c, ∏ i, mass H r (d i) = H^D * wt d / G H r ^ N := by
    intro d hd
    have ht : ∑ i, d i = D := (mem_lists.mp hd).1.1
    simp only [mass]
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, wt,
      ← ht, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => by rw [pw, ite_eq_left ((mem_lists.mp hd).1.2 i), div_eq_mul_inv]
  have hsum : (∑ d ∈ lists N l c, Real.exp (-U d) * ∏ i, mass H r (d i)) =
      H^D * (∑ d ∈ lists N l c, Ups d) / G H r ^ N := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    rw [eq d hd, Ups, wt]
    ring
  unfold conditionalTilt
  rw [hsum, sumMass_eq]
  change H^D * _ / G H r ^ N / (H^D * Zs N D r / G H r ^ N) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero N hg.ne'), mul_div_mul_left _ _ (pow_ne_zero D hp.ne')]

/-- Lemma 5.4 in conditional probability notation. -/
theorem tilt (hk : 0 < κ) (he : 0 < ε) {c : ℝ} (hc : 6 ≤ c) :
    ∀ η > (0 : ℝ), ∃ n : ℕ, ∀ N ≥ n, ∀ l : ℕ, (N : ℝ)^κ ≤ Typical.h N l →
      Typical.h N l ≤ (N : ℝ)^(1/3-ε) →
      |conditionalTilt N l c / Real.exp (-(Typical.h N l + 1) / 4) - 1| ≤ η := by
  intro η hη
  obtain ⟨n,t⟩ := lemma_5_4 hk he hc η hη
  refine ⟨max n 1, fun N hn l hlo hhi => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (le_of_max_le_right hn : 1 ≤ N)
  rw [conditionalTilt_eq ((Real.one_le_rpow hN hk.le).trans hlo)]
  exact (t N (le_of_max_le_left hn) l hlo hhi).2

#print axioms mass_hasSum
#print axioms sumMass_eq
#print axioms parity_estimate
#print axioms conditionalTilt_eq
#print axioms tilt
#print axioms poisson
#print axioms lemma_5_3
#print axioms lemma_5_4

end TdHost.Pinning
end
end
