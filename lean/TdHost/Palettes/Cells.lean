module

public import TdHost.Palettes.Laplace
public import TdHost.Palettes.Tilt
public import TdHost.Palettes.Pairing

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I} {C : ℕ}

open Integral Cells Prob.Finite Pairing

theorem exceptional_cost (hc : Admissible K C) {w δ t : ℝ}
    (hd : 0 ≤ δ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ σ : Recolour K, Nonempty (Fibre σ) → Regular σ w → |cond σ-t| ≤ δ) :
    |P₂ K-t| ≤ δ + uProb (fun p : Double K => ¬Regular p.1 w) := by
  let : Nonempty (Double K) := double_nonempty hc
  let f (p : Double K) := cond p.1 - t
  let g (p : Double K) := δ + if ¬Regular p.1 w then 1 else 0
  have e (p : Double K) : |f p| ≤ g p := by
    unfold f g
    split
    · obtain ⟨hl,hu⟩ := cond_bounds p.1
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
    · rename_i h
      rw [add_zero]
      exact hs _ ⟨p.2⟩ (not_not.mp h)
  have a : uExp f = P₂ K-t := by
    rw [simple_mix]
    conv_rhs => rhs; rw [← constant (Ω := Double K) t]
    simp only [uExp,f,sum_sub_distrib,sub_div]
  have b : uExp g = δ + uProb (fun p : Double K => ¬Regular p.1 w) := by
    conv_rhs => lhs; rw [← constant (Ω := Double K) δ]
    simp only [uExp,g,uProb,sum_add_distrib,add_div]
    congr!
  rw [← a,← b,abs_le]
  have r := mono (f := fun p => -g p) (g := f) (fun p => (abs_le.mp (e p)).1)
  simp only [uExp,sum_neg_distrib,neg_div] at r
  exact ⟨r,mono fun p => (abs_le.mp (e p)).2⟩

theorem p₂_bound (hc : Admissible K C) {δ w η : ℝ} (hd : 0 ≤ δ)
    (tail : uProb (fun p : Double K => ¬ Regular p.1 w) ≤ η)
    (simple : ∀ σ : Recolour K, Nonempty (Fibre σ) → Regular σ w →
      |cond σ - exp (-((Fintype.card I:ℝ)^2)/4)| ≤ δ * exp (-((Fintype.card I:ℝ)^2)/4)) :
    |P₂ K * exp ((Fintype.card I:ℝ)^2/4) - 1| ≤ δ + η * exp ((Fintype.card I:ℝ)^2/4) := by
  let x := (Fintype.card I:ℝ)^2/4
  have hx : 0 ≤ x := by unfold x; positivity
  have h := exceptional_cost hc (w := w) (t := exp (-x)) (δ := δ * exp (-x)) (by positivity)
    ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
    (by simp only [x,neg_div] at simple ⊢; exact simple)
  have e := mul_le_mul_of_nonneg_right (h.trans (add_le_add le_rfl tail)) (exp_pos x).le
  rw [← abs_of_pos (exp_pos x),← abs_mul,abs_of_pos (exp_pos x),sub_mul,add_mul,
    mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at e
  exact e


theorem simplicity_two 
    (hc : Admissible K C) {w ε η δ : ℝ} (hk : 2 ≤ Fintype.card I)
    (ha : 0 < (Fintype.card V:ℝ)/Fintype.card I)
    (hw : w ≤ ((Fintype.card V:ℝ)/Fintype.card I)/2)
    (he : 4*(slack (Fintype.card (I × I)) 0 : ℝ) ≤ ε*((Fintype.card V:ℝ)/Fintype.card I))
    (ep : ε ∈ Set.Icc (0:ℝ) (1/4))
    (hδ : conditionalError (Fintype.card I) ((Fintype.card V:ℝ)/Fintype.card I) w ε ≤ δ)
    (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (tail : uProb (fun p : Double K => ¬ Regular p.1 w) ≤ η) :
    |P₂ K * exp ((Fintype.card I:ℝ)^2/4) - 1| ≤ 2*δ + η * exp ((Fintype.card I:ℝ)^2/4) := by
  apply p₂_bound hc (mul_nonneg (by norm_num) hd.1) tail
  intro σ hn hr
  obtain ⟨p,q⟩ := conditional_estimate hn hr hk ha hw he ep
  rw [neg_div]
  exact relative_error p hd.2 (q.trans hδ)


/-- A lower bound on the normalizing integral, from the signed saddle estimate. -/
theorem normalizer_lower (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    exp (saddle (Fintype.card I) (avg K) (D K) - 4*(Fintype.card I:ℝ)^2) ≤ (Z₂ K:ℝ) / A K := by
  let k := Fintype.card I
  have h : (152:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  let J := exp (saddle k (avg K) (D K))
  let M := leading k (avg K) (D K)
  have jp : 0 < J := exp_pos _
  have jm : J ≤ M := le_mul_of_one_le_left jp.le (det_ge (by unfold k; omega))
  have u : 1/(8*(k:ℝ)^2) ≤ 1/2 := by field_simp; nlinarith
  have w : exp (4*(k:ℝ)^2) ≥ 2 := by nlinarith [Real.add_one_le_exp (4*(k:ℝ)^2)]
  rw [exp_sub]
  apply le_trans (b := J/2) (div_le_div_of_nonneg_left jp.le (by norm_num) w)
  have g : |(Z₂ K:ℝ)/A K - M| ≤ 1/2*M :=
    (laplace hc hk hC hr).trans (mul_le_mul_of_nonneg_right u (jp.le.trans jm))
  linarith [(abs_le.mp g).1]

theorem cell_exponential (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)

    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V)
    {z : ℝ} (hz : |z| ≤ 1/(8*(Fintype.card I:ℝ)^11)) (t : Test I) :
    let k := (Fintype.card I:ℝ)
    tiltedIntegral (centered K t) z / ((Z₂ K:ℝ)/A K) ≤
      exp (k^2 * log ((Fintype.card V:ℝ)+1) + 5*k^2 +
        (Fintype.card V*(17*k^3*z^2)+3*C*k^2)) := by
  have lo := normalizer_lower hc hk hC hr
  have hl : 0 < avg K := lt_of_lt_of_le (by positivity : (0:ℝ) < (1000+C)*(Fintype.card I:ℝ)^5)
    (le_trans (by exact_mod_cast support_range (by omega : 10 ≤ Fintype.card I) hC hr)
      (avg_range hc (by omega)).1)
  have hi := tilted_upper hc hk hl hz (f := centered K t) (centered_abs (by omega) t)
    (fun v hv => centered_mean (by omega) t v hv)
  apply (div_le_div₀ (exp_pos _).le hi (exp_pos _) lo).trans_eq
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Lemma 6.3. All single cells and all intersections simultaneously. -/
theorem cell_concentration (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    uProb (fun p : Double K => ¬Regular p.1 (width (Fintype.card V))) ≤
      exp (-rate (Fintype.card V)/2) := by
  let n := Fintype.card V
  let k := (Fintype.card I:ℝ)
  have kt : 152 ≤ k := by unfold k; exact_mod_cast hk
  have ht := (root_scales kt (root_range hr)).2.2.2
  have z : 0 ≤ tiltSize n := by unfold tiltSize; positivity
  apply cell_deviation K (B := k^2*log ((n:ℝ)+1)+5*k^2+((n:ℝ)*(17*k^3*tiltSize n^2)+3*C*k^2))
  · intro t u hu
    have e : |u| = tiltSize n := by
      rcases hu with e|e
      · rw [show u = tiltSize n from e,abs_of_nonneg z]
      · rw [show u = -tiltSize n from e,abs_neg,abs_of_nonneg z]
    have e' : u^2 = tiltSize n^2 := by rw [← sq_abs,e]
    have q := cell_exponential hc hk hC hr (z := u) (by rw [e,tilt_id]; exact ht) t
    rw [e'] at q
    exact q
  · have g := root_mgf kt (root_range hr) (show (C:ℝ) ≤ k by unfold k; exact_mod_cast hC)
    rw [root_id] at g
    rw [rate_id,tilt_id]
    exact g


theorem p₂_estimate (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    0 < P₂ K ∧ |log (P₂ K) + (Fintype.card I:ℝ)^2/4| ≤ 1/((Fintype.card I:ℝ)-1)^2 := by
  let k := (Fintype.card I:ℝ)
  have h : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have kt : 152 ≤ k := h
  have kp : 0 < k := by linarith
  have tail := cell_concentration hc hk hC hr
  obtain ⟨a,b,c,d⟩ := cell_scales h (root_range hr)
  rw [root_id,← width_id] at a
  rw [root_id,← Fintype.card_prod] at b
  rw [root_id,← width_id] at c
  rw [← rate_id] at d
  have hv : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hr
  have g := simplicity_two hc (by omega) (by positivity) a b
    ⟨by positivity,by field_simp; linarith [le_self_pow₀ (by linarith : (1:ℝ) ≤ k) (by decide : (6:ℕ) ≠ 0)]⟩ c ⟨by positivity,by field_simp; nlinarith⟩ tail
  apply log_relative (by linarith)
  apply g.trans
  apply (add_le_add le_rfl d).trans
  field_simp
  norm_num


/-- Lemma 6.4. Each logarithm has absolute error at most (k−1)⁻². -/
theorem simplicity (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let k := (Fintype.card I:ℝ)
    0 < P₀ K ∧ 0 < P₁ K ∧ 0 < P₂ K ∧
    |log (P₀ K) + (k^2-1)/4| ≤ 1/(k-1)^2 ∧
    |log (P₁ K) + k*(k-1)/4| ≤ 1/(k-1)^2 ∧
    |log (P₂ K) + k^2/4| ≤ 1/(k-1)^2 := by
  obtain ⟨a,b,p,q⟩ := simplicity_zero_one hc (by omega) (support_range (by omega) hC hr)
  obtain ⟨c,r⟩ := p₂_estimate hc hk hC hr
  exact ⟨a,b,c,p,q,r⟩

/-- All the cell conclusions on one event, including deterministic disjointness
for a common row or a common column. -/
theorem cell_counts (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let n := Fintype.card V
    let k := (Fintype.card I:ℝ)
    uProb (fun p : Double K => ¬ (
      (∀ a, |((cell p.1 a).card:ℝ) - n/k| ≤ width n) ∧
      (∀ a b : I × I, a.1 ≠ b.1 → a.2 ≠ b.2 →
        |((cell p.1 a ∩ cell p.1 b).card:ℝ) - n/(k*(k-1))| ≤ width n) ∧
      (∀ a b : I × I, a ≠ b → (a.1 = b.1 ∨ a.2 = b.2) →
        cell p.1 a ∩ cell p.1 b = ∅))) ≤ exp (-rate n/2) := by
  apply le_trans _ (cell_concentration hc hk hC hr)
  apply mono
  intro p
  split
  · rename_i bad
    have e : ¬ Regular p.1 (width (Fintype.card V)) := fun hp =>
      bad ⟨sizes hp,fun _ _ a b => intersection hp a b,fun _ _ a b => incompatible _ a b⟩
    rw [ite_eq_left e]
  · split <;> norm_num

end TdHost.Palettes
end
end
