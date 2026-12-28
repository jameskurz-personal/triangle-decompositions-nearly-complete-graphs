module

public import TdHost.LocalLaw.SwitchPsi

/-!
# Corollary 4.7. Switching the forbidden graph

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
open StsV4.Host (Legal strip sw bumpTwo twoPairs addTwo fresh_strip fresh_strip'
  addTwo_strip addTwo_strip' bumpTwo_comm twoPairs_compatible twoPairs_size mainTerm_twoPairs)

variable {κ c X : ℝ} {p q u v : V}

lemma log_error {z : ℝ} (hz : |z| ≤ 1 / 2) : |Real.log (1 + z) - z| ≤ 2 * z ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have h3 : 0 < 1 + z := by linarith
  have h4 := Real.log_le_sub_one_of_pos h3
  have h5 := Real.one_sub_inv_le_log_of_pos h3
  have h6 : z - 2 * z ^ 2 ≤ 1 - (1 + z)⁻¹ := by
    have h7 : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    rw [h7, le_div_iff₀ h3]
    nlinarith [sq_nonneg z]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z]

def switchConst (κ c : ℝ) :=
  |psiConst (max 1 c) 2| + errConst κ c * (max 1 c + 1)

def logConst (κ c : ℝ) := 2 * switchConst κ c ^ 2 + errConst κ c

lemma err_nonneg (κ c : ℝ) : 0 ≤ errConst κ c := by unfold errConst; positivity

lemma switch_nonneg (κ c : ℝ) : 0 ≤ switchConst κ c := by
  have := err_nonneg κ c
  have hc : 1 ≤ max 1 c := le_max_left _ _
  unfold switchConst; positivity

lemma eps_upper (h : Window κ c F d X) (hh : 1 ≤ meanDeg d) (hx : X ≤ meanDeg d / 4)
    (hhN : meanDeg d ≤ Fintype.card V) :
    epsStar F d X ≤ (max 1 c + 1) * (meanDeg d / Fintype.card V) := by
  have hn := card_pos_of hh
  have hx1 := h.one
  have hf := h.forb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity))
  rw [epsStar,add_mul,one_mul]
  apply add_le_add
  · calc _ ≤ meanDeg d * (max 1 c * meanDeg d) / (meanDeg d * Fintype.card V) := by
           gcongr; linarith
         _ = _ := by field_simp
  · exact pow_le_of_le_one (by positivity) ((div_le_one hn).2 hhN) (by norm_num)

lemma near {z : ℝ} (h : Window κ c F d X) (hh : 1 ≤ meanDeg d) (hx : X ≤ meanDeg d / 4)
    (hhN : meanDeg d ≤ Fintype.card V) (hs : Compatible F S) (hS : S.size ≤ 2)
    (hb : 0 ≤ center F d S) (he : estimate κ c X F d S z) :
    |z - center F d S| ≤ switchConst κ c * (meanDeg d / Fintype.card V) * center F d S := by
  have hn := card_pos_of hh
  have hf := h.forb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity))
  have hp := raw_bound hh (le_max_left _ _) hf (h.upper hx) hs hS
  have h1 : |rawPsi F d S / Fintype.card V| ≤ |psiConst (max 1 c) 2| * (meanDeg d / Fintype.card V) := by
    rw [abs_div,abs_of_pos hn,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))) hn.le
  unfold estimate at he
  refine (abs_sub_le _ _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [mul_add,mul_one,add_sub_cancel_left,abs_mul,abs_of_nonneg hb]
  have h2 := eps_upper h hh hx hhN
  have h3 := err_nonneg κ c
  calc _ ≤ center F d S * (errConst κ c * ((max 1 c + 1) * (meanDeg d / Fintype.card V))) +
        center F d S * (|psiConst (max 1 c) 2| * (meanDeg d / Fintype.card V)) := by gcongr
       _ = _ := by unfold switchConst; ring

lemma log_count {z : ℝ} (h : Window κ c F d X) (hh : 1 ≤ meanDeg d)
    (hx : X ≤ meanDeg d / 4) (hhN : meanDeg d ≤ Fintype.card V)
    (hsmall : switchConst κ c * (meanDeg d / Fintype.card V) ≤ 1/2)
    (hs : Compatible F S) (hS : S.size ≤ 2)
    (hb : 0 < center F d S) (he : estimate κ c X F d S z) :
    0 < z ∧ |Real.log z - Real.log (center F d S) - rawPsi F d S / Fintype.card V| ≤
      logConst κ c * epsStar F d X := by
  have hn := card_pos_of hh
  have h1 := near h hh hx hhN hs hS hb.le he
  set y := z / center F d S - 1
  have h2 : |y| ≤ switchConst κ c * (meanDeg d / Fintype.card V) := by
    rw [show y = (z - center F d S) / center F d S by unfold y; field_simp,abs_div,
      abs_of_pos hb,div_le_iff₀ hb]
    exact h1
  have h3 := h1.trans (mul_le_mul_of_nonneg_right hsmall hb.le)
  have hz : 0 < z := by linarith [(abs_le.1 h3).1]
  have h4 := log_error (h2.trans hsmall)
  rw [show 1 + y = z / center F d S by unfold y; ring,Real.log_div hz.ne' hb.ne'] at h4
  have h5 : |y - rawPsi F d S / Fintype.card V| ≤ errConst κ c * epsStar F d X := by
    rw [show y - rawPsi F d S / Fintype.card V =
      (z - center F d S * (1 + rawPsi F d S / Fintype.card V)) / center F d S by
        unfold y; field_simp; ring, abs_div,abs_of_pos hb,div_le_iff₀ hb,mul_comm _ (center F d S)]
    exact he
  refine ⟨hz,(abs_sub_le _ y _).trans ((add_le_add h4 h5).trans ?_)⟩
  rw [logConst,add_mul]
  refine add_le_add ?_ le_rfl
  calc _ ≤ 2 * (switchConst κ c * (meanDeg d / Fintype.card V))^2 := by
            rw [← sq_abs y]; gcongr
       _ ≤ _ := by rw [mul_pow,← mul_assoc]; gcongr; exact eps_le F hh h.one

lemma center_pos (h : Window κ c F d X) (hh : 64 ≤ meanDeg d) (hx : X ≤ meanDeg d / 4)
    (hs : Compatible F S) (hS : S.size ≤ 2) (hz : 0 < Zcount 1 F d) : 0 < center F d S := by
  have h1 : 1 ≤ meanDeg d := by linarith
  have hn := card_pos_of h1
  have hw : 0 < weight (meanDeg d) S := by unfold weight; positivity
  have hm := StsV4.Host.mainTerm_ge hs hS h1 (fun v => by simpa using h.lower hh hx v)
  norm_num at hm
  exact mul_pos (by linarith) (by positivity)

set_option maxHeartbeats 900000 in
/-- Corollary 4.7. Here G is the graph after deleting the original two edges, and d'
adds one at all four vertices. The first assertion includes empty families. -/
theorem switch_law (hk : 0 < κ) (c : ℝ) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
      {d : V → ℕ} {X : ℝ} {p q u v : V}, N₀ ≤ Fintype.card V →
      Legal F p q u v →
      let G := strip F p q u v
      let d' := bumpTwo d p q u v
      let F' := sw F p q u v
      Window κ c G d' X → SmoothingInput (1/2) 2 G d' 4 1 →
      SmoothingInput (1/2) 1 G d' (power κ 2) 1 →
      |(Zcount 1 F' d : ℝ) - Zcount 1 F d| ≤
        2 * switchConst κ c * (meanDeg d' / Fintype.card V) * (Zcount 1 F' d + (Zcount 1 F d : ℝ)) ∧
      (0 < Zcount 1 G d' → 0 < Zcount 1 F d ∧ 0 < Zcount 1 F' d ∧
        |Real.log ((Zcount 1 F' d : ℝ) / Zcount 1 F d) -
          (-((t3 F' : ℝ) - t3 F) / Fintype.card V)| ≤
          (2 * logConst κ c + 16) * corError G d' X) := by
  obtain ⟨N,hN⟩ := count_estimate hk c
  obtain ⟨N',hN'⟩ := regular hk c (2 * switchConst κ c)
  refine ⟨max N N',?_⟩
  intro V _ _ F d X p q u v hn hl G d' F' h sm sm'
  obtain ⟨h1,h2⟩ := max_le_iff.1 hn
  obtain ⟨hh,hx,h3,hhN⟩ := hN' h2 h
  have hh1 : 1 ≤ meanDeg d' := by linarith
  have hn0 := card_pos_of hh1
  have hsmall : switchConst κ c * (meanDeg d' / Fintype.card V) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hn0]; linarith
  have h4 := fresh_strip hl
  have h5 := fresh_strip' hl
  have e1 := hN h1 h4 d' (d := d) rfl h sm sm'
  have e2 := hN h1 h5 d' (d := d) (bumpTwo_comm hl d).symm h sm sm'
  rw [addTwo_strip hl] at e1
  rw [addTwo_strip' hl] at e2
  have he : center G d' (twoPairs p u q v) = center G d' (twoPairs p q u v) := by
    rw [center,center,mainTerm_twoPairs h4 h5]
  have hpos : 0 ≤ center G d' (twoPairs p q u v) := by
    unfold center
    exact mul_nonneg (StsV4.Host.mainTerm_nonneg _ _ _) (by positivity)
  have hpos' : 0 ≤ center G d' (twoPairs p u q v) := hpos.trans he.ge
  constructor
  · have n1 := near h hh1 hx hhN (twoPairs_compatible h4) twoPairs_size hpos e1
    have n2 := near h hh1 hx hhN (twoPairs_compatible h5) twoPairs_size hpos' e2
    rw [he] at n2
    rw [mul_assoc (2:ℝ) (switchConst κ c)]
    exact StsV4.Host.close_of_common hpos hsmall n1 n2
      (mul_nonneg (switch_nonneg _ _) (by positivity))
  intro hz
  have hp := center_pos h hh hx (twoPairs_compatible h4) twoPairs_size hz
  obtain ⟨hz1,hl1⟩ := log_count h hh1 hx hhN hsmall (twoPairs_compatible h4) twoPairs_size hp e1
  obtain ⟨hz2,hl2⟩ := log_count h hh1 hx hhN hsmall (twoPairs_compatible h5) twoPairs_size
    (by rw [he]; exact hp) e2
  rw [he] at hl2
  refine ⟨by exact_mod_cast hz1,by exact_mod_cast hz2,?_⟩
  have ht := switch_psi h4 h5 hh1 h.one h.dev
  rw [addTwo_strip hl,addTwo_strip' hl] at ht
  have ht' := div_le_div_of_nonneg_right ht hn0.le
  let Z := center G d' (twoPairs p q u v)
  let A := rawPsi G d' (twoPairs p q u v)
  let A' := rawPsi G d' (twoPairs p u q v)
  have e : Real.log ((Zcount 1 F' d : ℝ) / Zcount 1 F d) -
      (-((t3 F' : ℝ) - t3 F) / Fintype.card V) =
      (Real.log (Zcount 1 F' d) - Real.log Z - A' / Fintype.card V) -
      (Real.log (Zcount 1 F d) - Real.log Z - A / Fintype.card V) +
      (A' - A + ((t3 F' : ℝ) - t3 F)) / Fintype.card V := by
    rw [Real.log_div hz2.ne' hz1.ne']; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hl2 hl1)) (le_trans ?_ ht')).trans ?_)
  · rw [abs_div,abs_of_pos hn0]
  · have hep := eps_nonneg G hh1 h.one
    have hlc : 0 ≤ logConst κ c := add_nonneg (by positivity) (err_nonneg _ _)
    rw [corError_eq]
    apply sub_nonneg.mp
    ring_nf
    positivity

end TdHost.LocalLaw
end
end
