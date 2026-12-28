module

public import TdHost.Evaluation.Transport

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Real Filter Topology Colour.Palette
variable {k : ℕ} {V : Type} [Fintype V]

abbrev listOf (P : V → Finset (Fin k)) := fun v => (P v).card

def correction (G : SimpleGraph V) (d : V → ℕ) : ℝ :=
  let h := Local.meanDeg (delta G d)
  let v := Local.degVar (delta G d)
  removalExponent G - v/(4*(Fintype.card V)) - v^2/(4*(Fintype.card V)^2*h^2)

def collected (G : SimpleGraph V) (P : V → Finset (Fin k)) : ℝ :=
  let d := listOf P
  let D₁ := ∑ v, delta G d v
  (2:ℝ)^((Fintype.card V)-1) * (D₁-1).doubleFactorial / ((Fintype.card V):ℝ)^D₁ *
    ((D P).doubleFactorial / ((D P-1).doubleFactorial:ℝ)) * Palettes.B₀ P *
    exp (((k:ℝ) + Local.meanDeg (delta G d))/4 + correction G d)

lemma fact_split {D : ℕ} (hd : 0 < D) :
    (D.factorial:ℝ) = D.doubleFactorial * ((D-1).doubleFactorial:ℝ) := by
  cases D with
  | zero => omega
  | succ d => exact_mod_cast Nat.factorial_eq_mul_doubleFactorial d

set_option maxHeartbeats 1200000 in
theorem cancel_factorials (G : SimpleGraph V) (P : V → Finset (Fin k))
    (hd : 0 < ∑ v, delta G (listOf P) v) :
    Palettes.mainMean P * removalFactor G (listOf P) *
      pin (∑ v, delta G (listOf P) v) (delta G (listOf P)) = collected G P := by
  let d := listOf P
  let D₁ := ∑ v, delta G d v
  have u : (0:ℝ) < ∏ v, ((d v).factorial:ℝ) := prod_pos fun _ _ => by positivity
  have v : (0:ℝ) < ∏ v, ((delta G d v).factorial:ℝ) := prod_pos fun _ _ => by positivity
  have w : (0:ℝ) < D₁.doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have a : (A P:ℝ) = ∏ v, ((d v).factorial:ℝ) := by rw [A,Nat.cast_prod]
  simp only [Palettes.mainMean,Palettes.prefactor,a,Fintype.card_fin,removalFactor,
    prod_div_distrib,pin,fact_split hd,collected,correction,Colour.Palette.F]
  simp only [exp_add,exp_sub]
  rw [show ((k:ℝ)-1)/4 = k/4 - 1/4 by ring,show (Local.meanDeg (delta G (listOf P))+1)/4 =
    Local.meanDeg (delta G (listOf P))/4 + 1/4 by ring,
    show ((k:ℝ)+Local.meanDeg (delta G (listOf P)))/4 =
    k/4 + Local.meanDeg (delta G (listOf P))/4 by ring]
  simp only [exp_add,exp_sub,div_eq_mul_inv,mul_inv]
  unfold D₁ d at *
  change (0:ℝ) < ∏ v, (((listOf P) v).factorial:ℝ) at u
  unfold D listOf at *
  field_simp

/-- Collect the three uniform relative errors, before expanding the packing count. -/
theorem collect (T : Pinning.EmptyTestsInput) (L : Pinning.EmptyLocalLawInput)
    (R : RemovalInput) {κ c C κ₀ b z ε : ℝ} (hk : 0 < κ) (hu : κ < 1/100)
    (hc : 0 < c) (hC : 0 ≤ C) (hκ₀ : 0 < κ₀) (hb : 0 < b) (hz : 0 < z)
    {ω : ℕ → ℝ} (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ (Fintype.card V) → ∀ k ≥ 152, k^100 ≤ (Fintype.card V) → Reserve.Scale κ c (Fintype.card V) k →
    ∀ (G : SimpleGraph V) (P : V → Finset (Fin k)),
      Palettes.Admissible P 12 →
      ((DeltaPlus G:ℝ)^3 ≤ k / ω (Fintype.card V) ∨
        ((DeltaPlus G:ℝ)^2 ≤ k / ω (Fintype.card V) ∧ ∀ u v, (forbDeg G u:ℝ) - forbDeg G v ≤ C)) →
      let d := listOf P
      let D₁ := ∑ v, delta G d v
      Range κ₀ b z D₁ (delta G d) →
      0 < D₁ → 0 < StsV4.partialStsCount (Fintype.card V) (Pinning.level (Fintype.card V) D₁) →
      ∃ x y w : ℝ, |x| ≤ 4/((k:ℝ)-1)^2 ∧ |y| ≤ ε ∧ |w| ≤ ε ∧
        meanCol P * (Omega G d).card = (1+x)*(1+y)*(1+w) *
          StsV4.partialStsCount (Fintype.card V) (Pinning.level (Fintype.card V) D₁) * collected G P := by
  obtain ⟨m,r⟩ := R.transfer κ c C hk hu hc hC 12 ω hw ε he
  obtain ⟨n,p⟩ := Pinning.theorem_5_1 T L hκ₀ hb hz ε he
  refine ⟨max m n,?_⟩
  intro V _ _ hN k hk' hkn sc G P ha hg d D₁ win hD hp
  have ex : (univ.filter fun v => d v ≠ k) ⊆ Colour.Palette.exceptional P := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,fun eq => (mem_filter.mp hv).2 ?_⟩
    simp [d,listOf,eq]
  obtain ⟨_,_,y,hy,ey⟩ := r (le_of_max_le_left hN) k sc G d
    (fun v => ⟨by simpa [d,listOf] using ha.degree v,by simpa [d,listOf] using card_le_univ (P v)⟩)
    ((card_le_card ex).trans (by simpa using ha.few)) win.parity win.six hg
  let eV := Fintype.equivFin V
  obtain ⟨_,eq,h⟩ := p (Fintype.card V) (le_of_max_le_right hN) D₁ _ (win.transfer eV)
  rw [eq,pin_relabel,← empty_relabel] at h
  have e := (Palettes.palette_moments ha (by simpa using hk') (by simp; omega) (by simpa using hkn)).1
  rw [Fintype.card_fin] at e
  have hn : 0 < (Fintype.card V) := by exact lt_of_lt_of_le (by positivity) hkn
  have u : 0 < Palettes.mainMean P := mul_pos (Palettes.prefactor_pos P) (exp_pos _)
  have v : 0 < pin D₁ (delta G d) := by
    have : (0:ℝ) < ∏ i, ((delta G d i).factorial:ℝ) := prod_pos fun _ _ => by positivity
    unfold pin
    positivity
  refine ⟨_,y,_,e,hy,h,?_⟩
  rw [ey,← cancel_factorials G P hD]
  simp only [show ∀ x : ℝ, 1+(x-1) = x by intro x; ring]
  change _ = _ * (StsV4.partialStsCount (Fintype.card V) (Pinning.level (Fintype.card V) D₁):ℝ) *
    (Palettes.mainMean P * removalFactor G d * pin D₁ (delta G d))
  field_simp

#print axioms cancel_factorials
#print axioms collect

end TdHost.Evaluation
end
end
