module

public import StsV4.Colour.Moments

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


open Prob.Finite

/-- (P1) and (P2), with the same envelope C for both bounds. -/
structure Admissible (K : V → Finset I) (C : ℕ) : Prop where
  degree : ∀ v, Fintype.card I - 2 ≤ (K v).card
  few : (exceptional K).card ≤ C * Fintype.card I ^ 2
  even : ∀ i, Even (support K i).card
  deficit : ∀ i, Fintype.card V ≤ (support K i).card + C * Fintype.card I

def avg (K : V → Finset I) : ℝ := (D K:ℝ) / Fintype.card I
def missing (K : V → Finset I) (i : I) := Fintype.card V - (support K i).card
def absent (K : V → Finset I) (v : V) := Fintype.card I - (K v).card
def lowerSize (V I : Type) [Fintype V] [Fintype I] (C : ℕ) :=
  Fintype.card V - C * Fintype.card I

theorem total_support (K : V → Finset I) :
    D K = ∑ i, (support K i).card := by
  have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := (univ : Finset I)) (fun v i => i ∈ K v)
  simpa [D,support,bipartiteAbove,bipartiteBelow] using e

theorem total_even (h : Admissible K C) : Even (D K) := by
  rw [total_support]
  have e : ∀ i, ∃ m, (support K i).card = m + m := h.even
  choose m hm using e
  exact ⟨∑ i, m i, by simp_rw [hm,sum_add_distrib]⟩

omit [DecidableEq I] in
lemma balance (K : V → Finset I) (hk : 0 < Fintype.card I) :
    (D K:ℝ) = Fintype.card I * avg K := (mul_div_cancel₀ _ (by positivity)).symm

lemma support_lower (hc : Admissible K C) (i : I) :
    lowerSize V I C ≤ (support K i).card := Nat.sub_le_iff_le_add.mpr (hc.deficit i)

lemma avg_range (hc : Admissible K C) (hk : 0 < Fintype.card I) :
    (lowerSize V I C:ℝ) ≤ avg K ∧ avg K ≤ Fintype.card V := by
  have kp : (0:ℝ) < Fintype.card I := by positivity
  rw [avg,le_div_iff₀ kp,div_le_iff₀ kp,total_support,mul_comm _ (Fintype.card I:ℝ),
    mul_comm (Fintype.card V:ℝ)]
  constructor
  · exact_mod_cast (show Fintype.card I * lowerSize V I C ≤ ∑ i, (support K i).card by
      simpa using sum_le_sum (s := univ) (fun i _ => support_lower hc i))
  · exact_mod_cast (show (∑ i, (support K i).card) ≤ Fintype.card I * Fintype.card V by
      simpa using sum_le_sum (s := univ) (fun i _ => card_le_univ (support K i)))

lemma avg_deficit (hc : Admissible K C) (hk : 0 < Fintype.card I) :
    (Fintype.card V:ℝ) ≤ avg K + C * (Fintype.card I:ℝ) := by
  have h : Fintype.card V ≤ lowerSize V I C + C * Fintype.card I := by unfold lowerSize; omega
  exact (show (Fintype.card V:ℝ) ≤ lowerSize V I C + C * (Fintype.card I:ℝ) by
    exact_mod_cast h).trans (add_le_add_left (avg_range hc hk).1 _)

theorem spread_bound (hc : Admissible K C) (hk : 0 < Fintype.card I) (i : I) :
    |((support K i).card:ℝ) - avg K| ≤ C * (Fintype.card I:ℝ) := by
  have a : ((support K i).card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  have b : (Fintype.card V:ℝ) ≤ (support K i).card + C * (Fintype.card I:ℝ) := by
    exact_mod_cast hc.deficit i
  rw [abs_le]
  constructor <;> linarith [(avg_range hc hk).2,avg_deficit hc hk]

theorem deficits (hc : Admissible K C) (hk : 0 < Fintype.card I) :
    (∀ v, absent K v ≤ 2) ∧ (∀ i, missing K i ≤ C * Fintype.card I) ∧
    (∑ i, (missing K i:ℝ))/Fintype.card I = Fintype.card V - avg K ∧
    ∀ i, |(missing K i:ℝ) - (Fintype.card V - avg K)| ≤ C * (Fintype.card I:ℝ) := by
  have e (i : I) : (missing K i:ℝ) = Fintype.card V - ((support K i).card:ℝ) :=
    Nat.cast_sub (card_le_univ _)
  refine ⟨fun v => by unfold absent; have := hc.degree v; omega,
    fun i => by unfold missing; have := hc.deficit i; omega,?_,fun i => ?_⟩
  · simp_rw [e]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,← total_support,
      sub_div,mul_div_cancel_left₀ _ (by positivity),avg]
  · rw [e,sub_sub_sub_cancel_left,abs_sub_comm]
    exact spread_bound hc hk i

def B₀ (K : V → Finset I) := ∏ i, ((support K i).card-1).doubleFactorial
lemma B₀_pos (K : V → Finset I) : 0 < B₀ K := prod_pos fun _ _ => Nat.doubleFactorial_pos _

def raw (K : V → Finset I) :=
  (F K : ℝ) * Z₂ K / (A K * (B₀ K : ℝ)^2)
def prefactor (K : V → Finset I) := (A K : ℝ) * B₀ K / F K

theorem single_count (h : Admissible K C) : (Nat.card (Single K):ℝ) = B₀ K := by
  rw [separate_count,B₀,Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card,label_size,Gauss.Moments.pairs,ite_eq_left (h.even i)]

theorem stub_count (h : Admissible K C) : (Nat.card (Matching (Stub K)):ℝ) = F K := by
  have e : Fintype.card (Stub K) = D K := by simp [Stub,Fintype.card_sigma,D]
  rw [matching_count,e,Gauss.Moments.pairs,ite_eq_left (total_even h)]
  rfl

theorem probabilities (h : Admissible K C) :
    P₀ K = (Fintype.card (Graph K) : ℝ) * A K / F K ∧
    P₁ K = (Nat.card (GoodOne K) : ℝ) / B₀ K := by
  rw [P₀,P₁,stub_count h,single_count h,good_card,Nat.cast_mul]
  exact ⟨rfl,rfl⟩

/-- Exact moment identities, with the empty uniform sum interpreted using real division. -/
theorem moments_exact (h : Admissible K C) :
    meanCol K = prefactor K * (P₁ K / P₀ K) ∧
    ratio K = raw K * (P₀ K * P₂ K / P₁ K ^ 2) := by
  have ha : (0:ℝ) < A K := by
    exact_mod_cast (show 0 < A K from prod_pos fun _ _ => Nat.factorial_pos _)
  have hb : (0:ℝ) < B₀ K := by
    exact_mod_cast (show 0 < B₀ K from B₀_pos K)
  have hf : (0:ℝ) < F K := by exact_mod_cast Nat.doubleFactorial_pos _
  have e : meanCol K = (Nat.card (GoodOne K) : ℝ) / Fintype.card (Graph K) := by
    simp only [meanCol,uExp,one_card,Nat.cast_sum]
  have e' : second K = (Z₂ K : ℝ)*P₂ K / Fintype.card (Graph K) := by
    simp only [second,uExp,double_count,two_card,Nat.cast_sum,Nat.cast_pow]
  rw [ratio,e,e',prefactor,raw,(probabilities h).1,(probabilities h).2]
  by_cases hg : (Fintype.card (Graph K) : ℝ) = 0
  · simp [hg]
  by_cases hn : (Nat.card (GoodOne K) : ℝ) = 0
  · rw [hn]; simp
  constructor <;> field_simp


open MeasureTheory ProbabilityTheory

/-- The permanent identity needs no restriction at all on support sizes. -/
theorem gaussian_identity (K : V → Finset I) :
    (∫ X : I × I → ℝ, ∏ v, Gauss.Moments.phi (K v) X
      ∂Measure.pi (fun _ => gaussianReal 0 1)) = (Z₂ K : ℝ) / A K :=
  Integral.gaussian_identity K

theorem double_nonempty (hc : Admissible K C) : Nonempty (Double K) := by
  have h := single_count hc
  have p : 0 < Nat.card (Single K) := by
    exact_mod_cast (show (0:ℝ) < Nat.card (Single K) by
      rw [h]
      exact_mod_cast (show 0 < B₀ K from B₀_pos K))
  obtain ⟨m,hm⟩ := Nat.card_pos_iff.mp p |>.1
  exact ⟨fun _ => Equiv.refl _,m,fun x => Prod.ext (hm x) (hm x)⟩

omit [DecidableEq I] in
lemma d_pos (K : V → Finset I) (hk : 0 < Fintype.card I) (hl : 0 < avg K) :
    0 < D K := by
  exact_mod_cast (show (0:ℝ) < D K by rw [balance K hk]; positivity)

omit [DecidableEq I] in
theorem support_range {C : ℕ} (hk : 10 ≤ Fintype.card I)
    (hc' : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    (1000+C)*(Fintype.card I)^5 ≤ lowerSize V I C := by
  let k := Fintype.card I
  have hk' : 10 ≤ k := hk
  have h : 1000+C+k ≤ k^4 := by
    have a : C ≤ k := hc'
    have b : 10^3 ≤ k^3 := by gcongr
    nlinarith [Nat.mul_le_mul_left k b]
  have g : (1000+C)*k^5+C*k ≤ k^100 := by
    calc
      _ ≤ (1000+C+k)*k^5 := by
        rw [add_mul (1000+C) k]
        exact Nat.add_le_add_left (Nat.mul_le_mul hc'
          (Nat.le_self_pow (by decide : 5 ≠ 0) _)) _
      _ ≤ k^4*k^5 := Nat.mul_le_mul_right _ h
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  exact Nat.le_sub_of_add_le (g.trans hr)

/-- The support deficit alone already bounds the number of exceptional vertices. -/
theorem Admissible.of_supports (hdeg : ∀ v, Fintype.card I - 2 ≤ (K v).card)
    (he : ∀ i, Even (support K i).card)
    (hd : ∀ i, Fintype.card V ≤ (support K i).card + C * Fintype.card I) :
    Admissible K C := by
  refine ⟨hdeg, ?_, he, hd⟩
  have h1 : exceptional K ⊆ univ.biUnion fun i => (support K i)ᶜ := by
    intro v hv
    have h2 : K v ≠ univ := by simpa [exceptional] using hv
    obtain ⟨i, hi⟩ : ∃ i, i ∉ K v := by
      by_contra h
      push Not at h
      exact h2 (eq_univ_iff_forall.2 h)
    exact mem_biUnion.2 ⟨i, mem_univ _, by simpa [support] using hi⟩
  calc
    _ ≤ (univ.biUnion fun i => (support K i)ᶜ).card := card_le_card h1
    _ ≤ ∑ i : I, ((support K i)ᶜ).card := card_biUnion_le
    _ ≤ ∑ _i : I, C * Fintype.card I := sum_le_sum fun i _ => by
      rw [card_compl]; have := hd i; omega
    _ = C * Fintype.card I ^ 2 := by rw [sum_const, card_univ, smul_eq_mul]; ring

end TdHost.Palettes
end
end
