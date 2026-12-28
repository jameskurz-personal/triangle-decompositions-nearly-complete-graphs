module

public import TdHost.Defs
public import StsV4.Pinning.Marginals
public import StsV4.Host.Restricted

/-!
# Section 4. The second-order law with a forbidden graph

Author: James Kurz (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`), Independent Researcher.
-/

@[expose] public section

noncomputable section
namespace TdHost.LocalLaw

open Finset StsV4.Local StsV4.Local.Prescription StsV4.Pinning

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {d : V → ℕ}
  {S T : Prescription V} {i j l : V} {B : ℕ}


/-- The smoothing estimate for a fixed pair of multipliers and exponent. -/
structure SmoothingInput (a a' : ℝ) (F : SimpleGraph V) (d : V → ℕ) (K : ℕ) (C : ℝ) : Prop where
  boundary : (((calZ a' F d \ calZ a F d).card : ℝ) / Zcount a' F d) ≤
    C * ((Fintype.card V : ℝ) ^ K)⁻¹

def epsStar (F : SimpleGraph V) (d : V → ℕ) (X : ℝ) : ℝ :=
  X * maxForbDeg F / (meanDeg d * Fintype.card V) + (meanDeg d / Fintype.card V) ^ 2

def corError (F : SimpleGraph V) (d : V → ℕ) (X : ℝ) : ℝ :=
  X * (X + maxForbDeg F) / (meanDeg d * Fintype.card V) + (meanDeg d / Fintype.card V) ^ 2

abbrev M (F : SimpleGraph V) (d : V → ℕ) := mainTerm F d
abbrev r (d : V → ℕ) (S : Prescription V) (v : V) := (d v : ℝ) - S.fdeg v
abbrev sigma (d : V → ℕ) (v : V) := (d v : ℝ) - meanDeg d

open Classical in
def w (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :=
  if Compatible F S then weight (meanDeg d) S else 0

open Classical in
def edges (F : SimpleGraph V) := F.edgeFinset

omit [DecidableEq V] in
@[simp] lemma mem_edges : s(i,j) ∈ edges F ↔ F.Adj i j := by
  classical
  simp [edges]

def common (F : SimpleGraph V) (i j : V) := (nb (edges F) i ∩ nb (edges F) j).card

lemma nb_card (F : SimpleGraph V) (i : V) : (nb (edges F) i).card = forbDeg F i := by
  classical
  unfold TdHost.forbDeg StsV4.Local.forbDeg
  congr 1
  ext v
  simp [mem_nb]

lemma tri_eq (F : SimpleGraph V) : tri (edges F) = t3 F := by
  classical
  unfold tri t3
  congr 1
  ext b
  simp only [mem_filter]
  refine and_congr_right fun _ => ⟨fun h u hu v hv huv => mem_edges.1 (h
    (mk_mem_pairsOf.2 ⟨⟨hu,hv⟩,huv⟩)), ?_⟩
  intro h e
  induction e with | _ u v =>
  intro he
  obtain ⟨⟨hu,hv⟩,huv⟩ := mk_mem_pairsOf.1 he
  exact mem_edges.2 (h u hu v hv huv)

/-- The extra terms relative to the empty-host polynomial. -/
def correction (F : SimpleGraph V) (S : Prescription V) : ℝ :=
  (∑ v, (TdHost.forbDeg F v : ℝ) * ((S.gdeg v : ℝ) + S.fdeg v)) / 2 -
  meanForbDeg F * S.size -
  ((tri (S.pairs ∪ edges F) : ℝ) - t3 F - triangles S)

def rawPsi (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) := psi d S + correction F S

open Classical in
def Psi (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :=
  if Compatible F S then rawPsi F d S else 0

def Mhat (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :=
  mainTerm F d S * (1 + rawPsi F d S / Fintype.card V)

lemma Mhat_eq (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) :
    Mhat F d S = M F d S * (1 + Psi F d S / Fintype.card V) := by
  classical
  by_cases h : Compatible F S
  · simp [Mhat,M,Psi,h]
  · simp [Mhat,M,mainTerm_of_not_compatible h]

lemma Mhat_zero (h : ¬ Compatible F S) : Mhat F d S = 0 := by
  rw [Mhat, mainTerm_of_not_compatible h, zero_mul]

@[simp] theorem correction_empty (F : SimpleGraph V) : correction F ∅ = 0 := by
  have hz : triangles (∅ : Prescription V) = 0 := by
    rw [triangles, card_eq_zero, filter_eq_empty_iff]
    intro b hb h
    obtain ⟨a,b,c,hab,-,-,rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hb).2
    have he := h (show s(a,b) ∈ pairsOf {a,b,c} by simp [hab])
    simp [pairs_empty] at he
  simp [correction, gdeg, fdeg, pairs_empty, tri_eq,hz]

@[simp] theorem Mhat_empty (F : SimpleGraph V) (d : V → ℕ) : Mhat F d ∅ = 1 := by
  simp [Mhat,rawPsi]

theorem swap_Mhat (F : SimpleGraph V) (d : V → ℕ) (h : SwapEquiv S T) :
    Mhat F d S = Mhat F d T := by
  have hr : resid d S = resid d T := by funext v; simp only [resid,h.fdeg_eq]
  simp only [Mhat,h.mainTerm_eq F d,rawPsi,correction,psi,hr,gdeg,h.pairs_eq,h.size_eq,
    h.blocks_eq,h.free_eq,h.fdeg_eq,triangles_eq]

abbrev law (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) : ApproxLaw V :=
  ⟨F, meanDeg d, prob F (calZ a F d), Mhat F d⟩

theorem marginal_prob_free (a : ℝ) (F : SimpleGraph V) (d : V → ℕ) (S : Prescription V) (i : V) :
    ∑ j ∈ newNeighbours S i, prob F (calZ a F d) (S ∪ pair s(i,j)) =
      r d S i * prob F (calZ a F d) S :=
  prob_marginal_free (calZ_subset a F d) S i

theorem marginal_prob_block (a : ℝ) (d : V → ℕ) (hij : i ≠ j) (hp : s(i,j) ∉ S.pairs)
    (hF : ¬ F.Adj i j) :
    ∑ l ∈ newThirds S i j, prob F (calZ a F d) (S ∪ block {i,j,l}) =
      prob F (calZ a F d) S - prob F (calZ a F d) (S ∪ pair s(i,j)) :=
  prob_marginal_block (calZ_subset a F d) S hij hp hF

end TdHost.LocalLaw
end
end
