module

public import TdHost.Removal.Product
public import TdHost.Removal.Pin

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, Section 8.
-/

@[expose] public section
noncomputable section
namespace TdHost.Removal
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open StsV4.Host (one one_adj bump nbh mem_nbh)
open StsV4.Local (meanDeg degSum)
open LocalLaw (edges common pairCoeff freeProb)
variable {N k : ℕ} {G F : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N}

open Filter
variable {κ a c C w K D X : ℝ} {b : Fin N → ℕ} {l : List (Step N)}

def Growth (κ c : ℝ) (N k : ℕ) := (N:ℝ)^κ / c ≤ k ∧ (k:ℝ) ≤ c * (N:ℝ)^κ

def Cases (C w : ℝ) (k : ℕ) (F : SimpleGraph (Fin N)) :=
  (DeltaPlus F:ℝ)^3 ≤ k/w ∨ ((DeltaPlus F:ℝ)^2 ≤ k/w ∧ Spread F C)

def Initial (k : ℕ) (d : Fin N → ℕ) := ∀ v, k-2 ≤ d v ∧ d v ≤ k

lemma initial_spread (h : Initial k d) (u v : Fin N) : (d u:ℝ) ≤ d v + (2:ℝ) := by
  exact_mod_cast (by have := h u; have := h v; omega : d u ≤ d v + 2)

lemma stage_box (h : Initial k d) (hk : 64 ≤ (k:ℝ)) (hd : (DeltaPlus F:ℝ) ≤ k)
    (s : Stage F d G b) (hs : ∀ u v, (b u:ℝ) - b v ≤ X) : Box k X b := by
  have le : maxForbDeg F ≤ k := (maxForbDeg_le_DeltaPlus F).trans (Nat.cast_le.mp hd)
  refine ⟨?_,?_,hs⟩
  · intro v
    have : (k:ℝ) ≤ b v + (2:ℝ) := by
      exact_mod_cast (by have := h v; have := s.bounds v; omega : k ≤ b v + 2)
    linarith
  · intro v
    exact_mod_cast (by have := h v; have := s.bounds v; omega : b v ≤ 2*k)

lemma arbitrary_order (h : Initial k d) (hk : 64 ≤ (k:ℝ)) (hd : (DeltaPlus F:ℝ) ≤ k)
    (r : Run F d l) : ∀ s ∈ l, Box k (maxForbDeg F + (2:ℝ)) s.d := by
  intro s hs
  have t := r.all (Stage.mk le_rfl rfl) s hs
  apply stage_box h hk hd t
  intro u v
  have h1 : (s.d u:ℝ) ≤ d u + (maxForbDeg F:ℝ) := by exact_mod_cast (t.bounds u).2
  have h2 : (d v:ℝ) ≤ s.d v := Nat.cast_le.mpr (t.bounds v).1
  linarith [initial_spread h u v]

lemma colour_order (h : Initial k d) (hk : 64 ≤ (k:ℝ)) (hd : (DeltaPlus F:ℝ) ≤ k)
    (hs : Spread F C) :
    ∃ l, Run F d l ∧ ∀ s ∈ l, Box k (C+4) s.d := by
  obtain ⟨l,r,t⟩ := balanced_order hs d
  refine ⟨l,r,fun s hm => stage_box h hk hd (r.all (Stage.mk le_rfl rfl) s hm) ?_⟩
  intro u v
  linarith [t s hm u v,initial_spread h u v]

lemma end_stage (F : SimpleGraph (Fin N)) (d : Fin N → ℕ) : Stage F d ⊥ (delta F d) :=
  ⟨bot_le,by ext; simp [delta]⟩

lemma degree_cap (hw : 1 ≤ w) (hc : Cases C w k F) : (DeltaPlus F:ℝ)^2 ≤ k := by
  have h : (1:ℝ) ≤ DeltaPlus F := by exact_mod_cast one_le_DeltaPlus F
  have h' : (k:ℝ)/w ≤ k := div_le_self (by positivity) hw
  rcases hc with e|e
  · exact (pow_le_pow_right₀ h (by norm_num : 2 ≤ 3)).trans (e.trans h')
  exact e.1.trans h'

lemma cubic_error (hd : 1 ≤ D) (hx : 0 ≤ X) (hx' : X ≤ D+2) :
    D*X*(X+D) ≤ 12*D^3 := by
  calc _ ≤ D*(3*D)*(3*D+D) := by gcongr <;> linarith
       _ = _ := by ring

lemma quadratic_error (hd : 1 ≤ D) (hc : 0 ≤ C) :
    D*(C+4)*(C+4+D) ≤ ((C+4)*(C+5))*D^2 := by
  calc _ ≤ D*(C+4)*((C+5)*D) := by gcongr; nlinarith
       _ = _ := by ring

def coeffC (C : ℝ) := 12 + (C+4)*(C+5)

structure Plan (k : ℕ) (F : SimpleGraph (Fin N)) (d : Fin N → ℕ) (C w X : ℝ)
    (l : List (Step N)) : Prop where
  run : Run F d l
  steps : ∀ s ∈ l, Box k X s.d
  last : Box k X (delta F d)
  cap : (DeltaPlus F:ℝ) ≤ k
  one : 1 ≤ X
  sq : X^2 ≤ 25*k
  cost_le : cost k (DeltaPlus F) X N ≤ coeffC C / w + (k:ℝ)^3/N

lemma plan (h : Initial k d) (hk : 64 ≤ (k:ℝ)) (hc : 0 ≤ C) (hC : (C+4)^2 ≤ k)
    (hw : 1 ≤ w) (e : Cases C w k F) : ∃ X l, Plan k F d C w X l := by
  set D := (DeltaPlus F:ℝ)
  have hd : 1 ≤ D := by unfold D; exact_mod_cast one_le_DeltaPlus F
  have h2 : D^2 ≤ k := degree_cap hw e
  have hu : D ≤ k := by nlinarith
  have hk0 : (0:ℝ) < k := by linarith
  have hw0 : 0 < w := by linarith
  have bound : ∀ x : ℝ, D*x*(x+D) ≤ coeffC C * (k/w) →
      cost k D x N ≤ coeffC C/w + (k:ℝ)^3/N := by
    intro x hx
    unfold cost
    apply add_le_add
    · rw [div_le_iff₀ hk0]
      convert hx using 1; ring
    · rw [show (k:ℝ)^3 = k*(k:ℝ)^2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)
  have hd' : (maxForbDeg F:ℝ) ≤ D := Nat.cast_le.mpr (maxForbDeg_le_DeltaPlus F)
  rcases e with h3 | ⟨h2',hs⟩
  · obtain ⟨l,r,_⟩ := balanced_order (F := F) (C := D) (fun u v => by
      have hu' := (Nat.cast_le (α := ℝ)).mpr (forbDeg_le_max F u)
      linarith [Nat.cast_nonneg (α := ℝ) (forbDeg F v)]) d
    refine ⟨maxForbDeg F + (2:ℝ),l,r,arbitrary_order h hk hu r,stage_box h hk hu (end_stage F d) ?_,
      hu,by linarith [Nat.cast_nonneg (α := ℝ) (maxForbDeg F)],?_,bound _ ?_⟩
    · intro u v
      simp only [delta,Nat.cast_add]
      linarith [initial_spread h u v,(Nat.cast_le (α := ℝ)).mpr (forbDeg_le_max F u),
        Nat.cast_nonneg (α := ℝ) (forbDeg F v)]
    · have hx : (maxForbDeg F:ℝ)+2 ≤ 3*D := by linarith
      linarith [pow_le_pow_left₀ (by positivity) hx 2]
    · refine (cubic_error hd (by positivity) (by linarith)).trans ?_
      exact mul_le_mul (by unfold coeffC; exact le_add_of_nonneg_right (by positivity)) h3
        (by positivity) (by unfold coeffC; positivity)
  · obtain ⟨l,r,t⟩ := colour_order h hk hu hs
    refine ⟨C+4,l,r,t,stage_box h hk hu (end_stage F d) ?_,hu,by linarith,by linarith,bound _ ?_⟩
    · intro u v; simp only [delta,Nat.cast_add]; linarith [initial_spread h u v,hs u v]
    · exact (quadratic_error hd hc).trans (mul_le_mul (by unfold coeffC; linarith) h2'
        (by positivity) (by unfold coeffC; positivity))

end TdHost.Removal
end
end
