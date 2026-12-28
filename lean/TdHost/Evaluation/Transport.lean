module

public import TdHost.Evaluation.Relabel
public import TdHost.Evaluation.Triangles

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

def removalExponent (G : SimpleGraph V) : ℝ :=
  (1/((Fintype.card V):ℝ)) * ((edges G:ℝ) + ∑ v, ((forbDeg G v).choose 2 : ℝ) -
    (edges G:ℝ)^2/(Fintype.card V) - TdHost.t3 G)

def removalFactor (G : SimpleGraph V) (d : V → ℕ) : ℝ :=
  (∏ v, ((delta G d v).factorial:ℝ) / (d v).factorial) *
    ((∑ v, d v).doubleFactorial / ((∑ v, delta G d v).doubleFactorial : ℝ)) *
      exp (removalExponent G)

/-- Proposition 8.1 with positive counts and the relative error outside
the complete product in (8.2). -/
structure RemovalInput : Prop where
  bound : ∀ (κ c C : ℝ), 0 < κ → κ < 1/100 → 0 < c → 0 ≤ C →
    ∀ (A : ℕ) (ω : ℕ → ℝ), Tendsto ω atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, Reserve.Scale κ c N k →
    ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      (∀ v, k-2 ≤ d v ∧ d v ≤ k) → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 →
      (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      ((DeltaPlus G:ℝ)^3 ≤ k / ω N ∨
        ((DeltaPlus G:ℝ)^2 ≤ k / ω N ∧ ∀ u v, (forbDeg G u:ℝ) - forbDeg G v ≤ C)) →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty ∧
      ∃ θ : ℝ, |θ| ≤ ε ∧ ((Omega G d).card:ℝ) =
        (1+θ) * (Omega ⊥ (delta G d)).card * removalFactor G d

variable {W : Type} [Fintype W]

lemma deg_equiv (e : V ≃ W) (G : SimpleGraph V) (H : SimpleGraph W)
    (a : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) (v : V) :
    forbDeg H (e v) = forbDeg G v := by
  symm
  apply card_equiv e
  intro u
  simp only [mem_filter,mem_univ,a]

lemma omega_equiv [DecidableEq V] [DecidableEq W] (e : V ≃ W)
    (G : SimpleGraph V) (d : V → ℕ) :
    (Omega (G.comap e.symm) (d ∘ e.symm)).card = (Omega G d).card := by
  symm
  apply card_equiv (relabel e)
  intro P
  have a (u v : V) : (G.comap e.symm).Adj (e u) (e v) ↔ G.Adj u v := by simp
  have b (u v : V) : (freeLeave (G.comap e.symm) (relabel e P)).Adj (e u) (e v) ↔
      (freeLeave G P).Adj u v := and_congr (leaveGraph_relabel e P u v) (not_congr (a u v))
  rw [mem_Omega,mem_Omega,isPacking_relabel_iff]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h T ht u hu v hv
      exact h _ ((mem_relabel e).mp ht) _ (mem_map_of_mem _ hu) _ (mem_map_of_mem _ hv)
    intro h T ht u hu v hv
    exact fun p => h _ ((map_mem_relabel e).mpr ht) _ (mem_map_of_mem _ hu) _
      (mem_map_of_mem _ hv) ((a u v).mpr p)
  rw [← e.forall_congr_right]
  simp only [deg_equiv e _ _ b,Function.comp_apply,Equiv.symm_apply_apply]

lemma triangle_equiv (e : V ≃ W) (G : SimpleGraph V) :
    t3 (G.comap e.symm) = t3 G := by
  symm
  change (triangles G).card = (triangles _).card
  apply card_equiv e.finsetCongr
  intro T
  rw [triangle_mem,triangle_mem,Equiv.finsetCongr_apply,card_map]
  apply and_congr_right
  intro _
  constructor
  · intro h u hu v hv ne
    exact h _ (mem_map_equiv.mp hu) _ (mem_map_equiv.mp hv) (fun eq => ne (e.symm.injective eq))
  intro h u hu v hv ne
  have a := h _ (mem_map_of_mem _ hu) _ (mem_map_of_mem _ hv) (fun eq => ne (e.injective eq))
  simpa using a

lemma factor_equiv (e : V ≃ W) (G : SimpleGraph V) (d : V → ℕ) :
    removalFactor (G.comap e.symm) (d ∘ e.symm) = removalFactor G d := by
  let H := G.comap e.symm
  have a (v) : forbDeg H (e v) = forbDeg G v := deg_equiv e G H (by simp [H]) v
  have b (v) : delta H (d ∘ e.symm) (e v) = delta G d v := by simp [delta,a]
  have c : edges H = edges G := by
    have j := e.sum_comp (forbDeg H)
    simp only [a,sum_forbDeg] at j
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) j.symm
  have m : removalExponent H = removalExponent G := by
    rw [removalExponent,removalExponent,c,← Fintype.card_congr e,← e.sum_comp
      (fun v => ((forbDeg H v).choose 2:ℝ)),triangle_equiv]
    simp only [a]
  change removalFactor H _ = _
  rw [removalFactor,removalFactor,m,← e.prod_comp
    (fun v => ((delta H (d ∘ e.symm) v).factorial:ℝ) / ((d ∘ e.symm) v).factorial),
    ← e.sum_comp (delta H (d ∘ e.symm)),← e.sum_comp (d ∘ e.symm)]
  simp only [b,Function.comp_apply,Equiv.symm_apply_apply]

theorem RemovalInput.transfer (R : RemovalInput) : ∀ (κ c C : ℝ), 0 < κ → κ < 1/100 → 0 < c → 0 ≤ C →
    ∀ (A : ℕ) (ω : ℕ → ℝ), Tendsto ω atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V], N₀ ≤ (Fintype.card V) → ∀ k : ℕ, Reserve.Scale κ c (Fintype.card V) k →
    ∀ (G : SimpleGraph V) (d : V → ℕ),
      (∀ v, k-2 ≤ d v ∧ d v ≤ k) → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 →
      (∀ v, delta G d v % 2 = ((Fintype.card V)-1)%2) → 6 ∣ (Fintype.card V)*((Fintype.card V)-1) - ∑ v, delta G d v →
      ((DeltaPlus G:ℝ)^3 ≤ k / ω (Fintype.card V) ∨
        ((DeltaPlus G:ℝ)^2 ≤ k / ω (Fintype.card V) ∧ ∀ u v, (forbDeg G u:ℝ) - forbDeg G v ≤ C)) →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty ∧
      ∃ θ : ℝ, |θ| ≤ ε ∧ ((Omega G d).card:ℝ) =
        (1+θ) * (Omega ⊥ (delta G d)).card * removalFactor G d := by
  intro κ c C hk hu hc hC A ω hw ε he
  obtain ⟨m,r⟩ := R.bound κ c C hk hu hc hC A ω hw ε he
  refine ⟨m,?_⟩
  intro V _ _ hn k s G d hd hf hp h6 hg
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  have a (v) : forbDeg H (e v) = forbDeg G v := deg_equiv e G H (by simp [H]) v
  have b : delta H (d ∘ e.symm) = delta G d ∘ e.symm := by
    ext v
    obtain ⟨v,rfl⟩ := e.surjective v
    simp [delta,a]
  have t : (univ.filter fun v => (d ∘ e.symm) v ≠ k).card = (univ.filter fun v => d v ≠ k).card :=
    card_equiv e.symm fun _ => by simp
  have u : maxForbDeg H ≤ maxForbDeg G := by
    apply maxForbDeg_le_iff.mpr
    intro v
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [a]
    exact forbDeg_le_max _ _
  have z : (DeltaPlus H:ℝ) ≤ DeltaPlus G := Nat.cast_le.mpr (max_le_max u le_rfl)
  have y : (Omega H (d ∘ e.symm)).card = (Omega G d).card := omega_equiv e G d
  have w : removalFactor H (d ∘ e.symm) = removalFactor G d := factor_equiv e G d
  have h := r _ hn k s H (d ∘ e.symm) (fun v => hd (e.symm v)) (t.le.trans hf)
    (by rw [b];exact fun v => hp (e.symm v)) (by rw [b]; simpa only [Function.comp_apply,e.symm.sum_comp (delta G d)] using h6)
    (by
      rcases hg with p|⟨p,q⟩
      · exact .inl ((pow_le_pow_left₀ (by positivity) z _).trans p)
      refine .inr ⟨(pow_le_pow_left₀ (by positivity) z _).trans p,?_⟩
      intro i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [a,a];exact q i j)
  simp only [← card_pos,y,w,b,← empty_relabel _ e] at h ⊢
  exact h

#print axioms RemovalInput.transfer

end TdHost.Evaluation
end
end
