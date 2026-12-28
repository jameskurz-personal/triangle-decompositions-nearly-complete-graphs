module

public import TdHost.Reserve.Fibres

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Gap Prob.Finite

def Scale (κ c : ℝ) (N k : ℕ) : Prop :=
  (N:ℝ)^κ / c ≤ k ∧ (k:ℝ) ≤ c * (N:ℝ)^κ

/-- Corollary 7.6. The four vertices need only have the specified two edges
and two nonedges. The input does not include any moment assertion. -/
structure AllTestsSwitchInput : Prop where
  bound : ∀ (κ c : ℝ), 0 < κ → κ < 1/100 → 0 < c → ∀ A : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (k : ℕ),
      N₀ ≤ Fintype.card V → Scale κ c (Fintype.card V) k →
      ∀ (H H' : SimpleGraph V) (d : V → ℕ) (X : Finset V),
      maxForbDeg H ≤ A*k → maxForbDeg H' ≤ A*k →
      (∀ v, k ≤ d v + A ∧ d v ≤ k + A) → X.card ≤ A*k^2 →
      (∀ u ∉ X, ∀ v ∉ X, d u = d v) →
      ∀ a b c e : V, H.Adj a b → H.Adj c e → a ≠ c → a ≠ e → b ≠ c → b ≠ e →
      ¬H.Adj a c → ¬H.Adj b e → H' = repl H a b c e →
      |((Omega H' d).card:ℝ) - (Omega H d).card| ≤
        C * ((k:ℝ)/Fintype.card V) * ((Omega H d).card + ((Omega H' d).card:ℝ))

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d : Fin 3 → V → ℕ} {i j l : Fin 3} {k : ℕ}

omit [DecidableEq V] in
lemma union_bound (g : maxForbDeg G ≤ k) (hd : ∀ r v, d r v ≤ k)
    (p : Q G d i j) : maxForbDeg (uni G p.val) ≤ 12*k := by
  apply maxForbDeg_le_iff.mpr
  intro v
  have e : Host.nbh (uni G p.val) v = Host.nbh G v ∪
      Host.nbh (p.val false) v ∪ Host.nbh (p.val true) v := by
    ext w
    simp only [mem_union,Host.mem_nbh,uni,Bool.exists_bool]
    tauto
  change (Host.nbh _ _).card ≤ _
  rw [e]
  have a : (Host.nbh G v).card ≤ k := maxForbDeg_le_iff.mp g v
  have b (u : Bool) : (Host.nbh (p.val u) v).card ≤ k :=
    (p.property.1 u v).le.trans (hd _ _)
  exact (card_union_le ..).trans ((Nat.add_le_add (card_union_le ..) (b true)).trans
    ((Nat.add_le_add_right (Nat.add_le_add a (b false)) _).trans (by omega)))

omit [DecidableEq V] in
lemma union_switch {p : Q G d i j} {r : Bool} {a b c e : V}
    (h : Switchable G p.val r a b c e) :
    uni G (Function.update p.val r (repl (p.val r) a b c e)) =
      repl (uni G p.val) a b c e := by
  ext u v
  have no (x y : V) (hxy : (p.val r).Adj x y)
      (hf : G.Adj u v ∨ ∃ t, t ≠ r ∧ (p.val t).Adj u v) : s(u,v) ≠ s(x,y) := by
    intro eq
    have hv : (p.val r).Adj u v := by
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hxy
      exact hxy.symm
    rcases hf with hf | ⟨t,ne,ht⟩
    · exact p.property.2.2 r _ _ hv hf
    exact p.property.2.1 t r ne _ _ ht hv
  constructor
  · rintro (f | ⟨t,ht⟩)
    · exact .inl ⟨.inl f,no _ _ h.ab (.inl f),no _ _ h.cd (.inl f)⟩
    by_cases ne : t = r
    · subst t
      rw [Function.update_self] at ht
      exact ht.imp_left fun ⟨g,x,y⟩ => ⟨.inr ⟨r,g⟩,x,y⟩
    rw [Function.update_of_ne ne] at ht
    exact .inl ⟨.inr ⟨t,ht⟩,no _ _ h.ab (.inr ⟨t,ne,ht⟩),no _ _ h.cd (.inr ⟨t,ne,ht⟩)⟩
  · rintro (⟨f | ⟨t,ht⟩,x,y⟩ | z)
    · exact .inl f
    · refine .inr ⟨t,?_⟩
      by_cases ne : t = r
      · subst t; rw [Function.update_self]; exact .inl ⟨ht,x,y⟩
      rwa [Function.update_of_ne ne]
    exact .inr ⟨r,by rw [Function.update_self]; exact .inr z⟩

structure Lists (G : SimpleGraph V) (d : Fin 3 → V → ℕ) (X : Finset V) (k : ℕ) : Prop where
  fixed : maxForbDeg G ≤ k
  few : X.card ≤ 12*k^2
  bounds : ∀ r v, k - 2 ≤ d r v ∧ d r v ≤ k
  flat : ∀ r, ∀ v ∉ X, d r v = k

def weight (G : SimpleGraph V) (d : Fin 3 → V → ℕ) (i j l : Fin 3) (p : Q G d i j) :=
  W l p / uExp (W (G := G) (d := d) (i := i) (j := j) l)

/-- Apply Lemma 2.9 to an arbitrary projection, including positivity at
pairs for which no completion was initially given. -/
theorem switching (S : AllTestsSwitchInput) {κ c : ℝ} (hκ : 0 < κ) (hu : κ < 1/100) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ k₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} {d : Fin 3 → V → ℕ} {X : Finset V} {k : ℕ},
      N₀ ≤ Fintype.card V → k₀ ≤ k → k^100 ≤ Fintype.card V →
      Scale κ c (Fintype.card V) k → Lists G d X k → Nonempty (Joint G d) →
      ∀ {i j l}, Order i j l →
      (∀ p : Q G d i j, 0 < W l p) ∧
        |uExp (fun p => weight G d i j l p ^ 4) - 1| ≤ K * ((k:ℝ)^3/Fintype.card V) := by
  obtain ⟨C,hC,n₀,B⟩ := S.bound κ c hκ hu hc 12
  obtain ⟨K,k₀,hK,M⟩ := Inputs.switching_moments 2 2 1 hC
  refine ⟨K,hK,n₀,k₀,?_⟩
  intro V _ _ G d X k hn hk hN hs hd ne i j l h
  have hd' (r v) := hd.bounds r v
  have nz : ∃ p : Q G d i j, W l p ≠ 0 := by
    obtain ⟨x⟩ := ne
    refine ⟨project h x,?_⟩
    have e := toOmega h (project h x) ⟨x,rfl⟩
    unfold W
    exact_mod_cast (card_pos.mpr ⟨_,e.property⟩).ne'
  have m := M k hk (Fs := G) (d := fun b => d (pick i j b)) (by simp) hN
    (fun b v => by have := hd' (pick i j b) v; omega)
    (fun v => by simpa using maxForbDeg_le_iff.mp hd.fixed v)
    (W (G := G) (d := d) (i := i) (j := j) l) (fun _ => by unfold W; positivity) nz
  have u (p : Q G d i j) := union_bound hd.fixed (fun r v => (hd' r v).2) p
  have lip : ∀ p q : Q G d i j, Inputs.Switching G p.val q.val →
      |W l q - W l p| ≤ C * ((k:ℝ)/Fintype.card V) * (W l p + W l q) := by
    rintro p q ⟨r,a,b,z,e,sw,eq⟩
    exact B k hn hs _ _ (d l) X (u p) (u q) (fun v => by have := hd' l v; omega)
      hd.few (fun v hv w hw => (hd.flat l v hv).trans (hd.flat l w hw).symm)
      a b z e (.inr ⟨r,sw.ab⟩) (.inr ⟨r,sw.cd⟩) sw.hac sw.had sw.hbc sw.hbd sw.ac sw.bd
      (by rw [eq]; exact union_switch sw)
  exact ⟨(m lip).1,(m lip).2 4 (by simp)⟩

#print axioms switching

end TdHost.Reserve
end
end
