module

public import TdHost.Reserve.Switch

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Prob.Finite Three.Reduction Colour.Disjoint Real
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {d : Fin 3 → V → ℕ} {i j l : Fin 3} {k : ℕ} {X : Finset V}

def tupleEquiv (G : SimpleGraph V) (d : Fin 3 → V → ℕ) (i j : Fin 3) :
    Q G d i j ≃ Tuples (fun b => d (pick i j b)) G where
  toFun p := ⟨fun b => ⟨p.val b,p.property.1 b,by simp⟩,
    fun b _ => p.property.2.2 b,fun a _ b _ => p.property.2.1 a b⟩
  invFun t := ⟨fun b => (t.val b).val,fun b => (t.val b).property.1,
    fun a b => t.property.2 a (mem_univ _) b (mem_univ _),fun b => t.property.1 b (mem_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Pal (V : Type) (k : ℕ) := Fin 3 → V → Finset (Fin k)

def degrees (P : Pal V k) (r : Fin 3) (v : V) := (P r v).card

structure System (G : SimpleGraph V) (P : Pal V k) (X : Finset V) : Prop extends
    Lists G (degrees P) X k where
  adm : ∀ r, Palettes.Admissible (P r) 12
  exc : ∀ r, Colour.Palette.exceptional (P r) ⊆ X

variable {P : Pal V k}

def coord (P : Pal V k) (r : Fin 3) (T : SimpleGraph V) :=
  (Colour.Palette.col (P r) T:ℝ) / Colour.Palette.meanCol (P r)

def f (P : Pal V k) (r : Fin 3) (x : Joint G (degrees P)) :=
  coord P r (x.val.1.val r)

def y (P : Pal V k) (p : Q G (degrees P) i j) :=
  coord P i (p.val false) * coord P j (p.val true)

omit [DecidableEq V] in
theorem pair_moments [Nonempty (Joint G (degrees P))] (s : System G P X)
    (hk : 152 ≤ k) (hn : k^100 ≤ Fintype.card V) (h : Order i j l) :
    TupleMoments (fun p : Q G (degrees P) i j => y P p) (36*√(1/(k:ℝ))) := by
  let e := tupleEquiv G (degrees P) i j
  let a := fun b => degrees P (pick i j b)
  have sys : Palettes.TupleSystem a G X k 12 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Joint G (degrees P)))
    refine ⟨by simp,s.few,fun v => ?_,fun b => ⟨((e (project h x)).val b)⟩,fun b v => ?_,
      fun b u hu v hv => (s.flat _ u hu).trans (s.flat _ v hv).symm⟩
    · rw [SimpleGraph.card_neighborFinset_eq_degree,← forbDeg_eq_degree]
      have := maxForbDeg_le_iff.mp s.fixed v
      omega
    · have bnd : k-2 ≤ a b v ∧ a b v ≤ k := s.bounds _ _
      have lo : (k:ℝ) ≤ a b v + 2 := by exact_mod_cast (by omega : k ≤ a b v + 2)
      have hi : (a b v:ℝ) ≤ k := by exact_mod_cast bnd.2
      norm_num [abs_le]; constructor <;> linarith
  have pa (b) : Palettes.PaletteAt a X 12 b (P (pick i j b)) :=
    ⟨s.adm _,fun _ => rfl,s.exc _⟩
  obtain ⟨a₁,a₂⟩ := Palettes.tuple_moments sys hk (by omega) hn (pa false) (pa true) (by decide)
  rw [← avg_equiv e] at a₁ a₂
  exact ⟨a₁,by simp only [y,mul_pow]; exact a₂⟩

omit [DecidableEq V] in
lemma coord_nonneg (P : Pal V k) (r : Fin 3) (T : SimpleGraph V) : 0 ≤ coord P r T := by
  unfold coord Colour.Palette.meanCol uExp
  positivity

variable {t : ℝ}

theorem pair_transfer [Nonempty (Joint G (degrees P))] (s : System G P X)
    (hk : 152 ≤ k) (hn : k^100 ≤ Fintype.card V) (h : Order i j l)
    (ht : 0 < t) (hu : t ≤ 1) (he : 36*√(1/(k:ℝ)) ≤ t^2)
    (hw : uExp (fun p => weight G (degrees P) i j l p ^ 4) ≤ 1+t^2) :
    let a := fun x : Joint G (degrees P) => f P i x * f P j x
    uExp (fun x => |a x - 1|) ≤ 3*t ∧
    uExp (fun x => power (a x)) ≤ 1+t^2 ∧ |uExp a - 1| ≤ 3*t := by
  let g := weight G (degrees P) i j l
  let z := fun p : Q G (degrees P) i j => y P p
  have : Nonempty (Q G (degrees P) i j) := Nonempty.map (project h) inferInstance
  have e (φ : ℝ → ℝ) :
      uExp (fun x : Joint G (degrees P) => φ (f P i x * f P j x)) =
        uExp (fun p => g p * φ (z p)) := density h (fun p => φ (z p))
  have m := pair_moments s hk hn h
  have hy : TupleMoments z (t^2) := ⟨m.first.trans he,m.second.trans he⟩
  have hy0 (p) : 0 ≤ z p := mul_nonneg (coord_nonneg ..) (coord_nonneg ..)
  have hg : uExp g = 1 := by simpa only [mul_one,constant] using (e (fun _ => 1)).symm
  have hg0 (p) : 0 ≤ g p := by unfold g weight W uExp; positivity
  refine ⟨(e (fun a => |a-1|)).le.trans (pair_loss ht hu hw hy),?_,?_⟩
  · rw [e power]
    have a := mono fun p => young (g p) (hy0 p)
    rw [avg_add,avg_mul,avg_mul] at a
    change uExp (fun p => g p ^ 4) ≤ _ at hw
    linarith only [a,hw,(abs_le.mp hy.second).2]
  · exact (congrArg (fun w => |w-1|) (e id)).le.trans (pair_weight ht hu hg0 hg hw hy)

theorem first : Order 0 1 2 := ⟨by decide,by decide,by decide,by decide⟩
theorem second : Order 1 2 0 := ⟨by decide,by decide,by decide,by decide⟩
theorem third : Order 2 0 1 := ⟨by decide,by decide,by decide,by decide⟩

/-- The two bounds in Steps 2 and 3. There are three separate fourth moments. -/
theorem holder [Nonempty (Joint G (degrees P))] (s : System G P X)
    (hk : 152 ≤ k) (hn : k^100 ≤ Fintype.card V)
    (ht : 0 < t) (hu : t ≤ 1) (he : 36*√(1/(k:ℝ)) ≤ t^2)
    (hw : ∀ i j l, Order i j l → uExp (fun p => weight G (degrees P) i j l p ^ 4) ≤ 1+t^2) :
    |uExp (fun x : Joint G (degrees P) => f P 0 x * f P 1 x * f P 2 x) - 1| ≤ 9*t ∧
    |uExp (fun x : Joint G (degrees P) => f P 0 x * f P 1 x) - 1| ≤ 3*t := by
  have e {i j l} (h : Order i j l) := pair_transfer s hk hn h ht hu he (hw _ _ _ h)
  obtain ⟨a,b,c⟩ := e first
  obtain ⟨d₁,d₂,_⟩ := e second
  obtain ⟨e₁,e₂,_⟩ := e third
  have h (x : Joint G (degrees P)) (i) : 0 ≤ f P i x := coord_nonneg ..
  have lo := mono fun x => lower (h x 0) (h x 1) (h x 2)
  have hi := mono fun x => amgm (h x 0) (h x 1) (h x 2)
  rw [avg_sub,constant,avg_add,avg_add] at lo
  rw [avg_mul,avg_add,avg_add] at hi
  exact ⟨abs_le.mpr ⟨by linarith only [lo,a,d₁,e₁],
    by nlinarith only [hi,b,d₂,e₂,ht,hu]⟩,c⟩

#print axioms holder

end TdHost.Reserve
end
end
