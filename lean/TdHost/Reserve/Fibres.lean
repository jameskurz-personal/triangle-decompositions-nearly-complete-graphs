module

public import TdHost.Reserve.Patterns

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
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {d : Fin 3 → V → ℕ}

structure Order (i j l : Fin 3) : Prop where
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  all : ∀ r : Fin 3, r = i ∨ r = j ∨ r = l

abbrev Joint (G : SimpleGraph V) (d : Fin 3 → V → ℕ) :=
  {x : Tuple G d × Finset (Finset V) // IsPacking x.2 ∧ leaveGraph x.2 = uni G x.1.val}

variable {i j l : Fin 3}

def pick (i j : Fin 3) (b : Bool) := if b then j else i
abbrev Q (G : SimpleGraph V) (d : Fin 3 → V → ℕ) (i j : Fin 3) :=
  Tuple G (fun b : Bool => d (pick i j b))

def project (h : Order i j l) (x : Joint G d) : Q G d i j :=
  ⟨fun b => x.val.1.val (pick i j b),fun _ => x.val.1.property.1 _,
    fun a b ne => x.val.1.property.2.1 _ _ (by
      cases a <;> cases b <;> simp_all [pick,h.ij,Ne.symm h.ij]),
    fun _ => x.val.1.property.2.2 _⟩

def W (l : Fin 3) (p : Q G d i j) : ℝ := (Omega (uni G p.val) (d l)).card

omit [DecidableEq V] in
lemma rest (h : Order i j l) (x : Joint G d) :
    freeLeave (uni G (project h x).val) x.val.2 = x.val.1.val l := by
  ext u v
  change (leaveGraph x.val.2).Adj u v ∧ ¬ (uni G (project h x).val).Adj u v ↔ _
  rw [x.property.2]
  constructor
  · rintro ⟨a | ⟨r,a⟩,b⟩
    · exact (b (.inl a)).elim
    rcases h.all r with rfl | rfl | rfl
    · exact (b (.inr ⟨false,a⟩)).elim
    · exact (b (.inr ⟨true,a⟩)).elim
    exact a
  · intro a
    refine ⟨.inr ⟨l,a⟩,?_⟩
    rintro (b | ⟨b,c⟩)
    · exact x.val.1.property.2.2 l u v a b
    apply x.val.1.property.2.1 l (pick i j b) _ u v a c
    cases b
    · exact h.il.symm
    · exact h.jl.symm

def toOmega (h : Order i j l) (p : Q G d i j) (x : {x : Joint G d // project h x = p}) :
    ↥(Omega (uni G p.val) (d l)) := by
  refine ⟨x.val.val.2,Local.mem_host.mpr ⟨x.val.property.1,?_,?_⟩⟩
  · rw [← congrArg Subtype.val x.property,x.val.property.2]
    rintro _ _ (a | ⟨b,a⟩)
    · exact .inl a
    exact .inr ⟨pick i j b,a⟩
  · intro v
    change forbDeg (freeLeave _ _) v = _
    rw [← congrArg Subtype.val x.property,rest h]
    exact x.val.val.1.property.1 _ _

lemma fibre_bijective (h : Order i j l) (p : Q G d i j) :
    Function.Bijective (toOmega h p) := by
  constructor
  · intro x y e
    have ep : x.val.val.2 = y.val.val.2 := congrArg Subtype.val e
    have eq := congrArg Subtype.val (x.property.trans y.property.symm)
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (funext fun r => ?_)) ep
    rcases h.all r with rfl | rfl | rfl
    · exact congrFun eq false
    · exact congrFun eq true
    rw [← rest h,← rest h,x.property,y.property,ep]
  · rintro ⟨P,hP⟩
    obtain ⟨a,b,c⟩ := Local.mem_host.mp hP
    let A := freeLeave (uni G p.val) P
    let T := fun r : Fin 3 => if r = l then A else if r = i then p.val false else p.val true
    have atL : T l = A := by simp [T]
    have atB (u : Bool) : T (pick i j u) = p.val u := by
      cases u <;> simp [T,pick,h.il,h.jl,h.ij.symm]
    have casesT (r) : r = l ∨ ∃ u, r = pick i j u := by
      rcases h.all r with rfl | rfl | rfl
      · exact .inr ⟨false,rfl⟩
      · exact .inr ⟨true,rfl⟩
      exact .inl rfl
    have ht : IsTuple G d T := by
      refine ⟨fun r => ?_,fun r s ne => ?_,fun r => ?_⟩
      · rcases casesT r with rfl | ⟨u,rfl⟩
        · rw [atL]; exact c
        rw [atB]; exact p.property.1 _
      · rcases casesT r with rfl | ⟨u,rfl⟩ <;> rcases casesT s with rfl | ⟨v,rfl⟩
        · exact (ne rfl).elim
        · rw [atL,atB]; exact fun _ _ f g => f.2 (.inr ⟨v,g⟩)
        · rw [atL,atB]; exact fun _ _ f g => g.2 (.inr ⟨u,f⟩)
        rw [atB,atB]
        exact p.property.2.1 _ _ (fun e => ne (congrArg _ e))
      · rcases casesT r with rfl | ⟨u,rfl⟩
        · rw [atL]; exact fun _ _ f g => f.2 (.inl g)
        rw [atB]; exact p.property.2.2 _
    have eq : leaveGraph P = uni G T := by
      ext v w
      constructor
      · intro e
        by_cases g : (uni G p.val).Adj v w
        · rcases g with g | ⟨u,g⟩
          · exact .inl g
          exact .inr ⟨pick i j u,by rwa [atB]⟩
        exact .inr ⟨l,by rw [atL]; exact ⟨e,g⟩⟩
      · rintro (g | ⟨r,g⟩)
        · exact b (.inl g)
        rcases casesT r with rfl | ⟨u,rfl⟩
        · rw [atL] at g; exact g.1
        rw [atB] at g
        exact b (.inr ⟨u,g⟩)
    exact ⟨⟨⟨(⟨T,ht⟩,P),a,eq⟩,Subtype.ext (funext atB)⟩,rfl⟩

theorem fibre_sum (h : Order i j l) (φ : Q G d i j → ℝ) :
    ∑ x : Joint G d, φ (project h x) = ∑ p, W l p * φ p := by
  rw [← Fintype.sum_fiberwise (project h) (fun x => φ (project h x))]
  apply sum_congr rfl
  intro p _
  rw [sum_congr rfl (g := fun _ => φ p) (fun x _ => congrArg φ x.property),
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr
      (Equiv.ofBijective _ (fibre_bijective h p)),Fintype.card_coe]
  rfl

theorem mass [Nonempty (Joint G d)] (h : Order i j l) :
    (Fintype.card (Joint G d) : ℝ) = Fintype.card (Q G d i j) *
      uExp (W (G := G) (d := d) (i := i) (j := j) l) := by
  have : Nonempty (Q G d i j) := Nonempty.map (project h) inferInstance
  have e := fibre_sum (G := G) (d := d) h (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  rw [e,uExp,mul_div_cancel₀ _ (by positivity : (Fintype.card (Q G d i j):ℝ) ≠ 0)]

theorem density [Nonempty (Joint G d)] (h : Order i j l) (φ : Q G d i j → ℝ) :
    uExp (fun x : Joint G d => φ (project h x)) =
      uExp (fun p : Q G d i j => W l p / uExp (W (G := G) (d := d) (i := i) (j := j) l) * φ p) := by
  unfold uExp
  rw [fibre_sum,mass h,uExp]
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  ring

#print axioms fibre_sum
#print axioms density

end TdHost.Reserve
end
end
