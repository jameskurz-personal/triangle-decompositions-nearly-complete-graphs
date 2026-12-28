module

public import TdHost.LocalLaw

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

def delta (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) (v : Fin N) := d v + forbDeg G v
def M (G : SimpleGraph (Fin N)) := (edges G).card
def wedges (G : SimpleGraph (Fin N)) := ∑ v, ((forbDeg G v).choose 2 : ℝ)
def main (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) :=
  (∏ v, ((delta G d v).factorial : ℝ) / (d v).factorial) *
  ((∑ v, d v).doubleFactorial / ((∑ v, delta G d v).doubleFactorial : ℝ))
def exponent (G : SimpleGraph (Fin N)) :=
  (1/(N:ℝ)) * ((M G:ℝ) + wedges G - (M G:ℝ)^2/N - t3 G)
def factor (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) := main G d * Real.exp (exponent G)

lemma total (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) :
    ∑ v, delta G d v = (∑ v, d v) + 2*M G := by
  simp only [delta,sum_add_distrib,sum_forbDeg]; rfl

lemma mean (G : SimpleGraph (Fin N)) :
    meanForbDeg G = 2*(M G:ℝ)/N := by
  rw [meanForbDeg,Fintype.card_fin,← Nat.cast_sum,sum_forbDeg,Nat.cast_mul,Nat.cast_ofNat]
  rfl

lemma edge_add (G : SimpleGraph (Fin N)) (h : i ≠ j) :
    edges (G ⊔ one i j) = insert s(i,j) (edges G) := by
  ext e
  induction e with | _ u v =>
    simp only [LocalLaw.mem_edges,SimpleGraph.sup_adj,one_adj h,mem_insert,or_comm]

lemma count_add (h : i ≠ j) (e : ¬ G.Adj i j) : M (G ⊔ one i j) = M G + 1 := by
  rw [M,M,edge_add G h,card_insert_of_notMem (mt LocalLaw.mem_edges.mp e)]

lemma tri_add (h : i ≠ j) (e : ¬ G.Adj i j) :
    t3 (G ⊔ one i j) = t3 G + common G i j := by
  rw [← LocalLaw.tri_eq,← LocalLaw.tri_eq,edge_add G h,
    StsV4.Pinning.tri_insert h (mt LocalLaw.mem_edges.mp e)]
  rfl

lemma deg_add (h : i ≠ j) (e : ¬ G.Adj i j) (v : Fin N) :
    forbDeg (G ⊔ one i j) v = bump (forbDeg G) i j v := by
  change (nbh (G ⊔ one i j) v).card = (nbh G v).card + if v = i ∨ v = j then 1 else 0
  by_cases a : v = i
  · subst v
    rw [show nbh (G ⊔ one i j) i = insert j (nbh G i) by
      ext u; simp [one_adj h,or_comm,h],card_insert_of_notMem (mt mem_nbh.mp e)]
    simp
  by_cases b : v = j
  · subst v
    rw [show nbh (G ⊔ one i j) j = insert i (nbh G j) by
      ext u; simp [one_adj h,or_comm,a],card_insert_of_notMem
        (mt mem_nbh.mp (fun t => e t.symm))]
    simp
  rw [show nbh (G ⊔ one i j) v = nbh G v by ext u; simp [one_adj h,a,b]]
  simp [a,b]

lemma preserve (h : i ≠ j) (e : ¬ G.Adj i j) :
    delta (G ⊔ one i j) d = delta G (bump d i j) := by
  funext v
  rw [delta,delta,deg_add h e,bump,bump]; omega

lemma sum_bump (d : Fin N → ℕ) (h : i ≠ j) :
    ∑ v, bump d i j v = (∑ v, d v) + 2 := by
  have e : ∀ v, bump d i j v = d v + (if v = i then 1 else 0) + if v = j then 1 else 0 := by
    intro v; unfold bump; split_ifs <;> grind
  simp [e,sum_add_distrib,add_assoc]

lemma wedge_add (h : i ≠ j) (e : ¬ G.Adj i j) :
    wedges (G ⊔ one i j) = wedges G + forbDeg G i + forbDeg G j := by
  have t : ∀ v, ((forbDeg (G ⊔ one i j) v).choose 2 : ℝ) =
      ((forbDeg G v).choose 2 : ℝ) + (if v = i then (forbDeg G i:ℝ) else 0) +
        if v = j then (forbDeg G j:ℝ) else 0 := by
    intro v
    rw [deg_add h e,bump]
    by_cases a : v = i
    · subst v; simp [Nat.choose_succ_succ,h]; ring
    by_cases b : v = j
    · subst v; simp [Nat.choose_succ_succ,a]; ring
    simp [a,b]
  simp [wedges,t,sum_add_distrib]

structure Step (N : ℕ) where
  G : SimpleGraph (Fin N)
  d : Fin N → ℕ
  i : Fin N
  j : Fin N

def Step.lead (s : Step N) := (s.d s.i : ℝ)*s.d s.j / degSum s.d
def Step.coeff (s : Step N) := pairCoeff s.G s.i s.j
def Step.prob (a : ℝ) (s : Step N) := freeProb a s.G s.d s.i s.j

/-- Each entry records the graph and degrees immediately after removal. -/
inductive Run : SimpleGraph (Fin N) → (Fin N → ℕ) → List (Step N) → Prop
  | nil (d : Fin N → ℕ) : Run ⊥ d []
  | cons {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N} {l : List (Step N)} (ne : i ≠ j) (fresh : ¬ G.Adj i j) (tail : Run G (bump d i j) l) :
      Run (G ⊔ one i j) d (⟨G,bump d i j,i,j⟩ :: l)

variable {l : List (Step N)}

lemma zeroM : M (⊥ : SimpleGraph (Fin N)) = 0 := by simp [M,LocalLaw.edges]
lemma zeroT : t3 (⊥ : SimpleGraph (Fin N)) = 0 := by
  rw [← LocalLaw.tri_eq,StsV4.Pinning.tri,card_eq_zero,filter_eq_empty_iff]
  intro T ht he
  obtain ⟨a,b,c,h,_,_,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp ht).2
  have h' := he (show s(a,b) ∈ StsV4.Local.pairsOf {a,b,c} by simp [h])
  simp at h'

theorem Run.telescope (r : Run G d l) :
    l.length = M G ∧
    (l.map fun s => common s.G s.i s.j).sum = t3 G ∧
    (l.map fun s => (forbDeg s.G s.i:ℝ) + forbDeg s.G s.j).sum = wedges G ∧
    (l.map fun s => meanForbDeg s.G).sum = (M G:ℝ)*(M G-1)/N ∧
    (l.map Step.coeff).sum = (M G:ℝ) + wedges G - (M G:ℝ)*(M G-1)/N - t3 G := by
  induction r with
  | nil => simp [zeroM,zeroT,wedges]
  | @cons G d i j l h e _ ih =>
    obtain ⟨hl,ht,hw,hm,hc⟩ := ih
    simp only [List.length_cons,List.map_cons,List.sum_cons,hl,ht,hw,hm,hc,
      count_add h e,tri_add h e,wedge_add h e,Step.coeff,LocalLaw.pairCoeff,mean G,
      Nat.cast_add,Nat.cast_one]
    refine ⟨trivial,add_comm _ _,?_,?_,?_⟩ <;> ring


lemma main_add (h : i ≠ j) (e : ¬ G.Adj i j) :
    main (G ⊔ one i j) d = (Step.mk G (bump d i j) i j).lead * main G (bump d i j) := by
  let b := bump d i j
  have hp : (∏ v, ((b v).factorial:ℝ)) =
      (∏ v, ((d v).factorial:ℝ)) * b i * b j := by
    have E : ∀ v, ((b v).factorial:ℝ) = ((d v).factorial:ℝ) *
        (if v = i then (b i:ℝ) else 1) * if v = j then (b j:ℝ) else 1 := by
      intro v
      by_cases a : v = i
      · subst v; simp [b,bump,h,Nat.factorial_succ,mul_comm]
      by_cases c : v = j
      · subst v; simp [b,bump,a,Nat.factorial_succ,mul_comm]
      simp [b,bump,a,c]
    simp only [E,prod_mul_distrib]; simp
  have hd : ((∑ v, b v).doubleFactorial:ℝ) =
      (degSum b) * (∑ v, d v).doubleFactorial := by
    rw [degSum,← Nat.cast_sum,show ∑ v, b v = _ from sum_bump d h,Nat.doubleFactorial_add_two,Nat.cast_mul]
  have hi : (0:ℝ) < b i := by simp [b,bump]; positivity
  have hj : (0:ℝ) < b j := by simp [b,bump]; positivity
  have hs : 0 < degSum b := by
    rw [degSum,← Nat.cast_sum,show ∑ v, b v = _ from sum_bump d h]; positivity
  rw [main,main,preserve h e,Step.lead,prod_div_distrib,prod_div_distrib,hp,hd]
  unfold b at *
  field_simp

theorem Run.product (r : Run G d l) : (l.map Step.lead).prod = main G d := by
  induction r with
  | nil d =>
    have h : delta ⊥ d = d := by ext; simp [delta]
    have hn : ((∑ v, d v).doubleFactorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    rw [main,h,div_self hn,mul_one]
    symm; exact prod_eq_one fun v _ => div_self (by exact_mod_cast Nat.factorial_ne_zero _)
  | cons h e _ ih => rw [List.map_cons,List.prod_cons,ih,main_add h e]

end TdHost.Removal
end
end
