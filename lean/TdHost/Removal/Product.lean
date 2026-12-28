module

public import TdHost.Removal.Log
public import TdHost.Removal.Order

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

open Real (exp)
variable {a κ K D X E : ℝ} {l : List (Step N)}

def Z (a : ℝ) (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) := (Zcount a G d:ℝ)

structure Accum (a E : ℝ) (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) (l : List (Step N)) : Prop where
  pos : 0 < Zcount a G d
  all : ∀ s ∈ l, 0 < Zcount a s.G s.d
  counts : ∃ r : ℝ, |r| ≤ l.length*E ∧ Z a G d = Z a ⊥ (delta G d) *
    (l.map Step.lead).prod * exp ((l.map Step.coeff).sum/N+r)
  probs : ∃ r : ℝ, |r| ≤ l.length*E ∧ (l.map (Step.prob a)).prod =
    (l.map Step.lead).prod * exp ((l.map Step.coeff).sum/N+r)

lemma Run.accumulate (r : Run G d l) (hz : 0 < Zcount a ⊥ (delta G d))
    (step : ∀ s ∈ l, ∀ b, s.d = bump b s.i s.j → s.i ≠ s.j → ¬s.G.Adj s.i s.j →
      0 < Zcount a s.G s.d → Ratios a E s.G b s.i s.j) : Accum a E G d l := by
  induction r with
  | nil d =>
    have h : delta ⊥ d = d := by ext; simp [delta]
    rw [h] at hz
    exact ⟨hz,by simp,⟨0,by simp [h]⟩,⟨0,by simp⟩⟩
  | @cons G d i j l h e r ih =>
    rw [preserve h e] at hz
    have t := ih hz (fun s hs => step s (List.mem_cons_of_mem _ hs))
    have u := step _ List.mem_cons_self d rfl h e t.pos
    refine ⟨u.positive,?_,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact t.pos
      exact t.all s hs
    · obtain ⟨x,hx,hcx⟩ := t.counts
      obtain ⟨y,hy,hcy⟩ := u.count
      refine ⟨x+y,(abs_add_le _ _).trans ?_,?_⟩
      · rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
      · change Z a (G ⊔ one i j) d = Z a G (bump d i j) * _ * _ at hcy
        rw [hcy,hcx,preserve h e,List.map_cons,List.map_cons,List.prod_cons,List.sum_cons]
        simp only [Step.coeff,add_div,Real.exp_add]
        ring
    · obtain ⟨x,hx,hcx⟩ := t.probs
      obtain ⟨y,hy,hcy⟩ := u.prob
      refine ⟨x+y,(abs_add_le _ _).trans ?_,?_⟩
      · rw [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith
      · simp only [List.map_cons,List.prod_cons,List.sum_cons,hcx,Step.prob,hcy,Step.coeff,add_div,Real.exp_add]
        ring

theorem Accum.product (t : Accum a E G d l) :
    ∃ r : ℝ, |r| ≤ 2*l.length*E ∧ Z a G d =
      exp r * Z a ⊥ (delta G d) * (l.map (Step.prob a)).prod := by
  obtain ⟨x,hx,hcx⟩ := t.counts
  obtain ⟨y,hy,hcy⟩ := t.probs
  refine ⟨x-y,(abs_sub _ _).trans (by linarith),?_⟩
  rw [hcx,hcy,show (l.map Step.coeff).sum/N+x = (x-y)+((l.map Step.coeff).sum/N+y) by ring,
    Real.exp_add]
  ring

lemma card_edges (G : SimpleGraph (Fin N)) : 2*M G ≤ N*DeltaPlus G := by
  have h := sum_le_sum (s := univ) (fun v _ => (forbDeg_le_max G v).trans (maxForbDeg_le_DeltaPlus G))
  rw [sum_forbDeg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h

def loss (κ K D X n : ℝ) := (budget κ + 1)*cost K D X n

theorem Accum.formula (r : Run G d l) (s : ScaleAt N κ a K (DeltaPlus G) X)
    (t : Accum a (radius κ K (DeltaPlus G) X N) G d l) :
    ∃ z : ℝ, |z| ≤ loss κ K (DeltaPlus G) X N ∧
      Z a G d = exp z * Z a ⊥ (delta G d) * factor G d := by
  obtain ⟨x,hx,hcx⟩ := t.counts
  obtain ⟨hl,_,_,_,hc⟩ := r.telescope
  rw [hl] at hx
  rw [r.product,hc] at hcx
  have hm : (M G:ℝ) ≤ N*(DeltaPlus G:ℝ) := by exact_mod_cast (by have := card_edges G; omega : M G ≤ N*DeltaPlus G)
  have hn := s.pos
  have he := s.err_bounds.1.trans s.err_bounds.2.1
  have h0 := (sq_nonneg _).trans he
  have hb := zero_le_one.trans (budget_ge κ)
  refine ⟨x+(M G:ℝ)/N^2,(abs_add_le _ _).trans ?_,?_⟩
  · rw [abs_of_nonneg (by positivity : 0 ≤ (M G:ℝ)/N^2),loss,← cost_eq hn]
    have u := mul_le_mul_of_nonneg_right hm (mul_nonneg hb h0)
    have v := mul_le_mul hm he (sq_nonneg _) (by positivity)
    unfold radius at hx
    rw [show (M G:ℝ)/N^2 = M G * (1/(N:ℝ))^2 by ring]
    linarith
  · rw [hcx,factor,show ((M G:ℝ)+wedges G-M G*(M G-1)/N-t3 G)/N+x =
        (x+(M G:ℝ)/N^2) + exponent G by unfold exponent; ring,Real.exp_add]
    ring

theorem run_bound (hk : 0 < κ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {l : List (Step N)} {K X : ℝ},
      n ≤ N → ScaleAt N κ a K (DeltaPlus G) X → Run G d l → (∀ s ∈ l, Box K X s.d) →
      0 < Zcount a ⊥ (delta G d) → Accum a (radius κ K (DeltaPlus G) X N) G d l := by
  obtain ⟨n,H⟩ := one_log hk ha
  refine ⟨n,?_⟩
  intro N G d l K X hn s r boxes hz
  apply r.accumulate hz
  intro t ht b he ne e hz'
  have g := (r.all (Stage.mk le_rfl rfl) t ht).max.trans (maxForbDeg_le_DeltaPlus G)
  have box := boxes t ht
  rw [he] at box hz'
  exact H hn s (Nat.cast_le.mpr g) box ne e hz'

end TdHost.Removal
end
end
