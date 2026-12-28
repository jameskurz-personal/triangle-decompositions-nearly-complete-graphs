module

public import TdHost.Reserve.Weighted

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Real Return
variable {n k : ℕ} {F : SimpleGraph (Fin n)}

lemma desc_add (n k t : ℕ) :
    n.descFactorial (k+t) = n.descFactorial k * (n-k).descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,Nat.descFactorial_succ,ih,Nat.descFactorial_succ,Nat.sub_sub]
    ring

lemma return_bounds (hm : maxForbDeg F ≤ k) (hk : 1 ≤ k) (hn : 330*k^3 ≤ n) :
    let f := ((n-k).descFactorial (2*k):ℝ)*(k.factorial:ℝ)^(2*k)
    (1-660*(k:ℝ)^4/n)*(small F k*f) ≤ large F k ∧ large F k ≤ small F k*f := by
  dsimp only
  rw [large,reindex F k (Return.weight F k),small,sum_mul]
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro u _
    have h := mul_le_mul_of_nonneg_left (step4 (ordered u) hm hk hn).1 (wp F k u.1).le
    convert h using 1
    ring
  apply sum_le_sum
  intro u _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (step4 (ordered u) hm hk hn).2 (wp F k u.1).le

lemma compare_aux {a b x y s t f d r : ℝ} (hf : 0 < f) (hd : 0 < d) (hr : 0 ≤ r)
    (p : exp (-a)*s ≤ x ∧ x ≤ exp a*s) (q : exp (-a)*t ≤ f*y ∧ f*y ≤ exp a*t)
    (u : r*(s*(d*f)) ≤ t ∧ t ≤ s*(d*f)) (hb : b = exp (-a)) :
    b*b*r*(d*x) ≤ y ∧ y ≤ exp a*exp a*(d*x) := by
  subst b
  have h : 0 < exp (-a) := exp_pos _
  have h' : 0 < exp a := exp_pos _
  have e : exp (-a)*exp a = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  constructor
  · apply le_of_mul_le_mul_left _ hf
    refine le_trans ?_ q.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u.1 h.le)
    calc
      _ ≤ f*(exp (-a)*exp (-a)*r*(d*(exp a*s))) := by gcongr; exact p.2
      _ = _ := by linear_combination f * exp (-a) * r * d * s * e
  apply le_of_mul_le_mul_left _ hf
  refine q.2.trans ((mul_le_mul_of_nonneg_left u.2 h'.le).trans ?_)
  calc
    _ = f*(exp a*exp a*(d*(exp (-a)*s))) := by linear_combination -f * exp a * d * s * e
    _ ≤ _ := by gcongr; exact p.1

def scaled (F : SimpleGraph (Fin n)) (k : ℕ) :=
  (n.descFactorial k:ℝ)*PalomarTdHost.tdCount (PalomarTdHost.forbComplement F)

lemma compare (hd : PalomarTdHost.IsDivisible F) (hm : maxForbDeg F ≤ k) (hk : 152 ≤ k)
    (hn : k^100 ≤ n-3*k) (hl : 330*k^3 ≤ n) (hr : 0 ≤ 1-660*(k:ℝ)^4/n)
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1)
    (h : |(∑ x : Pattern F (3*k), largeTerm x) - ∑ x : Pattern F (3*k), averagedTerm x| ≤
      ε*(∑ x : Pattern F (3*k), averagedTerm x)) :
    (1-ε)*exp (-err k)*exp (-err k)*(1-660*(k:ℝ)^4/n)*reserveSum F k ≤ scaled F k ∧
    (1-495*(k:ℝ)^4/n)*scaled F k ≤ (1+ε)*exp (err k)*exp (err k)*reserveSum F k := by
  have j : k ≤ k^3 := Nat.le_self_pow (by decide) _
  have d : 0 < ((n-k).descFactorial (2*k):ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 2*k ≤ n-k)
  obtain ⟨a,b⟩ := compare_aux (by positivity) d hr (small_bounds hd hm hk hn)
    (large_bounds hd hm hk hn) (return_bounds hm (by omega) hl) rfl
  have eq : sampledTD F k = ((n-k).descFactorial (2*k):ℝ)*scaled F k := by
    rw [sampledTD,scaled,show 3*k = k+2*k by omega,desc_add,Nat.cast_mul]
    ring
  obtain ⟨p,q⟩ := step1 hm (by omega) (by omega)
  rw [eq] at p q
  obtain ⟨l,u⟩ := abs_le.mp h
  constructor
  · apply le_of_mul_le_mul_left _ d
    apply le_trans _ q
    linarith only [l,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ d
  linarith only [p,u,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+ε)]

#print axioms compare

end TdHost.Reserve
end
end
