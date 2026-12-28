module

public import StsV4.Colour.Pairing
public import StsV4.AsymptoticLedger

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs
-/

@[expose] public section
noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace TdHost

open StsV4 StsV4.Prob.Finite StsV4.Colour StsV4.Colour.Palette StsV4.Colour.Pairing

theorem double_factorial_identity (D : ℕ) (he : Even D) :
    (D/2).factorial * 2^(D/2) * (D-1).doubleFactorial = D.factorial := by
  rw [mul_comm (D/2).factorial, ← Ledger.even_double D he]
  cases D with
  | zero => rfl
  | succ k => exact (Nat.factorial_eq_mul_doubleFactorial k).symm

theorem log_double_factorial (D : ℕ) (he : Even D) (hp : 0 < D) :
    |log D.doubleFactorial - ((D:ℝ)/2*(log D-1) + log (π*D)/2)| ≤ 1/(6*(D:ℝ)) := by
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := by omega
  rw [← two_mul, Ledger.log_even k hk]
  push_cast
  rw [show 2*(k:ℝ)/2 = k by ring, add_sub_cancel_left,abs_of_nonneg (Ledger.log_stirling k hk).1]
  convert (Ledger.log_stirling k hk).2 using 1
  ring

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def deg {n} (G : Graph n) (v : Fin n) := Nat.card (G.neighborSet v)
def Regular {n} (G : Graph n) (f : ℕ) := ∀ v, deg G v = f
abbrev Reg (n f : ℕ) := {G : Graph n // Regular G f}
def graphCount (n f : ℕ) := Nat.card (Reg n f)

namespace MW
def K (n f : ℕ) (_ : Fin n) : Finset (Fin f) := univ

/-- The full palette has exactly the product of vertices and port labels as stubs. -/
def stubEquiv (n f : ℕ) : Stub (K n f) ≃ Fin n × Fin f where
  toFun x := (x.1,x.2.val)
  invFun x := ⟨x.1,⟨x.2,mem_univ _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- By the port bijection, this counts the configurations over each graph. -/
theorem fibre_count (n f : ℕ) (G : Palette.Graph (K n f)) :
    Nat.card (Ports (K n f) G.val) = f.factorial^n := by
  rw [ports_card G]
  simp [A,K]

theorem simple_count (n f : ℕ) :
    Nat.card (Good (K n f)) = graphCount n f * f.factorial^n := by
  have e : Nat.card (Palette.Graph (K n f)) = graphCount n f :=
    Nat.card_congr ((Equiv.refl (TdHost.Graph n)).subtypeEquiv fun G => by
      simp [K,Regular,deg])
  rw [good_card,← Nat.card_eq_fintype_card,e]
  simp [A,K]

theorem all_count (n f : ℕ) (he : Even (n*f)) :
    (Nat.card (Matching (Stub (K n f))) : ℝ) = (n*f-1).doubleFactorial := by
  have e : Fintype.card (Stub (K n f)) = n*f := by simp [Stub,Fintype.card_sigma,K]
  rw [matching_count,e,Gauss.Moments.pairs,ite_eq_left he]

/-- Use the bin lemma below the palette-class interface. This allows odd
vertex counts whenever the total number of stubs is even. -/
lemma bin_bound (n f : ℕ) (he : Even (n*f)) (hs : allowance f f ≤ n*f) :
    let L := (n:ℝ)*f.choose 2
    let T := L^2 - n*(f.choose 2:ℝ)^2
    0 < P₀ (K n f) ∧
    |log (P₀ (K n f)) + L/(n*f) + T/(n*f:ℝ)^2| ≤
      L * logCost (n*f) f + T * binError f (n*f) := by
  let : LinearOrder (Stub (K n f)) :=
    LinearOrder.lift' _ (Fintype.equivFin (Stub (K n f))).injective
  let p : Stub (K n f) → Fin n := Sigma.fst
  have hn : Fintype.card (Stub (K n f)) = n*f := by simp [Stub,Fintype.card_sigma,K]
  have hd (v : Fin n) : (bin p v).card = f := by
    rw [bin_size]; simp [K]
  have hb := bin_probability (fun v => (hd v).le) (by rwa [hn]) (by rwa [hn])
  have ep : P₀ (K n f) = binProb p := by
    unfold P₀ binProb
    exact congrArg (fun a : ℕ => (a:ℝ)/Nat.card (Matching (Stub (K n f))))
      (Nat.card_congr ((Equiv.refl _).subtypeEquiv fun m => simple_iff m))
  rw [double_total,hn,← ep] at hb
  simpa [loopSum,hd] using hb

lemma allowance_le {f : ℕ} (hf : 1 ≤ f) : allowance f f ≤ 512*f^2 := by
  unfold allowance slack cost
  nlinarith

set_option maxHeartbeats 1200000 in
lemma algebra {n f p : ℝ} (hn : 1 ≤ n) (hf : 1 ≤ f)
    (h : let L := n*(f*(f-1)/2)
         let T := L^2 - n*(f*(f-1)/2)^2
         |p + L/(n*f) + T/(n*f)^2| ≤
          L*((8+2*(2+2*f+0+0+4))/(n*f)^2) +
          T*((8+32*(2+2*(f+2*f)+2*f^2+f+4+1))/(n*f)^2/(n*f))) :
    |p + (f^2-1)/4| ≤ 200*f^3/n := by
  have hn' : 0 < n := by linarith
  have hf' : 0 < f := by linarith
  dsimp only at h
  rw [show p + (f^2-1)/4 = p + n*(f*(f-1)/2)/(n*f) +
    ((n*(f*(f-1)/2))^2 - n*(f*(f-1)/2)^2)/(n*f)^2 + (f-1)^2/(4*n) by
      field_simp; ring]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (f-1)^2/(4*n))]
  apply (add_le_add_left h _).trans
  field_simp
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hf
  ring_nf
  nlinarith only [show 0 ≤ n*t by positivity,show 0 ≤ n*t^2 by positivity,
    show 0 ≤ n*t^3 by positivity,show 0 ≤ n*t^4 by positivity,
    show 0 ≤ t^2 by positivity,show 0 ≤ t^3 by positivity,show 0 ≤ t^4 by positivity,hn,ht]

end MW

def graphTerm (n f : ℕ) : ℝ :=
  (n*f).factorial / ((↑(n*f/2).factorial:ℝ) * 2^(n*f/2) * (f.factorial:ℝ)^n) *
    exp (-((f:ℝ)^2-1)/4)

theorem graphTerm_pos (n f : ℕ) : 0 < graphTerm n f := by
  unfold graphTerm
  positivity

theorem mckay_wormald_bound {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f)
    (he : Even (n*f)) (hs : 512*f ≤ n) :
    ∃ θ : ℝ, |θ| ≤ 200*(f:ℝ)^3/n ∧ (graphCount n f:ℝ) = graphTerm n f * exp θ := by
  have ha : allowance f f ≤ n*f :=
    (MW.allowance_le hf).trans (by nlinarith)
  obtain ⟨hp,hb⟩ := MW.bin_bound n f he ha
  refine ⟨log (P₀ (MW.K n f)) + ((f:ℝ)^2-1)/4,?_,?_⟩
  · apply MW.algebra (by exact_mod_cast hn) (by exact_mod_cast hf)
    unfold logCost slack cost binError allowance slack cost at hb
    rw [Nat.cast_choose_two] at hb
    push_cast at hb
    exact hb
  rw [graphTerm,mul_assoc,← exp_add,show -((f:ℝ)^2-1)/4 +
    (log (P₀ (MW.K n f)) + ((f:ℝ)^2-1)/4) = log (P₀ (MW.K n f)) by ring,
    exp_log hp,P₀,MW.simple_count,MW.all_count n f he,← double_factorial_identity (n*f) he]
  push_cast
  have hd := Nat.doubleFactorial_pos (n*f-1)
  field_simp

/-- Uniform in all admissible parameters, including bounded and odd degrees. -/
theorem mckay_wormald {ι : Type*} {l : Filter ι} {n f : ι → ℕ}
    (h : ∀ᶠ i in l, 1 ≤ n i ∧ 1 ≤ f i ∧ Even (n i*f i))
    (hs : Tendsto (fun i => (f i:ℝ)^3/n i) l (𝓝 0)) :
    Tendsto (fun i => graphCount (n i) (f i) / graphTerm (n i) (f i)) l (𝓝 1) := by
  have t : Tendsto (fun i => (200:ℝ)*(f i:ℝ)^3/n i) l (𝓝 0) := by
    simpa [← mul_div_assoc] using hs.const_mul 200
  have b : ∀ᶠ i in l, ∃ θ : ℝ, |θ| ≤ 200*(f i:ℝ)^3/n i ∧
      (graphCount (n i) (f i):ℝ) = graphTerm (n i) (f i)*exp θ := by
    filter_upwards [h,hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/512))]
      with i ⟨hn,hf,he⟩ hi
    apply mckay_wormald_bound hn hf he
    have hc : (f i:ℝ) ≤ (f i:ℝ)^3 :=
      le_self_pow₀ (by exact_mod_cast hf) (by decide)
    have hi' := (div_lt_iff₀ (by positivity : (0:ℝ) < n i)).mp hi
    exact_mod_cast (show 512*(f i:ℝ) ≤ n i by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => exp (-(200*(f i:ℝ)^3/n i))) l (𝓝 1) by simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp t.neg)
    (show Tendsto (fun i => exp (200*(f i:ℝ)^3/n i)) l (𝓝 1) by simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp t)
  all_goals
    filter_upwards [b] with i ⟨θ,ht,eq⟩
    rw [eq,mul_div_cancel_left₀ _ (graphTerm_pos ..).ne',exp_le_exp]
    first | exact (abs_le.mp ht).1 | exact (abs_le.mp ht).2

section Powers
variable {ι : Type} {l : Filter ι} {n f : ι → ℕ}

lemma power_small {a b : ℝ} (u : 3*a < b) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, (f i:ℝ) ≤ (n i:ℝ)^a) :
    Tendsto (fun i => (f i:ℝ)^3/(n i:ℝ)^b) l (𝓝 0) := by
  have t := (tendsto_rpow_neg_atTop (sub_pos.mpr u)).comp (tendsto_natCast_atTop_atTop.comp hn)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ t
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0)] with i hi ni
  change _ ≤ (n i:ℝ)^(-(b-3*a))
  rw [neg_sub,mul_comm (3:ℝ),rpow_sub (by positivity),show a*3 = a*↑(3:ℕ) by norm_num,rpow_mul_natCast (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (by positivity)

lemma cube_small {a : ℝ} (u : a < 1/3) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, (f i:ℝ) ≤ (n i:ℝ)^a) :
    Tendsto (fun i => (f i:ℝ)^3/n i) l (𝓝 0) := by
  simpa using power_small (a := a) (b := 1) (by linarith) hn h

theorem mckay_wormald_uniform {ε : ℝ} (he : 0 < ε) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, 1 ≤ f i ∧ Even (n i*f i) ∧ (f i:ℝ) ≤ (n i:ℝ)^(1/3-ε)) :
    Tendsto (fun i => graphCount (n i) (f i) / graphTerm (n i) (f i)) l (𝓝 1) := by
  apply mckay_wormald _ (cube_small (by linarith : (1:ℝ)/3-ε < 1/3) hn (h.mono fun _ r => r.2.2))
  filter_upwards [h,hn.eventually (eventually_ge_atTop 1)] with i r a
  exact ⟨a,r.1,r.2.1⟩
end Powers

#print axioms graphTerm_pos
#print axioms mckay_wormald_uniform
#print axioms double_factorial_identity
#print axioms log_double_factorial
#print axioms MW.fibre_count
#print axioms MW.simple_count
#print axioms MW.all_count
#print axioms mckay_wormald_bound
#print axioms mckay_wormald
end TdHost
end
end
