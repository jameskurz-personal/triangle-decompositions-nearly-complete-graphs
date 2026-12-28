module

public import TdHost.Evaluation.Correction
public import TdHost.Evaluation.Support

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Evaluation
open Finset StsV4
open scoped Classical


open Real Filter Topology Colour.Palette Reserve

namespace Data
variable (x : Data)

open Ledger

lemma Nle : (x.N:ℝ) ≤ x.n := by linarith [x.nR,x.kpos]
lemma m_bound : 2*(x.m:ℝ) ≤ x.n*(x.k:ℝ) := x.mle.trans (by gcongr;exact x.Δle)
lemma mj : (x.m:ℝ) ≤ (x.n:ℝ)^2 := by
  nlinarith [x.m_bound,x.nR,x.kpos,x.Npos]
lemma Bpos : 0 ≤ x.B := by unfold B;positivity
lemma Epos : 0 ≤ x.E := by unfold E;positivity

def W := (x.n:ℝ)*((x.n:ℝ)-1)/6 - x.m/3
def y := (x.k:ℝ)/x.n

lemma lambda_eq :
    lambdaError x.n x.k x.m = x.W*remLog x.y (-1) 0 +
      (x.k:ℝ)^2/(12*x.n) + x.m*(x.k:ℝ)^2/(6*x.n^2) := by
  have b : 0 < (x.n:ℝ)-x.k := by linarith [x.nR,x.Npos]
  have a : 1+x.y*(-1)+x.y^2*0 = ((x.n:ℝ)-x.k)/x.n := by
    rw [sub_div,div_self x.npos.ne',y];ring
  rw [lambdaError,remLog,a,log_div b.ne' x.npos.ne',quad,W,y]
  have := x.npos
  field_simp
  ring

lemma residual_bound : |lambdaError x.n x.k x.m - x.W*remLog x.y (-1) 0| ≤ 2*x.B := by
  rw [x.lambda_eq,show ∀ u v w : ℝ, u+v+w-u = v+w by intros; ring,abs_of_nonneg (by positivity),two_mul]
  apply add_le_add
  · exact div_le_div₀ (by positivity) x.k2 x.Npos (by linarith [x.Nle,x.npos])
  calc
    _ ≤ (x.n*(x.k:ℝ))*(x.k:ℝ)^2/(6*x.n^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith [x.m_bound,show 0 ≤ (x.m:ℝ) by positivity]) (by positivity)
    _ = (x.k:ℝ)^3/(6*x.n) := by have := x.npos; field_simp
    _ ≤ x.B := div_le_div₀ (by positivity) x.k3 x.Npos (by linarith [x.Nle,x.npos])

lemma pref_small : |((x.D₀:ℝ)/x.D₁)-1| ≤ 2*x.E := by
  have a : (x.D₁:ℝ) ≥ x.N*((x.k:ℝ)/2) := by
    rw [← x.balance];exact mul_le_mul_of_nonneg_left x.hlow x.Npos.le
  have p : 0 < (x.D₁:ℝ) := lt_of_lt_of_le (by have := x.kpos;have := x.Npos;positivity) a
  have j : 2*(x.M:ℝ) ≤ x.N*x.Δ := by
    have b := sum_le_sum (s := univ) fun v _ => x.Gbound v
    rw [sum_const,card_univ,smul_eq_mul,sum_forbDeg] at b
    exact_mod_cast b
  rw [div_sub_one p.ne',abs_div,abs_of_pos p]
  have e : (x.D₀:ℝ)-x.D₁ = -(2*(x.M:ℝ)) := by rw [x.total];push_cast;ring
  rw [e,abs_neg,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (x.N:ℝ)*x.Δ/(x.N*((x.k:ℝ)/2)) := div_le_div₀ (by positivity) j
      (by have := x.Npos;have := x.kpos; positivity) a
    _ = 2*((x.Δ:ℝ)/x.k) := by have := x.Npos;have := x.kpos; field_simp
    _ ≤ _ := by
      have t : (1:ℝ) ≤ x.Δ := by exact_mod_cast one_le_DeltaPlus x.F
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith) x.kpos.le) (by norm_num)

variable {l : Filter Data}

lemma to_zero {f g : Data → ℝ} (b : ∀ x, |f x| ≤ g x) (h : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using h.neg : Tendsto (fun x => -g x) l (𝓝 0)) h
    (fun x => (abs_le.mp (b x)).1) (fun x => (abs_le.mp (b x)).2)

lemma N_limit (hk : Tendsto k l atTop) : Tendsto N l atTop :=
  tendsto_atTop_mono (fun x => by have := x.plenty;omega) hk

lemma B_limit (hk : Tendsto k l atTop) : Tendsto B l (𝓝 0) := by
  have a : Tendsto (fun x : Data => 1/(x.k:ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
  apply squeeze_zero Bpos _ a
  intro x
  rw [B,div_le_div_iff₀ x.Npos x.kpos,one_mul,← pow_succ]
  exact_mod_cast (Nat.pow_le_pow_right x.kp (by decide : 5 ≤ 100)).trans x.bigN

lemma lambda_limit (hk : Tendsto k l atTop) :
    Tendsto (fun x : Data => lambdaError x.n x.k x.m) l (𝓝 0) := by
  have h := B_limit hk
  have a : Tendsto y l (𝓝 0) := by
    apply squeeze_zero (fun x => by unfold y;positivity) _ h
    intro x
    exact div_le_div₀ (by positivity) (by simpa using x.monotone 1 (by decide)) x.Npos x.Nle
  have b : Tendsto (fun x => x.W*x.y^3) l (𝓝 0) := by
    apply to_zero _ h
    intro x
    have j : |x.W| ≤ (x.n:ℝ)^2 := by
      rw [W,abs_le];constructor <;> nlinarith [x.mj,x.nR,x.Npos,x.kR]
    rw [abs_mul,abs_of_nonneg (by unfold y; positivity : 0 ≤ x.y^3)]
    calc
      _ ≤ (x.n:ℝ)^2*x.y^3 := mul_le_mul_of_nonneg_right j (by unfold y; positivity)
      _ = (x.k:ℝ)^3/x.n := by unfold y;have := x.npos;field_simp
      _ ≤ _ := div_le_div₀ (by positivity) x.k3 x.Npos x.Nle
  have t := log_small a b (tendsto_const_nhds (x := (-1:ℝ))) (tendsto_const_nhds (x := (0:ℝ)))
  have e := to_zero residual_bound (l := l) (by simpa using h.const_mul 2)
  simpa using e.add t

lemma pref_limit (hk : Tendsto k l atTop) (he : Tendsto E l (𝓝 0)) :
    Tendsto (fun x : Data => prefactorErr x.D₀ x.D₁) l (𝓝 0) := by
  have a := tendsto_atTop_mono D₀pos (N_limit hk)
  have b : Tendsto D₁ l atTop := tendsto_atTop_mono (fun x => by rw [x.total];omega) a
  have h := to_zero pref_small (l := l) (by simpa using he.const_mul 2)
  have d : Tendsto (fun x : Data => (x.D₀:ℝ)/x.D₁) l (𝓝 1) := by simpa using h.add_const 1
  have p : Tendsto (fun x : Data => log x.D₀-log x.D₁) l (𝓝 0) := by
    have z := d.log (by norm_num : (1:ℝ) ≠ 0)
    rw [log_one] at z
    apply z.congr
    intro x
    have u : 0 < x.D₀ := x.Np.trans_le x.D₀pos
    have v : 0 < x.D₁ := by rw [x.total]; omega
    exact log_div (by positivity) (by positivity)
  simpa [prefactorErr] using ((double_errors b).1.add (double_errors a).2).add (p.div_const 2)

#print axioms lambda_limit
#print axioms pref_limit

end Data

end TdHost.Evaluation
end
end
