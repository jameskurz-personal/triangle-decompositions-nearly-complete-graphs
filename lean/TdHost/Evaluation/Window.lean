module

public import TdHost.Evaluation.Sum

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

structure Conditions (κ C : ℝ) (ω : ℕ → ℝ) : Prop where
  scale : Scale κ 4 x.N x.k
  small : x.E ≤ 1/ω x.N
  removal : (DeltaPlus x.G:ℝ)^3 ≤ x.k / ω x.N ∨
    ((DeltaPlus x.G:ℝ)^2 ≤ x.k / ω x.N ∧ ∀ u v, (forbDeg x.G u:ℝ)-forbDeg x.G v ≤ C)

variable {κ C : ℝ} {ω : ℕ → ℝ} {l : Filter Data}

lemma window (a : Scale κ 4 x.N x.k) (b : x.E ≤ 1) (p : 8 ≤ (x.N:ℝ)^(κ/2))
    (q : 8 ≤ (x.N:ℝ)^(1/3-1/6-κ)) (r : 1 ≤ log x.N) :
    Range (κ/2) (1/6) 6 x.D₁ x.δ := by
  refine ⟨rfl,final_parity x.clean x.div x.s,x.six,?_,?_,?_⟩
  · have e : (x.N:ℝ)^(κ/2)*(x.N:ℝ)^(κ/2) = (x.N:ℝ)^κ := by
      rw [← rpow_add x.Npos,show κ/2+κ/2 = κ by ring]
    nlinarith only [p,a.1,x.hlow,e]
  · have e := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ (x.N:ℝ)^κ)
    rw [← rpow_add x.Npos,sub_add_cancel] at e
    linarith [a.2,x.hhigh]
  intro i
  apply (x.deviation i).trans
  have hp := (by have := x.kpos;positivity : 0 < (x.k:ℝ)/2).trans_le x.hlow
  have m : (x.Δ:ℝ)^2 ≤ x.k := (div_le_one x.kpos).mp b
  have e : x.h ≤ x.h * log x.N := le_mul_of_one_le_right hp.le r
  have t : 0 ≤ x.h * log x.N := hp.le.trans e
  nlinarith [sq_sqrt t,sqrt_nonneg (x.h * log x.N),x.hlow]

lemma E_limit (hk : Tendsto k l atTop) (hw : Tendsto ω atTop atTop)
    (hc : ∀ᶠ x in l, x.Conditions κ C ω) : Tendsto E l (𝓝 0) := by
  have h : Tendsto (fun x => 1/ω x.N) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.comp (N_limit hk))
  exact squeeze_zero' (Eventually.of_forall Epos) (hc.mono fun _ b => b.small) h

lemma windows (hk : Tendsto k l atTop) (hw : Tendsto ω atTop atTop)
    (hc : ∀ᶠ x in l, x.Conditions κ C ω) (ha : 0 < κ) (hu : κ < 1/100) :
    ∀ᶠ x in l, Range (κ/2) (1/6) 6 x.D₁ x.δ := by
  have n : Tendsto (fun x : Data => (x.N:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp (N_limit hk)
  have a := (tendsto_rpow_atTop (by positivity : 0 < κ/2)).comp n
  have b := (tendsto_rpow_atTop (by linarith : 0 < 1/3-1/6-κ)).comp n
  filter_upwards [hc,(E_limit hk hw hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    a.eventually (eventually_ge_atTop 8),b.eventually (eventually_ge_atTop 8),
    (Real.tendsto_log_atTop.comp n).eventually (eventually_ge_atTop 1)] with x c d p q r
  exact x.window c.scale (le_of_lt d) p q r

lemma continuity {ε : ℝ} (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ u v w z : ℝ, |u| < η → |v| < η → |w| < η → |z| < η →
    |(1+u)*(1+v)*(1+w)*exp z-1| < ε := by
  let f (a : ℝ × ℝ × ℝ × ℝ) := (1+a.1)*(1+a.2.1)*(1+a.2.2.1)*exp a.2.2.2
  have a : ContinuousAt f (0,0,0,0) := by unfold f;fun_prop
  obtain ⟨η,p,h⟩ := Metric.continuousAt_iff.mp a ε he
  refine ⟨η,p,fun u v w z b c d e => ?_⟩
  have j := h (x := (u,v,w,z)) (by simp [Prod.dist_eq,b,c,d,e])
  simpa [f,Real.dist_eq] using j

#print axioms windows

end Data

end TdHost.Evaluation
end
end
