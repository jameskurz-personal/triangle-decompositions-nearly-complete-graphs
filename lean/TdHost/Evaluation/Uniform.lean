module

public import TdHost.Evaluation.Window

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

variable (T : Pinning.EmptyTestsInput) (L : Pinning.EmptyLocalLawInput) (R₀ : RemovalInput)
  {κ C : ℝ} {ω : ℕ → ℝ} {l : Filter Data}

include T L R₀

theorem uniform (ha : 0 < κ) (hu : κ < 1/100) (hC : 0 ≤ C)
    (hw : Tendsto ω atTop atTop) (hk : Tendsto k l atTop)
    (hc : ∀ᶠ x in l, x.Conditions κ C ω) :
    Tendsto ratio l (𝓝 1) := by
  have E0 := E_limit hk hw hc
  have b := residual_limit hk E0
  have n := N_limit hk
  have n' : Tendsto (fun x : Data => (x.N:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp n
  have j := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp n'
  obtain ⟨D,m,p⟩ := packing_log (by positivity : 0 < κ/2) (by linarith)
  have a : Tendsto (fun x : Data => D*(log x.N / x.N)) l (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using j.const_mul D
  have e := Reserve.err_limit.comp hk
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨η,hη,t⟩ := continuity he
  obtain ⟨m',q⟩ := collect T L R₀ ha hu (by norm_num : (0:ℝ) < 4) hC
    (by positivity : 0 < κ/2) (by norm_num : (0:ℝ) < 1/6) (by norm_num : (0:ℝ) < 6)
    hw (by positivity : 0 < η/2)
  filter_upwards [windows hk hw hc ha hu,hc,n.eventually (eventually_ge_atTop (max m m')),
    a.eventually (gt_mem_nhds (by positivity : 0 < η/2)),e.eventually (gt_mem_nhds hη),
    Metric.tendsto_nhds.mp b (η/2) (by positivity)] with x g c u v w z
  have j : (x.N:ℝ)^(κ/2) ≤ x.h := g.lo
  have i : 0 < x.I := x.Np.trans_le x.level_bound.1
  obtain ⟨hp,θ,hθ,f⟩ := p x.N (le_of_max_le_left u) x.h x.I
    (by linarith [x.Nr,x.kR]) j (by positivity) x.level_bound.2
  obtain ⟨α,β,γ,r,s,h,o⟩ := q (le_of_max_le_right u) x.k (le_trans (by decide) x.big)
    x.bigN c.scale x.G x.P x.aP c.removal g x.Dp' hp
  rw [Real.dist_eq,x.eval_eq hp o f]
  apply t
  · apply r.trans_lt
    change 10/((x.k:ℝ)-1)^2 < η at w
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num) (by positivity)) w
  · linarith
  · linarith
  rw [Real.dist_eq,sub_zero] at z
  exact (abs_add_le ..).trans_lt (by linarith)

theorem threshold (ha : 0 < κ) (hu : κ < 1/100) (hC : 0 ≤ C)
    (hw : Tendsto ω atTop atTop) {ε : ℝ} (he : 0 < ε) :
    ∃ B₀ : ℕ, ∀ x : Data, B₀ ≤ x.k → x.Conditions κ C ω → |x.ratio - 1| ≤ ε := by
  let A := {x : Data | x.Conditions κ C ω}
  let f := comap k atTop ⊓ Filter.principal A
  have hk : Tendsto k f atTop := tendsto_comap.mono_left inf_le_left
  have hc : ∀ᶠ x in f, x.Conditions κ C ω :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have b := Metric.tendsto_nhds.mp (uniform T L R₀ ha hu hC hw hk hc) ε he
  obtain ⟨B,h⟩ := eventually_atTop.mp (eventually_comap.mp (eventually_inf_principal.mp b))
  refine ⟨B,fun x j g => ?_⟩
  simpa only [Real.dist_eq] using (h x.k j x rfl g).le

#print axioms uniform
#print axioms threshold

end Data

end TdHost.Evaluation
end
end
