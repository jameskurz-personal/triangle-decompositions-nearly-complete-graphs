module

public import TdHost.Palettes.Basic

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] {K : V → Finset I} {C : ℕ}

open Integral Gauss.Moments Gauss.Permanent MeasureTheory ProbabilityTheory

def saddle (k : ℕ) (L : ℝ) (D : ℕ) := (D:ℝ)/2 * (log L-log k-1)

def scale (k : ℕ) (L : ℝ) := √(L/k)

lemma log_scale {k : ℕ} {L : ℝ} (hk : 0 < k) (hl : 0 < L) :
    log (scale k L) = (log L-log k)/2 := by
  rw [scale,log_sqrt (by positivity),log_div (by positivity) (by positivity)]

def localCost (k : ℕ) (L : ℝ) (C : ℕ) (t : ℝ) :=
  12*C*(k:ℝ)^2*t + 19*L*t^3

lemma palette_log (hc : Admissible K C) (hk : 2 ≤ Fintype.card I)
    (X : I × I → ℝ) (hs : (Fintype.card I:ℝ)*√(sqNorm X) ≤ 1/4) :
    let k := (Fintype.card I:ℝ)
    let U := Function.curry X
    |(∑ v, log (Gauss.Moments.phi (K v) (near X))) -
      (avg K) * (mass U/k + (spread U/(k-1)-energy U/k)/2)| ≤
      localCost (Fintype.card I) (avg K) C (k*√(sqNorm X)) := by
  let k := (Fintype.card I:ℝ)
  let U := Function.curry X
  let t := k * √(sqNorm X)
  let g := fun S => log (Gauss.Moments.phi S (near X))
  have tp : 0 ≤ t := by unfold t k; positivity
  have h (S) : |g S| ≤ 4*t := (minor_log S X hs).2
  have e : |(∑ v, g (K v)) - Fintype.card V * g univ| ≤ C*k^2 * (8*t) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ v, if K v ≠ univ then 8*t else 0 := by
        refine sum_le_sum fun v _ => ?_
        by_cases b : K v = univ
        · simp [b]
        rw [ite_eq_left b]
        linarith [abs_sub (g (K v)) (g univ),h (K v),h univ]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by unfold k; exact_mod_cast hc.few) (by positivity)
  have kp : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hp : 0 < Fintype.card I := by omega
  have hl := (avg_range hc hp).2
  have d : |(Fintype.card V:ℝ)*g univ - (avg K)*g univ| ≤ C*k^2 * (4*t) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    apply mul_le_mul _ (h univ) (abs_nonneg _) (by positivity)
    have hd : (Fintype.card V:ℝ) ≤ (avg K)+C*k := avg_deficit hc hp
    nlinarith [mul_le_mul_of_nonneg_left (show k ≤ k^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) C)]
  have p := (local_expansion U hk (by rw [energy_sq]; exact hs)).2
  have id : g univ = log (Gauss.Permanent.phi (shift U)) := by
    unfold g
    rw [full_phi]
    rfl
  rw [← id,energy_sq] at p
  have f := mul_le_mul_of_nonneg_left p ((Nat.cast_nonneg _).trans (avg_range hc hp).1)
  have hh (z : ℝ) : ((avg K):ℝ)*|z| = |((avg K):ℝ)*z| := by rw [abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans (avg_range hc hp).1)]
  rw [hh] at f
  dsimp only
  rw [energy_sq]
  simp only [g,t,k,U] at *
  unfold localCost
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp d).1,(abs_le.mp d).2,
    (abs_le.mp f).1,(abs_le.mp f).2]

/-- Taylor estimate including all the deficient palettes and the Gaussian density. -/
theorem local_log (hc : Admissible K C) (hk : 2 ≤ Fintype.card I) (hl : 0 < (avg K))
    (X : I × I → ℝ) (hs : (Fintype.card I:ℝ)*√(sqNorm X) ≤ 1/4) :
    let k := Fintype.card I
    let s := scale k (avg K)
    0 < integrand K (s • near X) ∧
    |log (integrand K (s • near X)) - saddle k (avg K) (D K) - log (model (s • X))| ≤
      localCost k (avg K) C (k*√(sqNorm X)) := by
  have hp : 0 < Fintype.card I := by omega
  have kp : (0:ℝ) < Fintype.card I := by positivity
  have sp : 0 < scale (Fintype.card I) (avg K) := by unfold scale; positivity
  have mp (v) (_ : v ∈ univ) := (minor_log (K v) X hs).1
  have pp := prod_pos mp
  dsimp only
  rw [scale_integrand]
  refine ⟨by positivity,?_⟩
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) pp.ne',
    log_pow,log_scale hp hl,Real.log_prod (fun v hv => (mp v hv).ne'),log_exp,
    model,log_exp,scale_quadratic,near_norm,saddle,balance K (by omega),
    scale,sq_sqrt (by positivity)]
  refine le_trans (le_of_eq (congrArg abs ?_)) (palette_log hc hk X hs)
  rw [quadratic,energy_sq]
  field_simp
  ring

lemma sign_support (hc : Admissible K C) (s : I → ℝ) (hs : ∀ i, |s i| = 1) :
    ∏ v, ∏ i : K v, s i.val = 1 := by
  have e (v) : ∏ i : K v, s i.val = ∏ i, if i ∈ K v then s i else 1 := by
    rw [prod_coe_sort,← prod_filter]
    simp
  simp_rw [e]
  rw [prod_comm]
  refine prod_eq_one fun i _ => ?_
  rw [← prod_filter,prod_const]
  change s i ^ (support K i).card = _
  rw [← (hc.even i).pow_abs,hs,one_pow]

/-- Even support sizes make the contributions of all the signed saddles identical. -/
theorem flip_integrand (hc : Admissible K C) (S : Signs I) (X : I × I → ℝ) :
    integrand K (flipAxes S X) = integrand K X := by
  obtain ⟨s,t,hs,ht,e⟩ := S.property
  have h (T : Finset I) : Gauss.Moments.phi T (flipAxes S X) =
      ((∏ i : T, s i.val) * ∏ i : T, t i.val) * Gauss.Moments.phi T X := by
    rw [mask_phi,mask_phi,Gauss.Permanent.phi,Gauss.Permanent.phi,← mul_div_assoc,
      perm,perm,mul_sum]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    simp only [term,submat,flipAxes,LinearMap.coe_mk,AddHom.coe_mk,e,prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun i => s i.val)]
  rw [integrand,integrand,flip_norm]
  simp only [h,prod_mul_distrib,sign_support hc s hs,sign_support hc t ht,one_mul]

theorem region_integral (hc : Admissible K C) (a : I) {s R : ℝ}
    (hr : 0 ≤ R) (hs : R < s) :
    (∫ X in region I s R, integrand K X) =
    2^(2*Fintype.card I-1) * ∫ X in disk R, integrand K (X + fun _ => s) := by
  let _ := signs_finite a
  let _ := Fintype.ofFinite (Signs I)
  have h (S : Signs I) : (∫ X in around S s R, integrand K X) =
      ∫ X in disk R, integrand K (X + fun _ => s) := by
    obtain ⟨p,q⟩ := involution_volume _ (flip_twice S)
    let u : I × I → ℝ := fun _ => s
    have g := p.comp (measurePreserving_add_right volume u)
    have m := q.comp (MeasurableEquiv.addRight u).measurableEmbedding
    have b : (flipAxes S ∘ (fun x => x+u)) ⁻¹' (around S s R) = disk R := by
      ext X
      change flipAxes S (flipAxes S (X+u)) - u ∈ disk R ↔ _
      rw [flip_twice S (X+u),add_sub_cancel_right]
    rw [← g.setIntegral_preimage_emb m (integrand K),b]
    simp only [Function.comp_apply,flip_integrand hc,u]
  rw [region,integral_iUnion_fintype (fun S => around_measurable S s R) (around_disjoint hr hs)
    (fun _ => (lebesgue_identity K).1.integrableOn)]
  have c : Fintype.card (Signs I) = 2^(2*Fintype.card I-1) :=
    Nat.card_eq_fintype_card.symm.trans (sign_count a)
  simp [h,c]

lemma angular (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    {X : I × I → ℝ} (he : sqNorm X = (Fintype.card I:ℝ)^2)
    {z : ℝ} (hz : z ≤ (1/(Fintype.card I:ℝ)^5)^2)
    (hd : ∀ s t : I → ℝ, (∀ i, |s i| = 1) → (∀ i, |t i| = 1) →
      z ≤ distanceSq (Function.curry X) s t) :
    |∏ v, Gauss.Moments.phi (K v) X| ≤
      exp (3*C*(Fintype.card I:ℝ)^2 - Fintype.card V * (z/(8*Fintype.card I))) := by
  let k := (Fintype.card I:ℝ)
  have kp : 152 ≤ k := by unfold k; exact_mod_cast hk
  have kp' : 0 < k := by linarith
  have b : z/(8*k) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    apply hz.trans
    change (1/k^5)^2 ≤ _
    have l : 1/k^5 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (by linarith : 1 ≤ k) (n := 5)]
    nlinarith [show 0 < 1/k^5 by positivity]
  have h : energy (Function.curry X) = k^2 := (energy_sq _).trans he
  let a := fun v => (if K v ≠ univ then 3 else 0) - z/(8*k)
  have e (v) : |Gauss.Moments.phi (K v) X| ≤ exp (a v) := by
    by_cases hv : K v = univ
    · have u := real_gap hk h z hd
      rw [min_eq_left hz,neg_div] at u
      simpa only [a,hv,ne_eq,not_true_eq_false,ite_false,zero_sub,full_phi,k] using u
    · have p := hc.degree v
      apply (minor_bound (Function.curry X) (K v) (by omega) (by omega) h).trans
      rw [exp_le_exp]
      unfold a
      rw [ite_eq_left hv]
      linarith
  rw [Finset.abs_prod]
  apply (prod_le_prod₀ (fun v _ => abs_nonneg _) (fun v _ => e v)).trans
  rw [← Real.exp_sum,Real.exp_le_exp]
  unfold a
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
  have f : ((exceptional K).card:ℝ) ≤ C*(Fintype.card I:ℝ)^2 := by exact_mod_cast hc.few
  unfold exceptional at f
  unfold k
  linarith

end TdHost.Palettes
end
end
