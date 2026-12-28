module

public import TdHost.Palettes.Local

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

lemma outside_point (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < (avg K)) (hn : Fintype.card V ≤ D K) {d R : ℝ}
    (hd : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (hR : 4*scale (Fintype.card I) (avg K)^2*d*(Fintype.card I:ℝ)^2 = R^2)
    {Y : I × I → ℝ} (hy : Y ∉ region I (scale (Fintype.card I) (avg K)) R) :
    |integrand K Y| ≤
      exp (saddle (Fintype.card I) (avg K) (D K) + loss (Fintype.card V) (Fintype.card I) C d) *
      density (fun _ => 1/(4*(D K:ℝ))) Y := by
  let k := Fintype.card I
  let s := scale k (avg K)
  have kp : 0 < k := by unfold k; omega
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have sp : 0 < s := by unfold s scale; positivity
  have dp : 0 < D K := d_pos K (by omega) hl
  have hD : (1:ℝ) ≤ D K := by exact_mod_cast dp
  have y0 : 0 ≤ sqNorm Y := sum_nonneg fun _ _ => sq_nonneg _
  rcases y0.eq_or_lt with hy0|hy0
  · have he : Y = 0 := by
      ext p
      have e : Y p ^ 2 ≤ 0 :=
        (single_le_sum (f := fun p => Y p ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p)).trans_eq hy0.symm
      change Y p = 0
      nlinarith
    have h := scale_integrand K 0 Y
    rw [zero_smul,zero_pow dp.ne',zero_mul,zero_mul,← he] at h
    rw [h,abs_zero]
    unfold density
    positivity
  let r := √(sqNorm Y) / (s*k)
  have rp : 0 < r := by unfold r; positivity
  let X := (s*r)⁻¹ • Y
  have hY : (s*r) • X = Y := smul_inv_smul₀ (by positivity) _
  have he : sqNorm X = (k:ℝ)^2 := by
    have t : sqNorm X = ((s*r)⁻¹)^2*sqNorm Y := by simp [X,sqNorm,mul_pow,mul_sum]
    rw [t]
    unfold r
    rw [inv_pow,mul_pow,div_pow,sq_sqrt y0]
    field_simp
  obtain ⟨z,hz,ha⟩ : ∃ z : ℝ, (z = d ∨ z = 0 ∧ d ≤ (r-1)^2) ∧
      |∏ v, Gauss.Moments.phi (K v) X| ≤
      exp (3*C*(k:ℝ)^2 - Fintype.card V * (z/(8*k))) := by
    rcases le_total ((r-1)^2) d with h|h
    · refine ⟨d,Or.inl rfl,angular hc hk he hd.2 ?_⟩
      exact far_angle sp hR hd.1 h k1 he (by rwa [hY])
    · refine ⟨0,Or.inr ⟨rfl,h⟩,angular hc hk he (by positivity) ?_⟩
      exact fun _ _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hr := radial rp hD (Nat.cast_nonneg (Fintype.card V)) (by exact_mod_cast hn) k1 hd.1 hz
  have e : (s*r)^2*(k:ℝ)^2 = (D K:ℝ)*r^2 := by
    rw [mul_pow,show s^2 = ((avg K):ℝ)/k by unfold s scale; rw [sq_sqrt (by positivity)],
      balance K (by omega)]
    change _ = (k:ℝ)*(avg K)*r^2
    field_simp
  have u : sqNorm Y = (D K:ℝ)*r^2 := by
    calc
      _ = sqNorm ((s*r) • X) := by rw [hY]
      _ = (s*r)^2*sqNorm X := by simp [sqNorm,mul_pow,mul_sum]
      _ = _ := by rw [he,e]
  have v : density (fun _ => 1/(4*(D K:ℝ))) Y = exp (-(r^2)/8) := by
    rw [density,Q,← mul_sum,show ∑ i, Y i^2 = _ from u]
    congr 1
    field_simp
    ring
  have w : (s*r)^(D K) = exp ((D K:ℝ)*(log s + log r)) := by
    rw [← Real.log_mul sp.ne' rp.ne',Real.exp_natCast_mul,exp_log (by positivity)]
  rw [v,← hY,scale_integrand,he,e,w,abs_mul,abs_mul,abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp,show log s = _ from log_scale kp hl,saddle,loss]
  unfold k at *
  linarith

theorem outside_integral (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < (avg K)) (hn : Fintype.card V ≤ D K) {d R : ℝ}
    (hd : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (hR : 4*scale (Fintype.card I) (avg K)^2*d*(Fintype.card I:ℝ)^2 = R^2) :
    let k := Fintype.card I
    |∫ X in (region I (scale k (avg K)) R)ᶜ, integrand K X| ≤
      exp (saddle k (avg K) (D K) + loss (Fintype.card V) k C d) *
        (√(4*(D K:ℝ)))^(k^2) * (√(2*π))^(k^2) := by
  let k := Fintype.card I
  let W := exp (saddle k (avg K) (D K) + loss (Fintype.card V) k C d)
  let a := fun _ : I × I => 1/(4*(D K:ℝ))
  have dp : 0 < D K := d_pos K (by omega) hl
  have ap (p) : 0 < a p := by unfold a; positivity
  have hi := (density_integrable ap).const_mul W
  have e : (∫ X, W * density a X) =
      W*(√(4*(D K:ℝ)))^(k^2)*(√(2*π))^(k^2) := by
    rw [integral_const_mul,mul_assoc]
    have h := gaussian_normalized ap
    rw [div_eq_iff (by positivity)] at h
    rw [h]
    simp [a,← Real.sqrt_inv,k,sq]
  have kp : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp kp
  dsimp only
  rw [← e]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans _ (setIntegral_le_integral (s := (region I (scale k (avg K)) R)ᶜ)
    hi (by filter_upwards with x; unfold W density; positivity))
  apply integral_mono_of_nonneg (by filter_upwards with x; exact abs_nonneg _) hi.integrableOn
  filter_upwards [ae_restrict_mem (region_measurable i (scale k (avg K)) R).compl] with x hx
  exact outside_point hc hk hl hn hd hR hx

lemma local_point (hc : Admissible K C) (hk : 3 ≤ Fintype.card I) (hl : 0 < (avg K))
    {w δ : ℝ} (hw : 0 ≤ w) (hs : (Fintype.card I:ℝ)*w ≤ 1/4)
    (hd : δ ≤ 1) (hcst : localCost (Fintype.card I) (avg K) C (Fintype.card I*w) ≤ δ)
    {X : I × I → ℝ} (hx : X ∈ disk (scale (Fintype.card I) (avg K) * w)) :
    let k := Fintype.card I
    |integrand K (X + fun _ => scale k (avg K)) - exp (saddle k (avg K) (D K))*model X| ≤
      2*δ * exp (saddle k (avg K) (D K))*model X := by
  let k := Fintype.card I
  let s := scale k (avg K)
  let U := s⁻¹ • X
  have kp : 0 < k := by unfold k; omega
  have sp : 0 < s := by unfold s scale; positivity
  have y : s • U = X := smul_inv_smul₀ sp.ne' _
  have b : √(sqNorm U) ≤ w := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hw,?_⟩
    have z : sqNorm U = (s⁻¹)^2 * sqNorm X := by simp [U,sqNorm,mul_pow,mul_sum]
    rw [z,inv_pow,inv_mul_le_iff₀ (by positivity),← mul_pow]
    exact hx
  have a := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)
  obtain ⟨p,g⟩ := local_log hc (by omega) hl U (a.trans hs)
  have q : s • near U = X + (fun _ => s) := by
    ext i
    have h : s*U i = X i := congrFun y i
    simp [near,mul_add,h,add_comm]
  change 0 < integrand K (s • near U) at p
  dsimp only at g ⊢
  rw [q] at p
  have u : |log (integrand K (X + fun _ => s)) - (saddle k (avg K) (D K)+log (model X))| ≤ δ := by
    rw [← sub_sub,← q]
    change |log (integrand K (s • near U)) - saddle k (avg K) (D K) - log (model X)| ≤ _
    rw [show model X = model (s • U) by rw [y]]
    apply g.trans
    apply le_trans _ hcst
    unfold localCost
    gcongr
  have t := local_relative p hd u
  rw [exp_add,exp_log (show 0 < model X from exp_pos _),← mul_assoc] at t
  exact t

theorem local_integral (hc : Admissible K C) (hk : 3 ≤ Fintype.card I) (hl : 0 < (avg K))
    {w δ : ℝ} (hw : 0 ≤ w) (hs : (Fintype.card I:ℝ)*w ≤ 1/4)
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hcst : localCost (Fintype.card I) (avg K) C (Fintype.card I*w) ≤ δ)
    (ht : exp (-((scale (Fintype.card I) (avg K)*w)^2)/8) * (√2)^(Fintype.card I^2) ≤ δ) :
    let k := Fintype.card I
    let s := scale k (avg K)
    let A := exp (saddle k (avg K) (D K))
    |(∫ X in disk (s*w), integrand K (X + fun _ => s)) - A * ∫ X : I × I → ℝ, model X|
      ≤ 3*δ*A * ∫ X : I × I → ℝ, model X := by
  let k := Fintype.card I
  let s := scale k (avg K)
  let A := exp (saddle k (avg K) (D K))
  let T : Set (I × I → ℝ) := disk (s*w)
  have tm : MeasurableSet T := measurableSet_le (by unfold sqNorm; fun_prop) measurable_const
  have dp := hd.1
  have ap : 0 < A := exp_pos _
  have ip := model_integrable hk
  have hn : 0 ≤ ∫ X : I × I → ℝ, model X := integral_nonneg fun _ => (exp_pos _).le
  have l : |(∫ X in T, integrand K (X + fun _ => s)) - A * ∫ X in T, model X| ≤
      2*δ*A * ∫ X : I × I → ℝ, model X := by
    rw [← integral_const_mul,← integral_sub
      (((lebesgue_identity K).1.comp_add_right _).integrableOn) ((ip.const_mul _).integrableOn),
      ← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    apply le_trans _ (setIntegral_le_integral (s := T) (ip.const_mul (2*δ*A))
      (by filter_upwards with x; unfold model; positivity))
    apply integral_mono_of_nonneg (by filter_upwards with x; exact abs_nonneg _)
      (ip.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem tm] with X hx
    exact local_point hc hk hl hw hs hd.2 hcst hx
  have h : Tᶜ = {X | (s*w)^2 < sqNorm X} := by ext X; simp [T,disk]
  have g := ((model_integral hk).2 (s*w)).trans (mul_le_mul_of_nonneg_right ht hn)
  rw [← h,setIntegral_compl tm ip] at g
  have b := mul_le_mul_of_nonneg_left g ap.le
  have e := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := T) ip
    (by filter_upwards with X; exact (exp_pos _).le)) ap.le
  change |(∫ X in T, integrand K (X + fun _ => s)) - A * ∫ X : I × I → ℝ, model X| ≤
    3*δ*A * ∫ X : I × I → ℝ, model X
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2,
    mul_nonneg (mul_nonneg dp ap.le) hn]


def leading (k : ℕ) (L : ℝ) (D : ℕ) :=
  2^(2*k-1) * determinant k * exp (saddle k L D)

theorem laplace_bound (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hl : 0 < (avg K)) (hn : Fintype.card V ≤ D K) {w d δ : ℝ} (hw : 0 ≤ w)
    (hs : (Fintype.card I:ℝ)*w ≤ 1/4) (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (hcst : localCost (Fintype.card I) (avg K) C (Fintype.card I*w) ≤ δ)
    (ht : exp (-((scale (Fintype.card I) (avg K)*w)^2)/8) * (√2)^(Fintype.card I^2) ≤ δ)
    (hgap : d ∈ Set.Icc 0 ((1/(Fintype.card I:ℝ)^5)^2))
    (heq : 4*d*(Fintype.card I:ℝ)^2 = w^2)
    (hfar : exp (loss (Fintype.card V) (Fintype.card I) C d) *
      (√(4*(D K:ℝ)))^(Fintype.card I^2) ≤ δ) :
    let M := leading (Fintype.card I) (avg K) (D K)
    |(Z₂ K:ℝ)/A K - M| ≤ 4*δ*M := by
  let k := Fintype.card I
  let s := scale k (avg K)
  let R := s*w
  let J := exp (saddle k (avg K) (D K))
  let H := (√(2*π))^(k^2)
  let M := leading k (avg K) (D K)
  let T := region I s R
  have kp : 152 ≤ k := hk
  have kr : (152:ℝ) ≤ k := by exact_mod_cast kp
  have sp : 0 < s := by unfold s scale; positivity
  have hp : 0 < H := by unfold H; positivity
  have jp : 0 < J := exp_pos _
  have dp := hd.1
  have hM : J ≤ M := le_mul_of_one_le_left jp.le (det_ge (by omega))
  have hR : 4*s^2*d*(k:ℝ)^2 = R^2 := by
    unfold R
    rw [mul_pow,← heq]
    ring
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hT : MeasurableSet T := region_measurable i s R
  have f : |∫ X in Tᶜ, integrand K X| ≤ δ*M*H := by
    apply (outside_integral hc hk hl hn hgap hR).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [exp_add,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hfar jp.le).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hM dp
  have hG : (∫ X : I × I → ℝ, model X) = determinant k * H :=
    (div_eq_iff hp.ne').mp (model_integral (by omega : 3 ≤ Fintype.card I)).1
  have g : |(∫ X in T, integrand K X) - M*H| ≤ 3*δ*M*H := by
    have lt : R < s := mul_lt_of_lt_one_right sp (by
      change (k:ℝ)*w ≤ 1/4 at hs
      nlinarith)
    rw [show T = region I s R from rfl,region_integral hc i (by unfold R; positivity) lt]
    have b := local_integral hc (by omega) hl hw hs hd hcst ht
    dsimp only at b
    rw [hG] at b
    have a := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^(2*k-1) by positivity)
    rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^(2*k-1) by positivity)] at a
    rw [← abs_mul,mul_sub,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(2*k-1))] at a
    unfold M leading
    change |2^(2*k-1)*(∫ X in disk R, integrand K (X + fun _ => s)) - _| ≤ _
    simp only [R,s,k] at a ⊢
    refine le_trans (le_of_eq (congrArg abs ?_)) (a.trans_eq ?_) <;> ring
  have e : (∫ X in T, integrand K X) + (∫ X in Tᶜ, integrand K X) =
      (Z₂ K:ℝ) / A K * H := by
    rw [integral_add_compl hT (lebesgue_identity K).1]
    exact (div_eq_iff hp.ne').mp (lebesgue_identity K).2
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,← e]
  change |(∫ X in T, integrand K X) + (∫ X in Tᶜ, integrand K X) - M*H| ≤ 4*δ*M*H
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp g).1,(abs_le.mp g).2,(abs_le.mp f).1,(abs_le.mp f).2]

theorem laplace (hc : Admissible K C) (hk : 152 ≤ Fintype.card I)
    (hC : C ≤ Fintype.card I) (hr : (Fintype.card I)^100 ≤ Fintype.card V) :
    let M := leading (Fintype.card I) (avg K) (D K)
    |(Z₂ K:ℝ)/A K - M| ≤ 1/(8*(Fintype.card I:ℝ)^2)*M := by
  let u := (Fintype.card V:ℝ)^((1:ℝ)/10)
  have h : u^10 = Fintype.card V := by
    unfold u
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hu : (Fintype.card I:ℝ)^10 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by unfold u; positivity)
    rw [h,← pow_mul]
    exact_mod_cast hr
  have hn : Fintype.card V ≤ D K := by
    calc
      _ = ∑ _ : V, 1 := by simp
      _ ≤ _ := sum_le_sum fun v _ => by have := hc.degree v; omega
  have kp : 0 < Fintype.card I := by omega
  have np : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hr
  have a : u^10 ≤ (Fintype.card I:ℝ)*(avg K) := by
    rw [h,← balance K kp]
    exact_mod_cast hn
  have hl : 0 < (avg K) := pos_of_mul_pos_right (lt_of_lt_of_le
    (by rw [h]; positivity : 0 < u^10) a) (by positivity)
  have kr : (152:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  have b : (avg K) ≤ u^10 := by rw [h]; exact (avg_range hc kp).2
  obtain ⟨hs,hd,hcst,ht,hgap,hfar,he⟩ := laplace_scales kr hu
    (Nat.cast_nonneg (α := ℝ) C) (by exact_mod_cast hC) a b (by positivity)
  let w := window (Fintype.card V)
  let d := w^2/(4*(Fintype.card I:ℝ)^2)
  have hw : w = 1/u^4 := window_eq _
  rw [← hw] at hs hcst ht hgap hfar
  have eq : 4*d*(Fintype.card I:ℝ)^2 = w^2 := by unfold d; field_simp
  dsimp only
  rw [show 1/(8*(Fintype.card I:ℝ)^2) = 4*(1/(32*(Fintype.card I:ℝ)^2)) by ring]
  apply laplace_bound hc hk hl hn (show 0 ≤ w by rw [hw]; unfold u; positivity)
    hs hd hcst _ ⟨by positivity,hgap⟩ eq
  · apply le_trans _ he
    rw [loss,balance K (by omega),← h]
    rw [← Real.exp_log (show 0 < (√(4*((Fintype.card I:ℝ)*(avg K))))^(Fintype.card I^2) by positivity),
      ← exp_add,log_pow,Nat.cast_pow,exp_le_exp]
    exact hfar
  · apply le_trans _ he
    rw [mul_pow,scale,sq_sqrt (by positivity),
      ← Real.exp_log (show 0 < (√2)^(Fintype.card I^2) by positivity),
      ← exp_add,log_pow,Nat.cast_pow,exp_le_exp]
    exact ht

end TdHost.Palettes
end
end
