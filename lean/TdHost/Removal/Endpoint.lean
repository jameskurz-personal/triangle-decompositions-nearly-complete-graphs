module

public import TdHost.Removal.Tested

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

open Filter Topology
open Real (exp)
variable {κ a c C ε : ℝ} {ω : ℕ → ℝ}

/-- The sole starting-endpoint invocation of Proposition 7.1, with power one. -/
structure AllTestsEndpointInput : Prop where
  tests : ∀ {κ c : ℝ}, 0 < κ → κ < 1/100 → 1 ≤ c → ∃ L : ℝ, 0 < L ∧
    ∀ {N : ℕ}, 0 < N → ∀ k (G : SimpleGraph (Fin N)) d (S : Finset (Fin N)),
      StsV4.Host.Range κ c k N → StsV4.Host.Setting c k G d → (S.card:ℝ) ≤ c*k^2 →
      (∀ u ∉ S, ∀ v ∉ S, d u = d v) → (Omega G d).Nonempty →
      ((Omega G d).card:ℝ) - Zcount 1 G d ≤ L/N * (Omega G d).card

def O (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) := ((Omega G d).card:ℝ)

lemma endpoint_log {L t : ℝ} (ht : t ≤ 1/2) (hne : (Omega G d).Nonempty)
    (hl : L/N ≤ t/2) (h : O G d - Z 1 G d ≤ L/N * O G d) :
    ∃ r, |r| ≤ t ∧ Z 1 G d = exp r * O G d := by
  have ho : 0 < O G d := Nat.cast_pos.mpr hne.card_pos
  have hle : Z 1 G d ≤ O G d := Nat.cast_le.mpr (Zcount_le _ _ _)
  have hr : |Z 1 G d/O G d-(1+0)| ≤ t/2 := by
    rw [add_zero,abs_of_nonpos (sub_nonpos.mpr ((div_le_one ho).mpr hle)),neg_sub,
      sub_le_comm,le_div_iff₀ ho]
    linarith [mul_le_mul_of_nonneg_right hl ho.le]
  obtain ⟨hp,hb⟩ := log_linear (x := 0) (by norm_num) (by linarith) hr
  refine ⟨Real.log (Z 1 G d/O G d),by rw [sub_zero] at hb; linarith,?_⟩
  rw [Real.exp_log hp,div_mul_cancel₀ _ ho.ne']

lemma at_start (J : AllTestsEndpointInput) (hk : 0 < κ) (hu : κ < 1/100)
    (hc : 0 < c) (A : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N k : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ},
      0 < N → Growth κ c N k → Initial k d → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 →
      (DeltaPlus G:ℝ) ≤ k → (Omega G d).Nonempty → O G d - Z 1 G d ≤ L/N * O G d := by
  let B := c + A + 2
  have hB : 2 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) A]
  have hc' : c ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) A]
  obtain ⟨L,hL,H⟩ := J.tests hk hu (by linarith : 1 ≤ B)
  refine ⟨L,hL,?_⟩
  intro N k G d hn hg hd hf hD hne
  apply H hn k G d (univ.filter fun v => d v ≠ k) _ _ _ _ hne
  · exact ⟨((div_le_iff₀ hc).mp hg.1).trans (by rw [mul_comm]; gcongr),hg.2.trans (by gcongr)⟩
  · constructor
    · intro v
      exact ((Nat.cast_le.mpr ((forbDeg_le_max G v).trans (maxForbDeg_le_DeltaPlus G))).trans hD).trans
        (le_mul_of_one_le_left (by positivity) (by linarith))
    · intro v
      have h1 : (k:ℝ) ≤ d v + (2:ℝ) := by exact_mod_cast (by have := hd v; omega : k ≤ d v + 2)
      have h2 := (Nat.cast_le (α := ℝ)).mpr (hd v).2
      rw [abs_le]; constructor <;> linarith
  · have ht := (Nat.cast_le (α := ℝ)).mpr hf
    rw [Nat.cast_mul,Nat.cast_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) (by positivity))
  · simp; grind

lemma length_bound {l : List (Step N)} {X K : ℝ} (r : Run G d l)
    (s : ScaleAt N κ a K (DeltaPlus G) X) :
    (l.length:ℝ) * radius κ K (DeltaPlus G) X N ≤ loss κ K (DeltaPlus G) X N := by
  have hm : (M G:ℝ) ≤ N*(DeltaPlus G:ℝ) := by exact_mod_cast (by have := card_edges G; omega : M G ≤ N*DeltaPlus G)
  have he := (sq_nonneg _).trans s.err_bounds.2.1
  have hb := budget_ge κ
  rw [r.telescope.1,radius,loss,← cost_eq s.pos]
  calc _ ≤ ((N:ℝ)*DeltaPlus G) * ((budget κ+1)*err K (DeltaPlus G) X N) := by gcongr; linarith
       _ = _ := by ring

def Approx (ε x y f : ℝ) := ∃ θ : ℝ, |θ| ≤ ε ∧ x = (1+θ)*y*f

lemma transfer_ends {x y z u r v t : ℝ} (hr : |r| ≤ t) (hv : |v| ≤ t)
    (hx : z = exp r * x) (hy : u = exp v * y)
    (ht : ∀ q : ℝ, |q| ≤ 4*t → |exp q - 1| ≤ ε)
    {f : ℝ} (h : ∃ q, |q| ≤ 2*t ∧ z = exp q * u * f) : Approx ε x y f := by
  obtain ⟨q,hq,eq⟩ := h
  refine ⟨exp (q+v-r)-1,ht _ ?_,?_⟩
  · exact (abs_sub _ _).trans (by linarith [abs_add_le q v])
  rw [hx,hy] at eq
  rw [add_sub_cancel]
  apply mul_left_cancel₀ (Real.exp_pos r).ne'
  rw [eq,← mul_assoc,← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add,add_sub_cancel]

theorem full_product (J : AllTestsEndpointInput) (hk : 0 < κ) (hu : κ < 1/100)
    (hc : 0 < c) (hC : 0 ≤ C) (A : ℕ) (hw : Tendsto ω atTop atTop) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, Growth κ c N k → ∀ (G : SimpleGraph (Fin N)) (d : Fin N → ℕ),
      Initial k d → (univ.filter fun v => d v ≠ k).card ≤ A*k^2 → (∀ v, delta G d v % 2 = (N-1)%2) → 6 ∣ N*(N-1) - ∑ v, delta G d v →
      Cases C (ω N) k G →
      (Omega G d).Nonempty ∧ (Omega ⊥ (delta G d)).Nonempty ∧
      Approx ε (O G d) (O ⊥ (delta G d)) (factor G d) ∧
      ∃ l, Run G d l ∧ (∀ s ∈ l, 0 < Zcount 1 s.G s.d) ∧
        Approx ε (O G d) (O ⊥ (delta G d)) (l.map (Step.prob 1)).prod := by
  obtain ⟨L,_,H⟩ := at_start J hk hu hc A
  obtain ⟨R,_,T⟩ := empty_tests (half_pos hk) 10 one_pos 1
  obtain ⟨δ,hδ,h⟩ := relative he
  let t := min (δ/4) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := min_le_right _ _
  have hv : ∀ q : ℝ, |q| ≤ 4*t → |exp q - 1| ≤ ε :=
    fun q hq => h q (by linarith [show t ≤ δ/4 from min_le_left _ _])
  filter_upwards [tested_log hk hu hc hC one_pos hw ht,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (L/(t/2)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (R/(t/2))] with N U hn hl hr
  intro k hg G d hd hf hp h6 e
  obtain ⟨hz,X,l,p,s,u,hloss⟩ := U k hg G d hd hp h6 e
  have start := card_pos.mp (u.pos.trans_le (Zcount_le _ _ _))
  have last := card_pos.mp (hz.trans_le (Zcount_le _ _ _))
  have cap : ∀ B : ℝ, B/(t/2) ≤ N → B/N ≤ t/2 := by
    intro B hB
    rw [div_le_iff₀ s.pos,mul_comm]; exact (div_le_iff₀ (half_pos ht)).mp hB
  obtain ⟨x,hx,ex⟩ := endpoint_log ht' start (cap L hl) (H hn hg hd hf p.cap start)
  have q := (T (delta G d) (regime hn (s.window p.last (by simp)))).2
  rw [Fintype.card_fin,pow_one] at q
  obtain ⟨y,hy,ey⟩ := endpoint_log ht' last (cap R hr) q
  refine ⟨start,last,transfer_ends hx hy ex ey hv ?_,l,p.run,u.all,transfer_ends hx hy ex ey hv ?_⟩
  · obtain ⟨z,hz',eq⟩ := u.formula p.run s
    exact ⟨z,by linarith,eq⟩
  · obtain ⟨z,hz',eq⟩ := u.product
    exact ⟨z,by linarith [length_bound p.run s],eq⟩

end TdHost.Removal
end
end
