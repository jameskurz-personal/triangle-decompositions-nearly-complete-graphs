module

public import TdHost.Reserve.Moments

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve
open Finset StsV4
open scoped Classical


open Prob.Finite Colour.Palette Real Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {k : ℕ} {X : Finset V} {P : Pal V k}

def coloured (G : SimpleGraph V) (P : Pal V k) :=
  ∑ x : Joint G (degrees P), (col (P 0) (x.val.1.val 0):ℝ) *
    col (P 1) (x.val.1.val 1) * col (P 2) (x.val.1.val 2)

def two (G : SimpleGraph V) (P : Pal V k) :=
  ∑ p : Q G (degrees P) 0 1,
    (col (P 0) (p.val false):ℝ) * col (P 1) (p.val true) * W 2 p

def massTerm (G : SimpleGraph V) (P : Pal V k) :=
  meanCol (P 0) * meanCol (P 1) * meanCol (P 2) * Fintype.card (Joint G (degrees P))

theorem two_eq (G : SimpleGraph V) (P : Pal V k) :
    two G P = ∑ x : Joint G (degrees P), (col (P 0) (x.val.1.val 0):ℝ) *
      col (P 1) (x.val.1.val 1) := by
  have e := fibre_sum (G := G) (d := degrees P) first
    (fun p => (col (P 0) (p.val false):ℝ) * col (P 1) (p.val true))
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans e.symm

lemma identities [Nonempty (Joint G (degrees P))] (hp : ∀ i, 0 < meanCol (P i)) :
    coloured G P = massTerm G P *
      uExp (fun x : Joint G (degrees P) => f P 0 x * f P 1 x * f P 2 x) ∧
    meanCol (P 2)*two G P = massTerm G P *
      uExp (fun x : Joint G (degrees P) => f P 0 x * f P 1 x) := by
  have m : (0:ℝ) < Fintype.card (Joint G (degrees P)) := by positivity
  have a := hp 0
  have b := hp 1
  have c := hp 2
  rw [two_eq,mul_sum]
  unfold massTerm uExp coloured
  constructor <;> rw [mul_assoc,mul_div_cancel₀ _ m.ne',mul_sum] <;>
    apply sum_congr rfl <;> intro x _ <;> unfold f coord <;> field_simp

/-- Step 3 with a relative bound valid also for an empty packing class. -/
theorem average_third (s : System G P X)
    (hk : 152 ≤ k) (hn : k^100 ≤ Fintype.card V)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/6) (he : 36*√(1/(k:ℝ)) ≤ t^2)
    (hw : Nonempty (Joint G (degrees P)) →
      ∀ i j l, Order i j l → uExp (fun p => weight G (degrees P) i j l p ^ 4) ≤ 1+t^2) :
    |coloured G P - meanCol (P 2)*two G P| ≤ 24*t*(meanCol (P 2)*two G P) := by
  by_cases ne : Nonempty (Joint G (degrees P))
  · have hp (i) : 0 < meanCol (P i) :=
      Palettes.mean_pos (s.adm i) (by simpa using hk) (by simp; omega) (by simpa using hn)
    have a := hp 0
    have b := hp 1
    have c := hp 2
    have hm : 0 ≤ massTerm G P := by unfold massTerm; positivity
    obtain ⟨u,v⟩ := identities (G := G) hp
    obtain ⟨p,q⟩ := holder s hk hn ht (by linarith) he (hw ne)
    rw [u,v,← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm (24*t)]
    apply mul_le_mul_of_nonneg_left _ hm
    rw [abs_le] at p q ⊢
    constructor <;> nlinarith
  have : IsEmpty (Joint G (degrees P)) := not_nonempty_iff.mp ne
  simp [coloured,two_eq]

variable {n : ℕ} {F : SimpleGraph (Fin n)} {R : Finset (Fin n)} {τ : ReservePattern R}

def groups (F : SimpleGraph (Fin n)) (τ : ReservePattern R)
    (s : Three.Exchangeable.Split R k) : Pal (Outside R) k :=
  fun i => K F τ ⟨fun j => s (i,j), fun _ _ e => (Prod.mk.inj (s.injective e)).2⟩

theorem pattern_system (h : Clean F τ) (hd : PalomarTdHost.IsDivisible F)
    (hm : maxForbDeg F ≤ k) (s : Three.Exchangeable.Split R k) :
    System (induced F R) (groups F τ s) (Reserve.X F τ) := by
  have hr : R.card = 3*k := by simpa using (Fintype.card_congr s).symm
  have ha (i) : Palettes.Admissible (groups F τ s i) 12 := admissible h hd hm hr.le _
  refine ⟨⟨maxForbDeg_le_iff.mpr (fun v => ?_),few τ h hm hr.le,fun i v => ?_,fun i v hv => ?_⟩,
    ha,fun _ => exceptional_sub _⟩
  · apply le_trans _ ((forbDeg_le_max F v).trans hm)
    unfold forbDeg Local.forbDeg
    rw [← card_map (inc R)]
    apply card_le_card
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  · exact ⟨by simpa [degrees] using (ha i).degree v,by simpa [degrees] using card_le_univ (groups F τ s i v)⟩
  · have e : groups F τ s i v = univ := by
      by_contra ne
      exact hv (exceptional_sub _ (mem_filter.mpr ⟨mem_univ _,ne⟩))
    simp [degrees,e]

/-- Uniform over all three palettes satisfying the size conditions. -/
theorem step3 (S : AllTestsSwitchInput) {κ c : ℝ} (hκ : 0 < κ) (hu : κ < 1/100) (hc : 0 < c)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
      {G : SimpleGraph V} {P : Pal V k} {X : Finset V},
      N₀ ≤ Fintype.card V → Scale κ c (Fintype.card V) k → System G P X →
      |coloured G P - meanCol (P 2)*two G P| ≤ ε*(meanCol (P 2)*two G P) := by
  obtain ⟨B,hB,m,r,L⟩ := switching S hκ hu hc
  let t := min (ε/24) (1/6)
  have ht : 0 < t := by unfold t; positivity
  let a : ℕ := max (max r 152) ⌈max ((36/t^2)^2) (B/t^2)⌉₊
  have z : Tendsto (fun n : ℕ => (n:ℝ)^κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  have w : Tendsto (fun n : ℕ => (n:ℝ)^(1-κ*100)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-κ*100)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((z.eventually (eventually_ge_atTop (a*c))).and
    (w.eventually (eventually_ge_atTop (c^100))))
  refine ⟨max N (max m 1),?_⟩
  intro V _ _ k G P X hn hs sys
  simp only [max_le_iff] at hn
  obtain ⟨u,v⟩ := hN _ hn.1
  have ak : a ≤ k := by exact_mod_cast ((le_div_iff₀ hc).mpr u).trans hs.1
  have nk : k^100 ≤ Fintype.card V := by
    have p : (0:ℝ) < Fintype.card V := by exact_mod_cast hn.2.2
    have : (k:ℝ)^100 ≤ Fintype.card V := by
      calc
        _ ≤ (c*(Fintype.card V:ℝ)^κ)^100 := pow_le_pow_left₀ (by positivity) hs.2 _
        _ = c^100*(Fintype.card V:ℝ)^(κ*100) := by
          rw [mul_pow,← Real.rpow_mul_natCast p.le]; norm_num
        _ ≤ (Fintype.card V:ℝ)^(1-κ*100)*(Fintype.card V:ℝ)^(κ*100) := by gcongr
        _ = _ := by rw [← Real.rpow_add p,sub_add_cancel,Real.rpow_one]
    exact_mod_cast this
  unfold a at ak
  simp only [max_le_iff,Nat.ceil_le] at ak
  have hk := ak.1.2
  have kp : 0 < (k:ℝ) := by positivity
  have err : 36*√(1/(k:ℝ)) ≤ t^2 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 36),← Real.sqrt_mul (by positivity),
      Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have b := ak.2.1
    rw [div_pow,div_le_iff₀ (by positivity)] at b
    rw [← mul_div_assoc,mul_one,div_le_iff₀ kp,mul_comm _ (k:ℝ)]
    exact b
  have hw (ne : Nonempty (Joint G (degrees P))) (i j l) (h : Order i j l) :
      uExp (fun p => weight G (degrees P) i j l p ^ 4) ≤ 1+t^2 := by
    have b := (abs_le.mp (L hn.2.1 ak.1.1 nk hs sys.toLists ne h).2).2
    have b' : B*((k:ℝ)^3/Fintype.card V) ≤ t^2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast hn.2.2 : (0:ℝ) < Fintype.card V)]
      calc
        _ ≤ (k*t^2)*(k:ℝ)^3 := by gcongr; exact (div_le_iff₀ (by positivity)).mp ak.2.2
        _ = t^2*(k:ℝ)^4 := by ring
        _ ≤ _ := by gcongr; exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 4 ≤ 100)).trans nk
    linarith
  apply (average_third sys hk nk ht (min_le_right ..) err hw).trans
  have pos : 0 ≤ meanCol (P 2)*two G P := by
    rw [two_eq]
    unfold meanCol uExp
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith [show t ≤ ε/24 from min_le_left ..]) pos

#print axioms average_third
#print axioms pattern_system
#print axioms step3

end TdHost.Reserve
end
end
