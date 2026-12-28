module

public import TdHost.Removal.Sandwich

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

open Real (log exp)
variable {a κ K D X : ℝ}

def err (K D X n : ℝ) := X*(X+D)/(K*n) + (K/n)^2
def cost (K D X n : ℝ) := D*X*(X+D)/K + D*K^2/n
def lawC (κ : ℝ) := 4*|LocalLaw.lawBound κ 10 1|+7
def budget (κ : ℝ) := 104 + 8*lawC κ

lemma lawC_pos (κ : ℝ) : 0 < lawC κ := by unfold lawC; positivity
lemma budget_ge (κ : ℝ) : 1 ≤ budget κ := by unfold budget; linarith [lawC_pos κ]

structure ScaleAt (N : ℕ) (κ a K D X : ℝ) : Prop where
  big : 64 ≤ K
  low : (N:ℝ)^κ ≤ K/2
  high : 2*K ≤ (N:ℝ)^(1/3-1/6:ℝ)
  log : 1 ≤ Real.log N
  n : 20*K ≤ N
  test : 16 ≤ a*√(K/4)
  deg : 1 ≤ D
  cap : D ≤ K
  one : 1 ≤ X
  sq : X^2 ≤ 25*K
  small : budget κ * cost K D X N ≤ 1/4

structure Box (K X : ℝ) (d : Fin N → ℕ) : Prop where
  lo : ∀ v, K/2 ≤ d v
  hi : ∀ v, (d v:ℝ) ≤ 2*K
  spread : ∀ u v, (d u:ℝ) - d v ≤ X

lemma Box.mean_bounds (h : Box K X d) (hn : (0:ℝ) < N) :
    K/2 ≤ meanDeg d ∧ meanDeg d ≤ 2*K ∧ ∀ v, |(d v:ℝ)-meanDeg d| ≤ X := by
  have aux : ∀ x y : ℝ, (∀ v, x ≤ d v) → (∀ v, (d v:ℝ) ≤ y) →
      x ≤ meanDeg d ∧ meanDeg d ≤ y := by
    intro x y hx hy
    rw [meanDeg,Fintype.card_fin,le_div_iff₀ hn,div_le_iff₀ hn,mul_comm x,mul_comm y]
    have h1 := sum_le_sum (s := univ) (fun v _ => hx v)
    have h2 := sum_le_sum (s := univ) (fun v _ => hy v)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨h1,h2⟩ := aux _ _ h.lo h.hi
  refine ⟨h1,h2,fun v => ?_⟩
  obtain ⟨l,u⟩ := aux (d v-X) (d v+X) (fun w => by linarith [h.spread v w])
    (fun w => by linarith [h.spread w v])
  rw [abs_le]; constructor <;> linarith

lemma ScaleAt.card (s : ScaleAt N κ a K D X) : (1:ℝ) ≤ N := by linarith [s.n,s.big]
lemma ScaleAt.pos (s : ScaleAt N κ a K D X) : (0:ℝ) < N := zero_lt_one.trans_le s.card

lemma ScaleAt.window (s : ScaleAt N κ a K D X) (h : Box K X d)
    (g : (maxForbDeg G:ℝ) ≤ D) : LocalLaw.Window κ 10 G d X := by
  obtain ⟨l,u,w⟩ := h.mean_bounds s.pos
  constructor
  · rw [Fintype.card_fin]; exact s.low.trans l
  · rw [Fintype.card_fin]
    exact (u.trans s.high).trans (Real.rpow_le_rpow_of_exponent_le s.card (by norm_num))
  · linarith [s.big,s.cap]
  · exact s.one
  · exact w
  · rw [Fintype.card_fin]
    have hh : 0 ≤ meanDeg d := meanDeg_nonneg d
    have h1 := mul_le_mul_of_nonneg_left s.log hh
    have h2 : 0 ≤ meanDeg d * Real.log N := by linarith
    have := Real.sq_sqrt h2
    nlinarith [s.sq,Real.sqrt_nonneg (meanDeg d * Real.log N)]

lemma log_linear {r x t : ℝ} (hx : |x| ≤ 1/4) (ht : t ≤ 1/4) (hr : |r-(1+x)| ≤ t) :
    0 < r ∧ |log r - x| ≤ 4*x^2 + 2*t := by
  have ht0 := (abs_nonneg _).trans hr
  rw [abs_le] at hx hr
  have hp : 0 < r := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h1
  have h2 : r⁻¹ - 1 ≤ -(r-1) + 2*(r-1)^2 := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (show 0 ≤ 2*r-1 by linarith) (sq_nonneg (r-1))]
  have h3 : (r-1)^2 ≤ 2*x^2 + 2*t^2 := by
    nlinarith [sq_nonneg (r-1-2*x),mul_nonneg (show 0 ≤ t-(r-1-x) by linarith)
      (show 0 ≤ t+(r-1-x) by linarith)]
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith
  · nlinarith [Real.log_le_sub_one_of_pos hp]

lemma coeff_bound (hd : 1 ≤ D) (g : (maxForbDeg G:ℝ) ≤ D) (i j : Fin N) :
    |pairCoeff G i j| ≤ 5*D := by
  have hu : ∀ v, (forbDeg G v:ℝ) ≤ D := fun v => (Nat.cast_le.mpr (forbDeg_le_max G v)).trans g
  have hc : (common G i j:ℝ) ≤ D := le_trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
    (by rw [LocalLaw.nb_card]; exact hu i)
  unfold LocalLaw.pairCoeff
  rw [abs_le]
  constructor <;> linarith [hu i,hu j,meanForbDeg_le_max G,meanForbDeg_nonneg G,
    Nat.cast_nonneg (α := ℝ) (forbDeg G i),Nat.cast_nonneg (α := ℝ) (forbDeg G j),
    Nat.cast_nonneg (α := ℝ) (common G i j)]

lemma ScaleAt.err_le (s : ScaleAt N κ a K D X) (h : Box K X d) (g : (maxForbDeg G:ℝ) ≤ D) :
    LocalLaw.corError G d X ≤ 4*err K D X N := by
  obtain ⟨l,u,_⟩ := h.mean_bounds s.pos
  have hn := s.pos
  have hk : 0 < K := by linarith [s.big]
  have hx : 0 < X := by linarith [s.one]
  have hd : 0 < D := by linarith [s.deg]
  rw [LocalLaw.corError,Fintype.card_fin]
  calc _ ≤ X*(X+D)/(K/2*N) + (2*K/N)^2 := by have := meanDeg_nonneg d; gcongr
       _ ≤ _ := by
         unfold err
         field_simp
         nlinarith [show 0 ≤ X*(X+D)*N by positivity]

lemma ScaleAt.lead (s : ScaleAt N κ a K D X) (h : Box K X d) (i j : Fin N) :
    1/(N:ℝ) ≤ (d i:ℝ)*d j / degSum d := by
  obtain ⟨l,u,_⟩ := h.mean_bounds s.pos
  have hn := s.pos
  have hk : 0 < K := by linarith [s.big]
  rw [meanDeg,Fintype.card_fin,le_div_iff₀ hn] at l
  rw [meanDeg,Fintype.card_fin,div_le_iff₀ hn] at u
  have hd : 0 < degSum d := lt_of_lt_of_le (by positivity) l
  rw [div_le_div_iff₀ hn hd,one_mul]
  exact u.trans (mul_le_mul_of_nonneg_right
    ((show 2*K ≤ K/2*(K/2) by nlinarith [s.big]).trans (by gcongr <;> apply h.lo)) hn.le)

lemma cost_eq (hn : (0:ℝ) < N) (K D X : ℝ) :
    (N:ℝ)*D*err K D X N = cost K D X N := by
  unfold err cost; field_simp


lemma ScaleAt.err_bounds (s : ScaleAt N κ a K D X) :
    (1/(N:ℝ))^2 ≤ (K/N)^2 ∧ (K/N)^2 ≤ err K D X N ∧ budget κ*err K D X N ≤ 1/4 := by
  have hn := s.pos
  have hk : 1 ≤ K := by linarith [s.big]
  have hx : 0 < X := by linarith [s.one]
  have hd : 1 ≤ D := s.deg
  have e : (K/N)^2 ≤ err K D X N := by unfold err; exact le_add_of_nonneg_left (by positivity)
  refine ⟨by gcongr,e,?_⟩
  have h : err K D X N ≤ cost K D X N := by
    rw [← cost_eq hn]
    exact le_mul_of_one_le_left ((sq_nonneg _).trans e) (one_le_mul_of_one_le_of_one_le s.card hd)
  exact (mul_le_mul_of_nonneg_left h (by linarith [budget_ge κ])).trans s.small

/-- The ratio is written in exponential form for subsequent multiplication. -/
lemma log_ratio (s : ScaleAt N κ a K D X) {z Z m p c : ℝ}
    (hz : 0 < Z) (hm : 1/(N:ℝ) ≤ m) (hc : |c| ≤ 5*D)
    (hw : |z-Z*p| ≤ 1/(N:ℝ)^3 * Z)
    (hl : |p-m*(1+c/N)| ≤ m * (lawC κ * (4*err K D X N))) :
    0 < z ∧ ∃ r : ℝ, |r| ≤ budget κ * err K D X N ∧ z = Z*m*exp (c/N+r) := by
  have hn := s.pos
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨h1,h2,h3⟩ := s.err_bounds
  set E := err K D X N
  have he := (sq_nonneg _).trans h2
  have hc0 := lawC_pos κ
  have hx : |c/N| ≤ 5*(K/N) := by
    rw [abs_div,abs_of_pos hn,mul_div_assoc'] 
    exact div_le_div_of_nonneg_right (hc.trans (by linarith [s.cap])) hn.le
  have hx' : |c/N| ≤ 1/4 := hx.trans (by field_simp; linarith [s.n])
  have hx2 : (c/N)^2 ≤ 25*E := by
    have t := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at t
    linarith
  let t := (1+4*lawC κ)*E
  have ht : t ≤ 1/4 := le_trans (mul_le_mul_of_nonneg_right
    (show 1+4*lawC κ ≤ budget κ by unfold budget; linarith) he) h3
  have hw' : 1/(N:ℝ)^3 ≤ E*m := by
    calc _ = (1/(N:ℝ))^2 * (1/N) := by ring
         _ ≤ E*m := mul_le_mul (h1.trans h2) hm (by positivity) he
  have hr : |z/(Z*m)-(1+c/N)| ≤ t := by
    rw [div_sub' (by positivity : Z*m ≠ 0),abs_div,abs_of_pos (by positivity : 0 < Z*m),
      div_le_iff₀ (by positivity)]
    refine (abs_sub_le _ (Z*p) _).trans ?_
    rw [show Z*p-Z*m*(1+c/N) = Z*(p-m*(1+c/N)) by ring,abs_mul,abs_of_pos hz]
    unfold t
    linarith only [hw,mul_le_mul_of_nonneg_left hl hz.le,mul_le_mul_of_nonneg_right hw' hz.le]
  obtain ⟨hp,hr'⟩ := log_linear hx' ht hr
  refine ⟨(div_pos_iff_of_pos_right (by positivity : 0 < Z*m)).mp hp,log (z/(Z*m))-c/N,hr'.trans ?_,?_⟩
  · unfold t budget; linarith
  · rw [add_sub_cancel,Real.exp_log hp,mul_div_cancel₀ _ (by positivity : Z*m ≠ 0)]


def radius (κ K D X n : ℝ) := budget κ * err K D X n

structure Ratios (a E : ℝ) (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) (i j : Fin N) : Prop where
  positive : 0 < Zcount a (G ⊔ one i j) d
  count : ∃ r : ℝ, |r| ≤ E ∧ (Zcount a (G ⊔ one i j) d:ℝ) =
    Zcount a G (bump d i j) * (Step.mk G (bump d i j) i j).lead * exp (pairCoeff G i j/N+r)
  prob : ∃ r : ℝ, |r| ≤ E ∧ freeProb a G (bump d i j) i j =
    (Step.mk G (bump d i j) i j).lead * exp (pairCoeff G i j/N+r)

theorem one_log (hk : 0 < κ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {i j : Fin N} {K D X : ℝ},
      n ≤ N → ScaleAt N κ a K D X → (maxForbDeg G:ℝ) ≤ D → Box K X (bump d i j) →
      i ≠ j → ¬G.Adj i j → 0 < Zcount a G (bump d i j) →
      Ratios a (radius κ K D X N) G d i j := by
  obtain ⟨n,H⟩ := one_step hk ha 10 3
  obtain ⟨m,L⟩ := pair_law hk ha 10
  refine ⟨max n m,?_⟩
  intro N G d i j K D X hn s g h ne e hz
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have w := s.window h g
  have hm := (h.mean_bounds s.pos).1
  rw [shift ne] at hm
  have lo : 4 ≤ meanDeg d := by
    have t : 2/(N:ℝ) ≤ 2 := by have := s.pos; field_simp; linarith [s.card]
    linarith [s.big]
  have ha' : 16 ≤ a * √(meanDeg d) := by
    have aux : K/4 ≤ meanDeg d := by
      have t : 2/(N:ℝ) ≤ 2 := by have := s.pos; field_simp; linarith [s.card]
      linarith [s.big]
    exact s.test.trans (by gcongr)
  have hw := H h1 w lo ha' ne e
  have hl := L h2 w hz i j ne e
  have ht := s.err_le h g
  have hL := lawC_pos κ
  have lead := s.lead h i j
  have hn0 := s.pos
  have hlead := (show 0 < (1:ℝ)/N by positivity).trans_le lead
  have hp := hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hL.le) hlead.le)
  have hc := coeff_bound s.deg g i j
  obtain ⟨hpos,r⟩ := log_ratio s (Nat.cast_pos.mpr hz) lead hc hw hp
  have ht' := (log_ratio s (z := freeProb a G (bump d i j) i j) one_pos lead hc
    (by rw [one_mul,sub_self,abs_zero]; positivity) hp).2
  simp only [one_mul] at ht'
  exact ⟨Nat.cast_pos.mp hpos,r,ht'⟩

end TdHost.Removal
end
end
