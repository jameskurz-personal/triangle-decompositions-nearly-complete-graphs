module

public import TdHost.Removal.Exact
public import TdHost.Tests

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

open StsV4.Host (adj edgesIn freeLeave_edge mem_host_edge)
variable {a h t : ℝ} {A B : SimpleGraph (Fin N)}

def Close (i j : Fin N) (A B : SimpleGraph (Fin N)) :=
  ∀ u v, s(u,v) ≠ s(i,j) → (A.Adj u v ↔ B.Adj u v)

lemma Close.symm (e : Close i j A B) : Close i j B A := fun u v h => (e u v h).symm

lemma inter_bound (e : Close i j A B) (f : Close i j F G) (u v : Fin N) :
    ((nbh B u ∩ nbh G v).card:ℝ) ≤ (nbh A u ∩ nbh F v).card + (2:ℝ) := by
  have hs : nbh B u ∩ nbh G v ⊆ (nbh A u ∩ nbh F v) ∪ {i,j} := by
    intro w hw
    simp only [mem_inter,mem_union,mem_nbh,mem_insert,mem_singleton] at *
    apply or_iff_not_imp_right.mpr
    intro n
    exact ⟨(e u w (by grind [Sym2.eq_iff])).mpr hw.1,(f v w (by grind [Sym2.eq_iff])).mpr hw.2⟩
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))

lemma rect_bound (e : Close i j A B) (S T : Finset (Fin N)) :
    |edgesIn B S T - edgesIn A S T| ≤ 2 := by
  let oneAt (x y : Fin N) (u v : Fin N) : ℝ := if u = x then if v = y then 1 else 0 else 0
  have le : ∀ x y, (∑ u ∈ S, ∑ v ∈ T, oneAt x y u v) ≤ 1 := by
    intro x y
    simp only [oneAt,← ite_sum_zero,sum_ite_eq']
    split_ifs <;> norm_num
  rw [edgesIn,edgesIn,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ u ∈ S, ∑ v ∈ T, (oneAt i j u v + oneAt j i u v) := by
        refine sum_le_sum fun u _ => ?_
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        by_cases z : s(u,v) = s(i,j)
        · have h1 : |adj B u v - adj A u v| ≤ 1 := by
            unfold adj; split_ifs <;> norm_num
          refine h1.trans ?_
          rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
            simp only [oneAt,ite_true] <;> split_ifs <;> norm_num
        · have eq : adj B u v = adj A u v := by simp [adj,e u v z]
          rw [eq,sub_self,abs_zero]; unfold oneAt; split_ifs <;> norm_num
    _ ≤ 2 := by simp only [sum_add_distrib]; linarith [le i j,le j i]

lemma slack (ha : 0 < a) (ht : 4 ≤ t) (ht' : 8 ≤ a * √t) (hh : 0 ≤ h)
    (he : h ≤ t+2) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p ≤ 1) :
    a*h^p + 4 ≤ 2*a*t^p := by
  have ht0 : 1 ≤ t := by linarith
  have hs : √t ≤ t^p := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht0 hp
  have hr : h^p ≤ (3/2:ℝ) * t^p := by
    calc _ ≤ (3/2*t)^p := Real.rpow_le_rpow hh (by linarith) (by linarith)
         _ ≤ _ := by
           rw [Real.mul_rpow (by norm_num) (by linarith)]
           exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hp') (by positivity)
  linarith [mul_le_mul_of_nonneg_left hs ha.le,mul_le_mul_of_nonneg_left hr ha.le]

lemma transfer (hn : (1:ℝ) ≤ N) (ha : 0 < a) (ht : 4 ≤ t) (ht' : 8 ≤ a * √t)
    (hh : 0 ≤ h) (he : |h-t| ≤ 2/N) (e : Close i j A B) (f : Close i j F G)
    (dis : ∀ u v, B.Adj u v → ¬G.Adj u v) (p : PassesTests h a F A) :
    PassesTests t (2*a) G B := by
  have hn0 : (0:ℝ) < N := by linarith
  have hle : h ≤ t+2 := by
    linarith [(abs_le.mp he).2,show 2/(N:ℝ) ≤ 2 by field_simp; linarith]
  have s := slack ha ht ht' hh hle (p := 7/10) (by norm_num) (by norm_num)
  refine ⟨dis,?_,fun u v huv => by linarith [inter_bound e e u v,p.rows u v huv],
    fun u v => by linarith [inter_bound e f u v,p.fixed u v]⟩
  intro S T
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [edgesIn]
  rcases T.eq_empty_or_nonempty with rfl|htn
  · simp [edgesIn]
  have hs1 : (1:ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  have ht1 : (1:ℝ) ≤ T.card := by exact_mod_cast htn.card_pos
  have ht2 : (T.card:ℝ) ≤ N := by exact_mod_cast (card_finset_fin_le T)
  have hs2 : (S.card:ℝ) ≤ N := by exact_mod_cast (card_finset_fin_le S)
  have hr : 1 ≤ √((S.card:ℝ)*T.card) := Real.one_le_sqrt.mpr (by nlinarith)
  have change : |h/N*(S.card*T.card) - t/N*(S.card*T.card)| ≤ (2:ℝ) := by
    rw [← sub_mul,← sub_div,abs_mul,abs_div,abs_of_pos hn0,abs_of_nonneg (show 0 ≤ (S.card:ℝ)*T.card by positivity)]
    calc _ ≤ (2/(N:ℝ))/N * (N*N) := by gcongr
         _ = 2 := by field_simp
  have hs' := mul_le_mul_of_nonneg_right
    (slack ha ht ht' hh hle (p := 9/10) (by norm_num) (by norm_num)) (Real.sqrt_nonneg ((S.card:ℝ)*T.card))
  have h0 := p.rect S T
  rw [Fintype.card_fin] at h0 ⊢
  rw [abs_le] at change h0 ⊢
  have h1 := abs_le.mp (rect_bound e S T)
  constructor <;> linarith


def mass (a : ℝ) (G : SimpleGraph (Fin N)) (d : Fin N → ℕ) (i j : Fin N) :=
  (Zcount a G d:ℝ) * freeProb a G d i j

lemma mass_eq : mass a G d i j =
    (((calZ a G d).filter fun P => (freeLeave G P).Adj i j).card : ℝ) := by
  have h := card_filter_le (s := calZ a G d) (fun P => (freeLeave G P).Adj i j)
  rw [mass,LocalLaw.freeProb]
  rcases Nat.eq_zero_or_pos (Zcount a G d) with he|he
  · rw [he,Nat.cast_zero,zero_mul]
    exact (Nat.cast_eq_zero.mpr (Nat.eq_zero_of_le_zero (h.trans he.le))).symm
  · rw [mul_div_cancel₀ _ (by exact_mod_cast he.ne' : (Zcount a G d:ℝ) ≠ 0)]

lemma shift (hij : i ≠ j) : meanDeg (bump d i j) = meanDeg d + 2/N := by
  simp only [meanDeg,degSum,← Nat.cast_sum,sum_bump d hij,Nat.cast_add,Nat.cast_ofNat,Fintype.card_fin,add_div]

theorem sandwich (hn : (1:ℝ) ≤ N) (ha : 0 < a) (ht : 4 ≤ meanDeg d)
    (ht' : 16 ≤ a * √(meanDeg d)) (hij : i ≠ j) (e : ¬G.Adj i j) :
    mass (a/2) G (bump d i j) i j ≤ Zcount a (G ⊔ one i j) d ∧
    (Zcount a (G ⊔ one i j) d:ℝ) ≤ mass (2*a) G (bump d i j) i j := by
  have f : Close i j (G ⊔ one i j) G := by
    intro u v he; simp [one_adj hij,he]
  have c : ∀ P, Close i j (freeLeave (G ⊔ one i j) P) (freeLeave G P) := by
    intro P u v he
    exact (freeLeave_edge hij).trans (and_iff_left he)
  have sh : |meanDeg (bump d i j) - meanDeg d| ≤ 2/N := by
    rw [shift hij,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have le : meanDeg d ≤ meanDeg (bump d i j) := by rw [shift hij]; exact le_add_of_nonneg_right (by positivity)
  rw [mass_eq,mass_eq,Nat.cast_le,Nat.cast_le]
  constructor
  · apply card_le_card
    intro P hp
    obtain ⟨hm,hf⟩ := mem_filter.mp hp
    obtain ⟨ho,hp⟩ := mem_calZ.mp hm
    refine mem_calZ.mpr ⟨(mem_host_edge hij e).mpr ⟨ho,hf⟩,?_⟩
    have h := transfer hn (half_pos ha) ht (by linarith) (meanDeg_nonneg _) sh (c P).symm
      f.symm (fun _ _ h => h.2) hp
    rwa [mul_div_cancel₀ a (by norm_num : (2:ℝ) ≠ 0)] at h
  · apply card_le_card
    intro P hp
    obtain ⟨ho,hp⟩ := mem_calZ.mp hp
    obtain ⟨hm,hf⟩ := (mem_host_edge hij e).mp ho
    refine mem_filter.mpr ⟨mem_calZ.mpr ⟨hm,transfer hn ha (ht.trans le) ?_
      (meanDeg_nonneg _) (by rw [abs_sub_comm]; exact sh) (c P) f (fun _ _ h => h.2) hp⟩,hf⟩
    exact (show 8 ≤ a * √(meanDeg d) by linarith).trans (by gcongr)

lemma mass_mono {u v : ℝ} (h : u ≤ v) :
    mass u G d i j ≤ mass v G d i j ∧ mass v G d i j - mass u G d i j ≤
      (Zcount v G d:ℝ) - Zcount u G d := by
  rw [mass_eq,mass_eq]
  have sub := calZ_mono h G d
  have le := card_le_card (filter_subset_filter (fun P => (freeLeave G P).Adj i j) sub)
  refine ⟨Nat.cast_le.mpr le,?_⟩
  rw [← Nat.cast_sub le,← Nat.cast_sub (Zcount_mono h G d),Nat.cast_le,Zcount,Zcount,
      ← card_sdiff_of_subset sub,← card_sdiff_of_subset (filter_subset_filter _ sub)]
  apply card_le_card
  intro P hp
  simp only [mem_sdiff,mem_filter] at hp ⊢
  tauto


variable {κ c X : ℝ}

lemma regime (hn : 1 ≤ N) (w : LocalLaw.Window κ c G d X) : Regime κ c G d :=
  ⟨by rw [Fintype.card_fin]; exact hn,w.lo,w.hi,fun v => (Nat.cast_le.mpr (forbDeg_le_max G v)).trans w.forb,
   fun v => (w.dev v).trans w.cap⟩

theorem smooth_input (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (K : ℕ) :
    ∃ n : ℕ, ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {X : ℝ}, n ≤ N →
      LocalLaw.Window κ c G d X → LocalLaw.SmoothingInput (a/2) a G d K 1 := by
  have le : a/2 ≤ a := by linarith
  obtain ⟨C,hC,H⟩ := smoothing hk c (half_pos ha) le (K+1)
  refine ⟨max 1 ⌈C⌉₊,?_⟩
  intro N G d X hn w
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  exact LocalLaw.SmoothingInput.of_smoothing le hC
    (by rw [Fintype.card_fin]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)) (H G d (regime h1 w)).2

theorem pair_law (hk : 0 < κ) (ha : 0 < a) (c : ℝ) :
    ∃ n : ℕ, ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {X : ℝ}, n ≤ N →
      LocalLaw.Window κ c G d X → 0 < Zcount a G d → ∀ i j, i ≠ j → ¬G.Adj i j →
      |freeProb a G d i j - (d i:ℝ)*d j / degSum d * (1 + pairCoeff G i j / N)| ≤
        (d i:ℝ)*d j / degSum d * ((4*|LocalLaw.lawBound κ c 1|+7)*LocalLaw.corError G d X) := by
  obtain ⟨n,H⟩ := LocalLaw.one_pair hk ha c
  obtain ⟨m,T⟩ := smooth_input hk ha c (LocalLaw.power κ 1)
  refine ⟨max n m,?_⟩
  intro N G d X hn w hz i j ne e
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  simpa only [Fintype.card_fin] using H (by simpa only [Fintype.card_fin] using h1) w (T h2 w) hz i j ne e

/-- Any requested inverse power, uniformly in the edge and the post-step list. -/
theorem one_step (hk : 0 < κ) (ha : 0 < a) (c : ℝ) (K : ℕ) :
    ∃ n : ℕ, ∀ {N : ℕ} {G : SimpleGraph (Fin N)} {d : Fin N → ℕ} {X : ℝ} {i j : Fin N},
      n ≤ N → LocalLaw.Window κ c G (bump d i j) X →
      4 ≤ meanDeg d → 16 ≤ a*√(meanDeg d) → i ≠ j → ¬G.Adj i j →
      |(Zcount a (G ⊔ one i j) d:ℝ) - mass a G (bump d i j) i j| ≤
        (1/(N:ℝ)^K)*Zcount a G (bump d i j) := by
  have le : a/2 ≤ 2*a := by linarith
  obtain ⟨C,hC,H⟩ := smoothing hk c (half_pos ha) le (K+1)
  refine ⟨max 1 ⌈2*C⌉₊,?_⟩
  intro N G d X i j hn w ht ht' ne e
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hN0 : (0:ℝ) < N := by linarith
  let b := bump d i j
  have h := (H G b (regime h1 w)).2
  rw [Fintype.card_fin] at h
  have h3 : C / (N:ℝ)^(K+1) ≤ (1/N^K)/2 := by
    have : 2*C ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr h2)
    rw [pow_succ]; field_simp; linarith
  have h4 : (1:ℝ)/N^K ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ hN) |>.trans (by norm_num)
  have h5 := h.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
  have h6 : (Zcount (a/2) G b:ℝ) ≤ Zcount a G b := Nat.cast_le.mpr (Zcount_mono (by linarith) G b)
  have h7 : (Zcount (2*a) G b:ℝ) ≤ 2*Zcount a G b := by
    linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Zcount (2*a) G b))]
  have h8 := h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
  obtain ⟨lo,hi⟩ := sandwich hN ha ht ht' ne e
  have l := (mass_mono (G := G) (d := b) (i := i) (j := j) (show a/2 ≤ a by linarith)).1
  have u := (mass_mono (G := G) (d := b) (i := i) (j := j) (show a ≤ 2*a by linarith)).1
  have t := (mass_mono (G := G) (d := b) (i := i) (j := j) le).2
  unfold b at *
  rw [abs_le]; constructor <;> linarith only [lo,hi,l,u,t,h8]

end TdHost.Removal
end
end
