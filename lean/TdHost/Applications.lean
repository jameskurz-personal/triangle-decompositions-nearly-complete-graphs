module

public import TdHost.Regular.McKayWormald
public import StsV4.PalomarDefs

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs
-/

@[expose] public section
noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace TdHost

open PalomarStsV4 (Admissible leaveGraph)
open StsV4.Ledger (mainLog)
variable {n f : ℕ}

abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
abbrev IsPartialSTS (Q : Blocks n) := PalomarStsV4.IsPacking Q
def covered (Q : Blocks n) : Graph n := (leaveGraph Q)ᶜ
/-- Each pair in the covered graph occurs exactly once by the packing condition. -/
def IsTriangleDecomp (G : Graph n) (Q : Blocks n) := IsPartialSTS Q ∧ covered Q = G
def tdCount (G : Graph n) := Nat.card {Q // IsTriangleDecomp G Q}
def rep (Q : Blocks n) (x : Fin n) := (Q.filter (x ∈ ·)).card
def N (G : Graph n) (x : Fin n) := univ.filter (G.Adj x)
/-- Twice the edge count. Divisibility below uses this integer directly. -/
def vol (G : Graph n) := ∑ x, deg G x
def edges (G : Graph n) : ℝ := (vol G:ℝ)/2
/-- Ordered triangles, divided by their six labellings. -/
def rooted (G : Graph n) (x : Fin n) := ∑ y ∈ N G x, (N G x ∩ N G y).card
def t₃ (G : Graph n) : ℝ := (↑(∑ x, rooted G x):ℝ)/6

@[simp] lemma mem_N {G : Graph n} {x y : Fin n} : y ∈ N G x ↔ G.Adj x y := by simp [N]
@[simp] lemma card_N (G : Graph n) (x : Fin n) : (N G x).card = deg G x := by
  unfold deg
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun y => mem_N)
lemma vol_reg {G : Graph n} (h : Regular G f) : vol G = n*f := by simp [vol,h _]
lemma t₃_nonneg (G : Graph n) : 0 ≤ t₃ G := by unfold t₃; positivity

def Divisible (G : Graph n) := (∀ v, deg G v % 2 = (n-1)%2) ∧
  vol G % 6 = n*(n-1)%6
def DivReg (n f : ℕ) := f%2 = (n-1)%2 ∧ n*f%6 = n*(n-1)%6
def calA (G : Graph n) := exp (mainLog n - edges G/3*log n +
  (∑ x, (deg G x:ℝ)^2)/(4*n) - edges G^2/(3*(n:ℝ)^2))
def calAReg (n f : ℕ) := exp (mainLog n - n*(f:ℝ)/6*log n + (f:ℝ)^2/6)
def model (G : Graph n) := calA G * exp (-t₃ G/n)

lemma calAReg_closed (hn : 0 < n) (f : ℕ) :
    calAReg n f = √(3/2) * exp (19/72) *
      ((n:ℝ)/exp 2)^((n:ℝ)*(n-1)/6) * exp ((1/12+log 2/2)*n) *
      (n:ℝ)^(-(n:ℝ)*f/6) * exp ((f:ℝ)^2/6) := by
  change _ = StsV4.Ledger.mainTerm n * _ * _
  rw [StsV4.Ledger.main_eq (by positivity),Real.rpow_def_of_pos (by positivity),
    ← exp_add,← exp_add,calAReg]
  congr 1
  ring

lemma calA_regular {G : Graph n} (hn : 0 < n) (h : Regular G f) :
    calA G = calAReg n f := by
  simp only [calA,edges,vol_reg h,h _,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,calAReg]
  congr 1
  field_simp
  ring

def Small (G : Graph n) (α : ℝ) := ∀ v, (deg G v:ℝ) ≤ (n:ℝ)^α
def Spread (G : Graph n) (C : ℝ) := ∀ u v, (deg G u:ℝ) ≤ deg G v + C
def Estimate (G : Graph n) (δ : ℕ → ℝ) :=
  |(tdCount Gᶜ:ℝ)/model G - 1| ≤ δ n

structure MainI : Prop where
  bound : ∀ α : ℝ, 0 ≤ α → α < 1/300 →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n (G : Graph n),
      Divisible G → Small G α → Estimate G δ

structure MainII : Prop where
  bound : ∀ α C : ℝ, 0 ≤ α → α < 1/200 → 0 ≤ C →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n (G : Graph n),
      Divisible G → Small G α → Spread G C → Estimate G δ

theorem cor_1_2_regular (M : MainII) {α : ℝ} (a : 0 ≤ α) (b : α < 1/200) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n f, 0 < n → DivReg n f →
    (f:ℝ) ≤ (n:ℝ)^α → ∀ G : Graph n, Regular G f →
      |(tdCount Gᶜ:ℝ)/(calAReg n f * exp (-t₃ G/n)) - 1| ≤ δ n := by
  obtain ⟨δ,t,u⟩ := M.bound α 0 a b le_rfl
  refine ⟨δ,t,?_⟩
  intro n f hn hd hf G h
  rw [← calA_regular hn h]
  exact u n G ⟨fun v => by rw [h]; exact hd.1,by rw [vol_reg h]; exact hd.2⟩
    (fun v => by rw [h]; exact hf) (fun x y => by simp [h _])

lemma covered_adj {Q : Blocks n} {x y : Fin n} :
    (covered Q).Adj x y ↔ x ≠ y ∧ ∃ B ∈ Q, x ∈ B ∧ y ∈ B := by
  by_cases h : x = y <;> simp [covered,SimpleGraph.compl_adj,leaveGraph,h]

lemma rep_sum (Q : Blocks n) (h : ∀ B ∈ Q, B.card = 3) :
    ∑ x, rep Q x = 3*Q.card := by
  simp only [rep,card_filter]
  rw [sum_comm]
  simp [mul_comm]
  exact (sum_congr rfl h).trans (by simp)

lemma deg_covered {Q : Blocks n} (h : IsPartialSTS Q) (x : Fin n) :
    deg (covered Q) x = 2*rep Q x := by
  have e : N (covered Q) x = (Q.filter (x ∈ ·)).biUnion (fun B => B.erase x) := by
    ext y
    simp only [mem_N,covered_adj,mem_biUnion,mem_filter,mem_erase]
    grind
  rw [← card_N,e,card_biUnion]
  · rw [show 2*rep Q x = ∑ _B ∈ Q.filter (x ∈ ·), 2 by simp [rep,mul_comm]]
    apply sum_congr rfl
    intro B hB
    obtain ⟨m,z⟩ := mem_filter.mp hB
    rw [card_erase_of_mem z,h.1 B m]
  intro B hB C hC ne
  obtain ⟨b,bx⟩ := mem_filter.mp hB
  obtain ⟨c,cx⟩ := mem_filter.mp hC
  apply disjoint_left.mpr
  intro y yb yc
  exact ne (h.2 x y (mem_erase.mp yb).1.symm B b C c bx (mem_erase.mp yb).2 cx
    (mem_erase.mp yc).2)

lemma vol_covered {Q : Blocks n} (h : IsPartialSTS Q) : vol (covered Q) = 6*Q.card := by
  simp only [vol,deg_covered h,← mul_sum,rep_sum Q h.1]
  ring

lemma divisible_covered {Q : Blocks n} (hn : Admissible n) (h : IsPartialSTS Q) :
    Divisible (covered Q) := by
  unfold Admissible at hn
  refine ⟨fun v => by rw [deg_covered h]; omega,?_⟩
  rw [vol_covered h,Nat.mul_mod n (n-1)]
  rcases hn with hn|hn <;> rw [hn] <;> omega

def sts (n : ℕ) := univ.filter (fun S : Blocks n => IsTriangleDecomp ⊤ S)
def prob (Q : Blocks n) : ℝ := ((sts n).filter (Q ⊆ ·)).card / ((sts n).card:ℝ)
lemma mem_sts {S : Blocks n} : S ∈ sts n ↔ IsPartialSTS S ∧ covered S = ⊤ := by
  rw [sts,mem_filter,and_iff_right (mem_univ _)]
  rfl

lemma sts_iff {S : Blocks n} : S ∈ sts n ↔ PalomarStsV4.IsSTS S := by
  rw [mem_sts]
  constructor
  · rintro ⟨p,c⟩
    refine ⟨p.1,?_⟩
    intro x y ne
    have a : (covered S).Adj x y := by rw [c]; exact ne
    obtain ⟨_,B,b,xb,yb⟩ := covered_adj.mp a
    exact ⟨B,⟨b,xb,yb⟩,fun C h => p.2 x y ne C h.1 B b h.2.1 h.2.2 xb yb⟩
  intro h
  refine ⟨⟨h.1,?_⟩,?_⟩
  · intro x y ne B b C c xb yb xc yc
    exact (h.2 x y ne).unique ⟨b,xb,yb⟩ ⟨c,xc,yc⟩
  ext x y
  rw [covered_adj,SimpleGraph.top_adj]
  refine ⟨And.left,fun ne => ⟨ne,?_⟩⟩
  obtain ⟨B,b,xb,yb⟩ := (h.2 x y ne).exists
  exact ⟨B,b,xb,yb⟩

lemma td_card (G : Graph n) : tdCount G = (univ.filter (IsTriangleDecomp G)).card := by
  simp [tdCount,Nat.card_eq_fintype_card,Fintype.card_subtype]


theorem completion_count {Q : Blocks n} (h : IsPartialSTS Q) :
    ((sts n).filter (Q ⊆ ·)).card = tdCount (covered Q)ᶜ := by
  rw [td_card]
  have drop (S : Blocks n) (hs : S ∈ (sts n).filter (Q ⊆ ·)) :
      IsTriangleDecomp (covered Q)ᶜ (S \ Q) := by
    obtain ⟨s,q⟩ := mem_filter.mp hs
    obtain ⟨p,c⟩ := mem_sts.mp s
    refine ⟨⟨fun B b => p.1 B (mem_sdiff.mp b).1,
      fun x y ne B b C d => p.2 x y ne B (mem_sdiff.mp b).1 C (mem_sdiff.mp d).1⟩,?_⟩
    ext x y
    rw [SimpleGraph.compl_adj,covered_adj,covered_adj]
    constructor
    · rintro ⟨ne,B,b,xB,yB⟩
      refine ⟨ne,?_⟩
      rintro ⟨_,C,d,xC,yC⟩
      exact (mem_sdiff.mp b).2 ((p.2 x y ne B (mem_sdiff.mp b).1 C (q d) xB yB xC yC).symm ▸ d)
    rintro ⟨ne,no⟩
    have a : (covered S).Adj x y := by rw [c]; exact ne
    obtain ⟨_,B,b,xB,yB⟩ := covered_adj.mp a
    exact ⟨ne,B,mem_sdiff.mpr ⟨b,fun z => no ⟨ne,B,z,xB,yB⟩⟩,xB,yB⟩
  have join (R : Blocks n) (r : IsTriangleDecomp (covered Q)ᶜ R) :
      Disjoint R Q ∧ IsTriangleDecomp ⊤ (R ∪ Q) := by
    have sep (x y : Fin n) (ne : x ≠ y) (B) (b : B ∈ R) (C) (d : C ∈ Q)
        (xb : x ∈ B) (yb : y ∈ B) (xc : x ∈ C) (yc : y ∈ C) : False := by
      have a := (covered_adj (Q := R)).mpr ⟨ne,B,b,xb,yb⟩
      rw [r.2,SimpleGraph.compl_adj] at a
      exact a.2 (covered_adj.mpr ⟨ne,C,d,xc,yc⟩)
    refine ⟨disjoint_left.mpr ?_,⟨?_,?_⟩,?_⟩
    · intro B b d
      obtain ⟨x,xb,y,yb,ne⟩ := one_lt_card.mp (show 1 < B.card by rw [h.1 B d]; decide)
      exact sep x y ne B b B d xb yb xb yb
    · intro B b
      exact (mem_union.mp b).elim (r.1.1 B) (h.1 B)
    · intro x y ne B b C d xb yb xc yc
      rcases mem_union.mp b with b|b <;> rcases mem_union.mp d with d|d
      · exact r.1.2 x y ne B b C d xb yb xc yc
      · exact (sep x y ne B b C d xb yb xc yc).elim
      · exact (sep x y ne C d B b xc yc xb yb).elim
      · exact h.2 x y ne B b C d xb yb xc yc
    ext x y
    rw [covered_adj,SimpleGraph.top_adj]
    refine ⟨And.left,fun ne => ⟨ne,?_⟩⟩
    by_cases e : (covered Q).Adj x y
    · obtain ⟨_,B,b,xb,yb⟩ := covered_adj.mp e
      exact ⟨B,mem_union_right _ b,xb,yb⟩
    have a : (covered R).Adj x y := by rw [r.2,SimpleGraph.compl_adj]; exact ⟨ne,e⟩
    obtain ⟨_,B,b,xb,yb⟩ := covered_adj.mp a
    exact ⟨B,mem_union_left _ b,xb,yb⟩
  apply card_bij (fun S _ => S \ Q)
  · exact fun S s => mem_filter.mpr ⟨mem_univ _,drop S s⟩
  · intro S s T t e
    simpa [sdiff_union_of_subset (mem_filter.mp s).2,sdiff_union_of_subset (mem_filter.mp t).2]
      using congrArg (· ∪ Q) e
  intro R r
  obtain ⟨d,p⟩ := join R (mem_filter.mp r).2
  exact ⟨R ∪ Q,mem_filter.mpr ⟨mem_sts.mpr p,subset_union_right⟩,by
    rw [union_sdiff_right,sdiff_eq_self_of_disjoint d]⟩


def moment (Q : Blocks n) : ℝ := ∑ x, (rep Q x:ℝ)^2
def correction (Q : Blocks n) := moment Q/n - 3*(Q.card:ℝ)^2/(n:ℝ)^2 - t₃ (covered Q)/n
def partialTerm (Q : Blocks n) := ((n:ℝ)^Q.card)⁻¹ * exp (correction Q)

lemma model_partial {Q : Blocks n} (hn : 0 < n) (h : IsPartialSTS Q) :
    model (covered Q) = exp (mainLog n) * partialTerm Q := by
  have m : edges (covered Q) = 3*Q.card := by
    rw [edges,vol_covered h]; push_cast; ring
  have d : (∑ x, (deg (covered Q) x:ℝ)^2) = 4*moment Q := by
    rw [moment,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [deg_covered h]; push_cast; ring
  rw [model,calA,m,d,partialTerm,← exp_log (by positivity : (0:ℝ) < (n:ℝ)^Q.card),
    log_pow,← exp_neg,← exp_add,← exp_add,← exp_add,correction]
  congr 1
  ring

lemma empty_model (n : ℕ) :
    model (⊥ : Graph n) = exp (mainLog n) ∧ tdCount (⊥ : Graph n)ᶜ = (sts n).card := by
  have z (x : Fin n) : deg (⊥ : Graph n) x = 0 := by rw [← card_N]; simp [N]
  constructor
  · simp [model,calA,edges,vol,z,t₃,rooted,N]
  rw [compl_bot,td_card]
  rfl

lemma estimate_ratio {a b d : ℝ} (h : |a-1| ≤ d) (g : |b-1| ≤ d)
    (u : d ≤ 1/2) : |a/b-1| ≤ 4*d := by
  have bp : 1/2 ≤ b := by linarith [(abs_le.mp g).1]
  rw [div_sub_one (by linarith : b ≠ 0),abs_div,abs_of_pos (by linarith : 0 < b),
    div_le_iff₀ (by linarith : 0 < b)]
  have dp := (abs_nonneg _).trans h
  rw [abs_le] at *
  constructor <;> nlinarith

lemma prob_estimate {Q : Blocks n} (hn : 0 < n) (h : IsPartialSTS Q) {δ : ℕ → ℝ}
    (a : Estimate (covered Q) δ) (b : Estimate (⊥ : Graph n) δ) (u : δ n ≤ 1/2) :
    |prob Q / partialTerm Q - 1| ≤ 4*δ n := by
  unfold Estimate at a b
  rw [model_partial hn h] at a
  rw [(empty_model n).1,(empty_model n).2] at b
  rw [prob,completion_count h,div_right_comm]
  convert estimate_ratio a b u using 3
  rw [mul_comm (exp _),← div_div,div_div_div_cancel_right₀ (exp_pos _).ne']

def Sparse (Q : Blocks n) (α : ℝ) := ∀ v, (rep Q v:ℝ) ≤ (n:ℝ)^α/2
def PartialBound (α : ℝ) (P : ∀ n, Blocks n → Prop) :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    Admissible n → ∀ Q : Blocks n, IsPartialSTS Q → Sparse Q α → P n Q →
      |prob Q / partialTerm Q - 1| ≤ δ n

lemma partial_bound {α : ℝ} {P : ∀ n, Blocks n → Prop} {δ : ℕ → ℝ}
    (t : Tendsto δ atTop (𝓝 0)) (z : ∀ n, Admissible n → Estimate (⊥ : Graph n) δ)
    (u : ∀ n, Admissible n → ∀ Q : Blocks n, IsPartialSTS Q → P n Q →
      Small (covered Q) α → Estimate (covered Q) δ) : PartialBound α P := by
  refine ⟨fun n => 4*δ n,by simpa using t.const_mul 4,?_⟩
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn e
  intro a Q h s p
  refine prob_estimate hn h (u n a Q h p ?_) (z n a) e.le
  intro v
  rw [deg_covered h]; push_cast; linarith [s v]

lemma bottom_facts (n : ℕ) (a : Admissible n) (α : ℝ) :
    Divisible (⊥ : Graph n) ∧ Small (⊥ : Graph n) α ∧ Regular (⊥ : Graph n) 0 := by
  have h : IsPartialSTS (∅ : Blocks n) := by simp [IsPartialSTS,PalomarStsV4.IsPacking]
  have e : covered (∅ : Blocks n) = ⊥ := by ext; simp [covered_adj]
  have r : Regular (⊥ : Graph n) 0 := fun v => by rw [← card_N]; simp [N]
  exact ⟨e ▸ divisible_covered a h,fun v => by rw [r,Nat.cast_zero]; positivity,r⟩

theorem cor_1_4_partial (M : MainI) {α : ℝ} (a : 0 ≤ α) (b : α < 1/300) :
    PartialBound α (fun _ _ => True) := by
  obtain ⟨δ,t,u⟩ := M.bound α a b
  apply partial_bound t
  · intro n hn
    obtain ⟨d,s,_⟩ := bottom_facts n hn α
    exact u n _ d s
  exact fun n hn Q h _ => u n _ (divisible_covered hn h)

theorem cor_1_4_spread (M : MainII) {α C : ℝ} (a : 0 ≤ α) (b : α < 1/200)
    (c : 0 ≤ C) :
    PartialBound α (fun _ Q => ∀ x y, (rep Q x:ℝ) ≤ rep Q y + C) := by
  obtain ⟨δ,t,u⟩ := M.bound α (2*C) a b (by positivity)
  apply partial_bound t
  · intro n hn
    obtain ⟨d,s,r⟩ := bottom_facts n hn α
    exact u n _ d s (fun x y => by rw [r,r]; simp; positivity)
  intro n hn Q h w s
  apply u n _ (divisible_covered hn h) s
  intro x y
  rw [deg_covered h,deg_covered h]; push_cast; linarith [w x y]


lemma tends_one {ι : Type*} {l : Filter ι} {x δ : ι → ℝ}
    (t : Tendsto δ l (𝓝 0)) (b : ∀ᶠ i in l, |x i-1| ≤ δ i) : Tendsto x l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  simpa only [Real.norm_eq_abs] using b

lemma exp_zero_limit {ι : Type*} {l : Filter ι} {x : ι → ℝ}
    (t : Tendsto x l (𝓝 0)) : Tendsto (fun i => exp (x i)) l (𝓝 1) := by
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp t

def maxRep (Q : Blocks n) := univ.sup (rep Q)
lemma partial_bounds {Q : Blocks n} (h : IsPartialSTS Q) :
    (Q.card:ℝ) ≤ moment Q ∧ moment Q ≤ 3*Q.card*(maxRep Q:ℝ) ∧
      t₃ (covered Q) ≤ moment Q := by
  have e : ∑ x, (rep Q x:ℝ) = 3*Q.card := by exact_mod_cast rep_sum Q h.1
  refine ⟨?_,?_,?_⟩
  · apply le_trans (b := ∑ x, (rep Q x:ℝ))
    · rw [e]; linarith [Nat.cast_nonneg (α := ℝ) Q.card]
    apply sum_le_sum
    intro x _
    exact_mod_cast (show rep Q x ≤ (rep Q x)^2 by nlinarith)
  · rw [← e,sum_mul]
    apply sum_le_sum
    intro x _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (le_sup (f := rep Q) (mem_univ x) : rep Q x ≤ maxRep Q)) (by positivity)
  rw [t₃,div_le_iff₀ (by norm_num : (0:ℝ) < 6),moment,sum_mul,Nat.cast_sum]
  apply sum_le_sum
  intro x _
  have u : rooted (covered Q) x ≤ (deg (covered Q) x)^2 := by
    unfold rooted
    apply (sum_le_sum (fun y (_ : y ∈ N (covered Q) x) =>
      card_le_card (inter_subset_left (s₁ := N (covered Q) x) (s₂ := N (covered Q) y)))).trans
    simp [sq]
  rw [deg_covered h] at u
  apply (Nat.cast_le (α := ℝ) |>.mpr u).trans
  push_cast
  nlinarith [sq_nonneg (rep Q x:ℝ)]

theorem cor_1_4_partial_o1 (M : MainI) {α : ℝ} (a : 0 ≤ α) (b : α < 1/300)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} (Q : ∀ i, Blocks (n i))
    (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, Admissible (n i) ∧ IsPartialSTS (Q i) ∧ Sparse (Q i) α)
    (u : Tendsto (fun i => (↑(Q i).card:ℝ)*maxRep (Q i)/n i) l (𝓝 0)) :
    Tendsto (fun i => prob (Q i) / ((n i:ℝ)^(Q i).card)⁻¹) l (𝓝 1) := by
  obtain ⟨δ,t,v⟩ := cor_1_4_partial M a b
  have p : Tendsto (fun i => prob (Q i)/partialTerm (Q i)) l (𝓝 1) := by
    apply tends_one (t.comp hn)
    filter_upwards [h,hn.eventually v] with i ⟨e,g,s⟩ w
    exact w e _ g s trivial
  have m : Tendsto (fun i => moment (Q i)/n i) l (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun i => 3*((Q i).card:ℝ)*maxRep (Q i)/n i)
      l (𝓝 0) by simpa [mul_assoc,mul_div_assoc] using u.const_mul 3)
    · filter_upwards with i
      unfold moment
      positivity
    filter_upwards [h] with i hi
    exact div_le_div_of_nonneg_right (partial_bounds hi.2.1).2.1 (by positivity)
  have c : Tendsto (fun i => ((Q i).card:ℝ)/n i) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => by positivity) _ m
    filter_upwards [h] with i hi
    exact div_le_div_of_nonneg_right (partial_bounds hi.2.1).1 (by positivity)
  have r : Tendsto (fun i => t₃ (covered (Q i))/n i) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (t₃_nonneg _) (by positivity)) _ m
    filter_upwards [h] with i hi
    exact div_le_div_of_nonneg_right (partial_bounds hi.2.1).2.2 (by positivity)
  have z : Tendsto (fun i => correction (Q i)) l (𝓝 0) := by
    simpa [correction,div_pow,← mul_div_assoc] using (m.sub ((c.pow 2).const_mul 3)).sub r
  simpa [partialTerm,div_mul_eq_div_div] using p.mul (exp_zero_limit z)


def DisjointTriples (Q : Blocks n) :=
  (∀ B ∈ Q, B.card = 3) ∧ ∀ x : Fin n, ∀ B ∈ Q, ∀ C ∈ Q, x ∈ B → x ∈ C → B = C
def IsParallelClass (Q : Blocks n) := DisjointTriples Q ∧ ∀ x : Fin n, ∃ B ∈ Q, x ∈ B

lemma disjoint_facts {Q : Blocks n} (d : DisjointTriples Q) :
    IsPartialSTS Q ∧ (∀ x, rep Q x ≤ 1) ∧ moment Q = 3*Q.card ∧ t₃ (covered Q) = Q.card := by
  have p : IsPartialSTS Q :=
    ⟨d.1,fun x _ _ B b C c xb _ xc _ => d.2 x B b C c xb xc⟩
  have u (x : Fin n) : rep Q x ≤ 1 := by
    apply card_le_one.mpr
    intro B b C c
    exact d.2 x B (mem_filter.mp b).1 C (mem_filter.mp c).1
      (mem_filter.mp b).2 (mem_filter.mp c).2
  refine ⟨p,u,?_,?_⟩
  · have e : moment Q = ∑ x, (rep Q x:ℝ) := by
      apply sum_congr rfl
      intro x _
      rcases Nat.eq_zero_or_pos (rep Q x) with z|z
      · simp [z]
      simp [le_antisymm (u x) z]
    rw [e]
    exact_mod_cast rep_sum Q d.1
  have neighbors (x : Fin n) (B) (b : B ∈ Q) (xb : x ∈ B) : N (covered Q) x = B.erase x := by
    ext y
    rw [mem_N,covered_adj,mem_erase]
    constructor
    · rintro ⟨ne,C,c,xc,yc⟩
      exact ⟨ne.symm,d.2 x C c B b xc xb ▸ yc⟩
    exact fun e => ⟨e.1.symm,B,b,xb,e.2⟩
  have r (x : Fin n) : rooted (covered Q) x = deg (covered Q) x := by
    rw [rooted,← card_N]
    have a (y : Fin n) (hy : y ∈ N (covered Q) x) :
        (N (covered Q) x ∩ N (covered Q) y).card = 1 := by
      obtain ⟨ne,B,b,xb,yb⟩ := covered_adj.mp (mem_N.mp hy)
      rw [neighbors x B b xb,neighbors y B b yb,
        show B.erase x ∩ B.erase y = (B.erase x).erase y by ext; simp; grind,
        card_erase_of_mem (mem_erase.mpr ⟨ne.symm,yb⟩),card_erase_of_mem xb,d.1 B b]
    rw [sum_congr rfl a]
    simp
  rw [t₃,sum_congr rfl (fun x _ => r x),← vol,vol_covered p]
  push_cast
  ring

def disjointTerm (n b : ℕ) := ((n:ℝ)^b)⁻¹ *
  exp (2*(b:ℝ)/n-3*(b:ℝ)^2/(n:ℝ)^2)

theorem cor_1_4_disjoint (M : MainI) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Admissible n →
      ∀ Q : Blocks n, DisjointTriples Q → |prob Q / disjointTerm n Q.card - 1| ≤ δ n := by
  obtain ⟨δ,t,u⟩ := cor_1_4_partial M (α := 1/400) (by norm_num) (by norm_num)
  refine ⟨δ,t,?_⟩
  have l := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [u,l.eventually (eventually_ge_atTop 2)] with n a b
  intro hn Q d
  obtain ⟨p,r,m,s⟩ := disjoint_facts d
  have e : partialTerm Q = disjointTerm n Q.card := by
    rw [partialTerm,correction,m,s,disjointTerm]
    congr 2
    ring
  rw [← e]
  apply a hn Q p _ trivial
  intro v
  change 2 ≤ (n:ℝ)^((1:ℝ)/400) at b
  linarith [show (rep Q v:ℝ) ≤ 1 by exact_mod_cast r v]

section Groups
variable {ι : Type} (π₀ : Fin n → ι)
def groupGraph : Graph n where
  Adj x y := x ≠ y ∧ π₀ x = π₀ y
  symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

def IsGDD (Q : Blocks n) := IsTriangleDecomp (groupGraph π₀)ᶜ Q
def Groups (g : ℕ) := ∀ i, (univ.filter (fun x => π₀ x = i)).card = g

lemma group_facts {g : ℕ} (h : Groups π₀ g) :
    Regular (groupGraph π₀) (g-1) ∧
    t₃ (groupGraph π₀) = (n:ℝ)*(g-1:ℕ)*(g-2:ℕ)/6 := by
  let B (x : Fin n) := univ.filter (fun y => π₀ y = π₀ x)
  have e (x : Fin n) : N (groupGraph π₀) x = (B x).erase x := by
    ext y
    simp [B,groupGraph,eq_comm]
  have r : Regular (groupGraph π₀) (g-1) := fun x => by
    rw [← card_N,e,card_erase_of_mem (by simp [B]),h]
  refine ⟨r,?_⟩
  have u (x : Fin n) : rooted (groupGraph π₀) x = (g-1)*(g-2) := by
    unfold rooted
    have a (y : Fin n) (hy : y ∈ N (groupGraph π₀) x) :
        (N (groupGraph π₀) x ∩ N (groupGraph π₀) y).card = g-2 := by
      have b : B y = B x := by simp [B,(mem_N.mp hy).2]
      rw [e y,b,show N (groupGraph π₀) x ∩ (B x).erase y = (N (groupGraph π₀) x).erase y by
        rw [e]; ext; simp; grind,card_erase_of_mem hy,card_N,r]; omega
    rw [sum_congr rfl a,sum_const,card_N,r,smul_eq_mul]
  simp [t₃,u,mul_assoc]

theorem cor_1_6_gdd (M : MainII) {α : ℝ} (a : 0 ≤ α) (b : α < 1/200) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n g : ℕ, 0 < n → 1 ≤ g → (g:ℝ) ≤ (n:ℝ)^α →
    n % 2 = g % 2 → 6 ∣ n*(n-g) → ∀ π₀ : Fin n → ι, Groups π₀ g →
      |(Nat.card {Q // IsGDD π₀ Q}:ℝ) /
        exp (mainLog n - n*((g:ℝ)-1)/6*log n + ((g:ℝ)-1)/6) - 1| ≤ δ n := by
  obtain ⟨δ,t,u⟩ := cor_1_2_regular M a b
  refine ⟨δ,t,?_⟩
  intro n g hn hg s par dvd π₀ h
  have le : g ≤ n := by simpa [h _] using
    (card_le_univ (univ.filter (fun x => π₀ x = π₀ ⟨0,hn⟩)))
  have d : DivReg n (g-1) := by
    refine ⟨by omega,?_⟩
    rw [show n*(n-1) = n*(g-1) + n*(n-g) by rw [← mul_add]; congr 1; omega]
    have := Nat.mod_eq_zero_of_dvd dvd
    omega
  obtain ⟨r,c⟩ := group_facts π₀ h
  have eq : calAReg n (g-1) * exp (-t₃ (groupGraph π₀)/n) =
      exp (mainLog n - n*((g:ℝ)-1)/6*log n + ((g:ℝ)-1)/6) := by
    rw [calAReg,c,← exp_add,Nat.cast_sub hg,Nat.cast_one]
    congr 1
    by_cases h2 : 2 ≤ g
    · rw [Nat.cast_sub h2,Nat.cast_ofNat]; field_simp; ring
    simp [show g = 1 by omega]
  rw [← eq]
  exact u n _ hn d ((Nat.cast_le.mpr (Nat.sub_le g 1)).trans s) _ r
end Groups


abbrev ClassOn (n : ℕ) := {Q : Blocks n // IsParallelClass Q}
lemma class_size (Q : ClassOn n) : 3*Q.val.card = n := by
  have a (x : Fin n) : rep Q.val x = 1 := by
    obtain ⟨B,b,m⟩ := Q.property.2 x
    exact le_antisymm ((disjoint_facts Q.property.1).2.1 x)
      (card_pos.mpr ⟨B,mem_filter.mpr ⟨b,m⟩⟩)
  rw [← rep_sum Q.val Q.property.1.1]
  simp [a]

namespace Partition
variable {k : ℕ}
abbrev Labels (Q : ClassOn n) (k : ℕ) :=
  Σ e : Fin k ≃ ↥Q.val, ∀ i, Fin 3 ≃ ↥(e i).val
abbrev Layout (n k : ℕ) := Σ Q : ClassOn n, Labels Q k
abbrev Table (n k : ℕ) := (Fin k × Fin 3) ≃ Fin n
def row (a : Table n k) (i : Fin k) := univ.image (fun j => a (i,j))
def rows (a : Table n k) := univ.image (row a)
lemma row_mem {a : Table n k} {i x} : x ∈ row a i ↔ ∃ j, a (i,j) = x := by simp [row]
lemma row_inj (a : Table n k) : Function.Injective (row a) := by
  intro i j e
  have m : a (i,0) ∈ row a j := e ▸ row_mem.mpr ⟨0,rfl⟩
  obtain ⟨t,ht⟩ := row_mem.mp m
  exact (congrArg Prod.fst (a.injective ht)).symm

lemma rows_class (a : Table n k) : IsParallelClass (rows a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro B b
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    rw [row,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj (a.injective e)).2)]
    simp
  · intro x B b C c xb xc
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    obtain ⟨j,_,rfl⟩ := mem_image.mp c
    obtain ⟨u,rfl⟩ := row_mem.mp xb
    obtain ⟨v,e⟩ := row_mem.mp xc
    rw [(Prod.mk.inj (a.injective e)).1]
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := a.surjective x
  exact ⟨row a i,mem_image_of_mem _ (mem_univ i),row_mem.mpr ⟨j,rfl⟩⟩

def flatten (p : Layout n k) : Table n k :=
  Equiv.ofBijective (fun ij => (p.2.2 ij.1 ij.2).val) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ e
      change (p.2.2 i x).val = (p.2.2 j y).val at e
      have ij := p.2.1.injective (show p.2.1 i = p.2.1 j from Subtype.ext
        (p.1.property.1.2 _ _ (p.2.1 i).property _ (p.2.1 j).property
          (p.2.2 i x).property (e.symm ▸ (p.2.2 j y).property)))
      subst j
      exact Prod.ext rfl ((p.2.2 i).injective (Subtype.ext e))
    intro x
    obtain ⟨B,b,m⟩ := p.1.property.2 x
    obtain ⟨i,hi⟩ := p.2.1.surjective ⟨B,b⟩
    have mx : x ∈ (p.2.1 i).val := by rw [hi]; exact m
    exact ⟨(i,(p.2.2 i).symm ⟨x,mx⟩),congrArg Subtype.val ((p.2.2 i).apply_symm_apply _)⟩)

lemma recover_row (p : Layout n k) (i : Fin k) : row (flatten p) i = (p.2.1 i).val := by
  ext x
  rw [row_mem]
  constructor
  · rintro ⟨j,rfl⟩
    exact (p.2.2 i j).property
  intro h
  exact ⟨(p.2.2 i).symm ⟨x,h⟩,congrArg Subtype.val ((p.2.2 i).apply_symm_apply _)⟩

lemma recover (p : Layout n k) : rows (flatten p) = p.1.val := by
  ext B
  simp only [rows,mem_image,mem_univ,true_and,recover_row]
  constructor
  · rintro ⟨i,rfl⟩
    exact (p.2.1 i).property
  intro b
  exact ⟨_,congrArg Subtype.val (p.2.1.apply_symm_apply ⟨B,b⟩)⟩

/-- A table of points determines the unordered class, its row ordering and
the order of the points in each row. -/
theorem flatten_bijective : Function.Bijective (flatten (n := n) (k := k)) := by
  constructor
  · intro p q e
    have a : p.1 = q.1 := Subtype.ext (by rw [← recover p,← recover q,e])
    have b (i) : (p.2.1 i).val = (q.2.1 i).val := by rw [← recover_row,← recover_row,e]
    rcases p with ⟨P,E,u⟩
    rcases q with ⟨Q,F,v⟩
    change P = Q at a
    subst Q
    have z : E = F := Equiv.ext fun i => Subtype.ext (b i)
    subst F
    have w : u = v := funext fun i => Equiv.ext fun j => Subtype.ext (DFunLike.congr_fun e (i,j))
    rw [w]
  intro a
  let Q : ClassOn n := ⟨rows a,rows_class a⟩
  let E : Fin k ≃ ↥Q.val := Equiv.ofBijective
    (fun i => ⟨row a i,mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ h => row_inj a (congrArg Subtype.val h),by
      rintro ⟨B,b⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact ⟨i,rfl⟩⟩
  let U (i : Fin k) : Fin 3 ≃ ↥(E i).val := Equiv.ofBijective
    (fun j => ⟨a (i,j),row_mem.mpr ⟨j,rfl⟩⟩)
    ⟨fun _ _ h => (Prod.mk.inj (a.injective (congrArg Subtype.val h))).2,by
      rintro ⟨x,h⟩
      obtain ⟨j,rfl⟩ := row_mem.mp h
      exact ⟨j,rfl⟩⟩
  exact ⟨⟨Q,E,U⟩,Equiv.ext fun _ => rfl⟩

lemma eq_count {X Y : Type} [Fintype X] [Fintype Y] (h : Fintype.card X = Fintype.card Y) :
    Nat.card (X ≃ Y) = (Fintype.card X).factorial := by
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq h.symm)),
    Nat.card_perm,Nat.card_eq_fintype_card]

theorem partition_count (h : 3*k = n) :
    Nat.card (ClassOn n) * (6^k*k.factorial) = n.factorial := by
  have lab (Q : ClassOn n) : Nat.card (Labels Q k) = 6^k*k.factorial := by
    have eq : Fintype.card (Fin k) = Fintype.card ↥Q.val := by
      rw [Fintype.card_fin,Fintype.card_coe]; have := class_size Q; omega
    have u (e : Fin k ≃ ↥Q.val) : Nat.card (∀ i, Fin 3 ≃ ↥(e i).val) = 6^k := by
      rw [Nat.card_pi]
      have c (i) : Nat.card (Fin 3 ≃ ↥(e i).val) = 6 := by
        rw [eq_count (by rw [Fintype.card_fin,Fintype.card_coe,Q.property.1.1 _ (e i).property]),
          Fintype.card_fin]
        rfl
      rw [prod_congr rfl (fun i _ => c i)]; simp
    rw [Labels,Nat.card_sigma,sum_congr rfl (fun e _ => u e),sum_const,card_univ,
      ← Nat.card_eq_fintype_card,eq_count eq,Fintype.card_fin,smul_eq_mul,mul_comm]
  have e := Nat.card_congr (Equiv.ofBijective _ (flatten_bijective (n := n) (k := k)))
  rw [Layout,Nat.card_sigma,sum_congr rfl (fun Q _ => lab Q),sum_const,smul_eq_mul,
    card_univ,← Nat.card_eq_fintype_card,Table,eq_count (by simp [mul_comm k,h]),
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm k,h] at e
  exact e

theorem partition_count_div (h : 3 ∣ n) :
    Nat.card (ClassOn n) = n.factorial / (6^(n/3)*(n/3).factorial) := by
  rw [← partition_count (Nat.mul_div_cancel' h),Nat.mul_div_cancel _ (by positivity)]
end Partition


def parallelMean (n : ℕ) : ℝ :=
  (∑ S ∈ sts n, (↑(univ.filter (fun Q : ClassOn n => Q.val ⊆ S)).card:ℝ)) / (sts n).card

lemma parallel_sum (n : ℕ) : parallelMean n = ∑ Q : ClassOn n, prob Q.val := by
  simp only [parallelMean,prob,card_filter,Nat.cast_sum,← sum_div]
  rw [sum_comm]

open StsV4.Ledger (log_stirling remainder)
def parallelTerm (n : ℕ) := √3 * exp (1/3) * ((n:ℝ)/(2*exp 2))^(n/3)

lemma parallel_stirling (k : ℕ) (hk : 0 < k) :
    (Nat.card (ClassOn (3*k)):ℝ) * disjointTerm (3*k) k =
    parallelTerm (3*k) * exp (remainder (3*k)-remainder k) := by
  have a : (Nat.card (ClassOn (3*k)):ℝ) =
      (3*k).factorial / ((6:ℝ)^k * k.factorial) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Partition.partition_count (k := k) rfl
  rw [a,disjointTerm,parallelTerm,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  push_cast
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  repeat' first | rw [log_mul (by positivity) (by positivity)] | rw [log_exp] |
    rw [log_div (by positivity) (by positivity)] | rw [log_inv] | rw [log_pow] |
    rw [log_sqrt (by norm_num)]
  rw [remainder,remainder]
  push_cast
  rw [show 2*(k:ℝ)/(3*k)-3*(k:ℝ)^2/(3*k)^2 = 1/3 by field_simp; ring,
    log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity : 3*(k:ℝ) ≠ 0),
    log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity : (k:ℝ) ≠ 0),
    log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : (k:ℝ) ≠ 0),
    show log 6 = log 2 + log 3 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
  ring

lemma remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => 1/(12*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  exact squeeze_zero' ((eventually_gt_atTop 0).mono fun n h => (log_stirling n h).1)
    ((eventually_gt_atTop 0).mono fun n h => (log_stirling n h).2) t

lemma parallel_average {δ : ℝ} (h : 3 ∣ n) (_hn : 0 < n)
    (b : ∀ Q : Blocks n, DisjointTriples Q → |prob Q / disjointTerm n Q.card - 1| ≤ δ) :
    |parallelMean n / ((Nat.card (ClassOn n):ℝ)*disjointTerm n (n/3)) - 1| ≤ δ := by
  have c : 0 < Nat.card (ClassOn n) := by
    have a := Partition.partition_count (Nat.mul_div_cancel' h)
    exact Nat.pos_of_ne_zero (by intro z; rw [z,zero_mul] at a; exact (Nat.factorial_pos n).ne a)
  have p : 0 < (Fintype.card (ClassOn n):ℝ) := by rw [← Nat.card_eq_fintype_card]; positivity
  rw [parallel_sum,Nat.card_eq_fintype_card,mul_comm,← div_div,div_sub_one p.ne',abs_div,
    abs_of_pos p,div_le_iff₀ p,sum_div]
  have a (Q : ClassOn n) : |prob Q.val / disjointTerm n (n/3) - 1| ≤ δ := by
    rw [show n/3 = Q.val.card by have := class_size Q; omega]
    exact b Q.val Q.property.1
  have s := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun Q _ => a Q))
  simpa [sum_sub_distrib,mul_comm] using s

theorem cor_1_5_parallel (M : MainI) :
    Tendsto (fun n => parallelMean n / parallelTerm n) (atTop ⊓
      𝓟 {n : ℕ | n%6 = 3}) (𝓝 1) := by
  obtain ⟨δ,t,u⟩ := cor_1_4_disjoint M
  let l := (atTop ⊓ 𝓟 {n : ℕ | n%6 = 3})
  have le : l ≤ atTop := inf_le_left
  have good : ∀ᶠ n in l, n%6 = 3 :=
    (show l ≤ 𝓟 {n : ℕ | n%6 = 3} from inf_le_right) (show {n : ℕ | n%6 = 3} ∈ 𝓟 {n : ℕ | n%6 = 3} from Set.Subset.rfl)
  have p : Tendsto (fun n => parallelMean n /
      ((Nat.card (ClassOn n):ℝ)*disjointTerm n (n/3))) l (𝓝 1) := by
    apply tends_one (t.mono_left le)
    filter_upwards [good,u.filter_mono le] with n a b
    exact parallel_average (by omega) (by omega) (b (.inr a))
  have d : Tendsto (fun n : ℕ => n/3) l atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [(eventually_ge_atTop (3*k)).filter_mono le] with n h
    omega
  have w := exp_zero_limit (show Tendsto (fun n => remainder n - remainder (n/3)) l (𝓝 0)
    by simpa using (remainder_limit.mono_left le).sub (remainder_limit.comp d))
  rw [← mul_one (1:ℝ)]
  apply (p.mul w).congr'
  filter_upwards [good] with n a
  have h : 3 ∣ n := by omega
  obtain ⟨k,rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3),parallel_stirling k (by omega),
    ← div_div,div_mul_cancel₀ _ (exp_pos _).ne']

#print axioms sts_iff
#print axioms disjoint_facts
#print axioms group_facts
#print axioms Partition.flatten_bijective
#print axioms Partition.partition_count_div
#print axioms calAReg_closed
#print axioms cor_1_2_regular
#print axioms completion_count
#print axioms cor_1_4_partial
#print axioms cor_1_4_partial_o1
#print axioms cor_1_4_spread
#print axioms cor_1_4_disjoint
#print axioms Partition.partition_count
#print axioms parallel_stirling
#print axioms cor_1_5_parallel
#print axioms cor_1_6_gdd
end TdHost
end
end
