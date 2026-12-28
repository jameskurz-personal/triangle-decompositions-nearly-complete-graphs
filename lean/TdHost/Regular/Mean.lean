module

public import TdHost.Applications
public import StsV4.Partial.Theorem12
public import StsV4.Interop

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs
-/

@[expose] public section
noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace TdHost

variable {n f : ℕ}
open PalomarStsV4 (leaveGraph blockBound partialStsCount partialFormula)

abbrev omegaReg (n f : ℕ) := {Q : Blocks n // IsPartialSTS Q ∧ Regular (leaveGraph Q) f}
def numerator (n f : ℕ) := Nat.card (omegaReg n f)
def meanTD (n f : ℕ) := (∑ G : Reg n f, (tdCount G.valᶜ:ℝ)) / graphCount n f

theorem mean_exact (n f : ℕ) :
    ∑ G : Reg n f, tdCount G.valᶜ = numerator n f := by
  let π₀ : omegaReg n f → Reg n f := fun Q => ⟨leaveGraph Q.val,Q.property.2⟩
  have e (G : Reg n f) : tdCount G.valᶜ = Nat.card {Q // π₀ Q = G} := by
    let a : {Q // π₀ Q = G} → {Q // IsTriangleDecomp G.valᶜ Q} :=
      fun Q => ⟨Q.val.val,Q.val.property.1,congrArg (fun H : Reg n f => H.valᶜ) Q.property⟩
    symm
    apply Nat.card_congr (Equiv.ofBijective a ?_)
    constructor
    · intro A B h
      have e := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext e)
    rintro ⟨Q,p,h⟩
    have z : leaveGraph Q = G.val := compl_injective h
    exact ⟨⟨⟨Q,p,by rw [z]; exact G.property⟩,Subtype.ext z⟩,rfl⟩
  rw [numerator,← Nat.card_congr (Equiv.sigmaFiberEquiv π₀),Nat.card_sigma]
  exact sum_congr rfl (fun G _ => e G)

lemma mean_quotient (n f : ℕ) : meanTD n f = (numerator n f:ℝ) / graphCount n f := by
  rw [meanTD,← mean_exact,Nat.cast_sum]

namespace Switch
variable {G : Graph n} {x y z u v : Fin n}
def cycleEdge (x y u v a b : Fin n) :=
  ((a = x ∨ a = v) ∧ (b = y ∨ b = u)) ∨ ((b = x ∨ b = v) ∧ (a = y ∨ a = u))
def flip (G : Graph n) (x y u v : Fin n) : Graph n where
  Adj a b := a ≠ b ∧ (G.Adj a b ↔ ¬cycleEdge x y u v a b)
  symm := ⟨by
    intro a b h
    rw [G.adj_comm]
    unfold cycleEdge at *
    tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma flip_twice (G : Graph n) (x y u v : Fin n) :
    flip (flip G x y u v) x y u v = G := by
  ext a b
  by_cases e : a = b
  · subst b; simp
  simp [flip,e]
  tauto

lemma exchange {H : Graph n} {a b c : Fin n} (hb : G.Adj a b) (hc : ¬G.Adj a c)
    (e : ∀ i, H.Adj a i ↔ i = c ∨ i ≠ b ∧ G.Adj a i) :
    deg H a = deg G a := by
  have w : N H a = insert c ((N G a).erase b) := by ext; simp [e]
  rw [← card_N,w,card_insert_of_notMem (by simp [hc]),card_erase_of_mem (mem_N.mpr hb),
    Nat.sub_add_cancel (card_pos.mpr ⟨b,mem_N.mpr hb⟩),card_N]

def free (G : Graph n) (x y z : Fin n) :=
  (N G x ∪ {x,y,z})ᶜ
def moves (G : Graph n) (x y z : Fin n) :=
  (free G x y z).sigma (fun u => N G u ∩ free G y x z)
def wedge (G : Graph n) (x y z : Fin n) := G.Adj x z ∧ G.Adj y z
def tri (G : Graph n) (x y z : Fin n) := G.Adj x y ∧ wedge G x y z

set_option maxHeartbeats 1000000 in
lemma valid (r : Regular G f) (t : tri G x y z) (m : (⟨u,v⟩ : Σ _ : Fin n, Fin n) ∈ moves G x y z) :
    Regular (flip G x y u v) f ∧ wedge (flip G x y u v) x y z ∧
    (flip G x y u v).Adj x u ∧ (flip G x y u v).Adj y v := by
  simp only [moves,mem_sigma,free,mem_compl,mem_union,mem_insert,mem_singleton,
    mem_inter,mem_N] at m
  obtain ⟨ux,uv,vy⟩ := m
  obtain ⟨xy,xz,yz⟩ := t
  have a := xy.ne
  have b := uv.ne
  have c := xz.ne
  have d := yz.ne
  have b₁ := xy.symm
  have b₂ := uv.symm
  have b₃ : ¬ G.Adj u x := by rw [G.adj_comm]; tauto
  have b₄ : ¬ G.Adj v y := by rw [G.adj_comm]; tauto
  refine ⟨?_,?_⟩
  · intro i
    rw [← r i]
    by_cases ix : i = x
    · subst i; apply exchange xy (show ¬G.Adj x u by tauto)
      intro j; simp only [flip,cycleEdge]; have := G.loopless.irrefl x; grind
    by_cases iy : i = y
    · subst i; apply exchange b₁ (show ¬G.Adj y v by tauto)
      intro j; simp only [flip,cycleEdge]; have := G.loopless.irrefl y; grind
    by_cases iu : i = u
    · subst i; apply exchange uv b₃
      intro j; simp only [flip,cycleEdge]; have := G.loopless.irrefl u; grind
    by_cases iv : i = v
    · subst i; apply exchange b₂ b₄
      intro j; simp only [flip,cycleEdge]; have := G.loopless.irrefl v; grind
    rw [← card_N,← card_N]
    congr 1
    ext j
    simp only [mem_N,flip,cycleEdge]
    have := G.loopless.irrefl i
    grind
  simp only [wedge,flip,cycleEdge]
  grind

lemma move_lower (r : Regular G f) (x y z : Fin n) (h : 4*(f+3) ≤ n) :
    n*f ≤ 2*(moves G x y z).card := by
  have s (x y : Fin n) : n ≤ (free G x y z).card + (f+3) := by
    have u := card_union_le (N G x) ({x,y,z} : Finset (Fin n))
    rw [card_N,r] at u
    have c := card_insert_le x ({y,z} : Finset (Fin n))
    have d := card_insert_le y ({z} : Finset (Fin n))
    rw [card_singleton] at d
    rw [free,card_compl,Fintype.card_fin]
    omega
  let U := free G x y z
  let V := free G y x z
  have q : ∑ i, (N G i ∩ V).card = V.card*f := by
    have e (i) : N G i ∩ V = V.filter (fun j => G.Adj j i) := by
      ext; simp [G.adj_comm,and_comm]
    simp only [e,card_filter]
    rw [sum_comm]
    have eq (j) : (∑ i, if G.Adj j i then 1 else 0) = f := by
      rw [← card_filter]; exact (card_N G j).trans (r j)
    simp [eq]
  let a := fun i => (N G i ∩ V).card
  have w : ∑ i ∈ Uᶜ, a i ≤ (f+3)*f := by
    apply (sum_le_sum (g := fun _ => f) (fun i _ =>
      (card_le_card inter_subset_left).trans ((card_N G i).trans (r i)).le)).trans
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    rw [card_compl,Fintype.card_fin]
    have := s x y
    unfold U
    omega
  have eq := sum_add_sum_compl U a
  change ∑ i, a i = V.card*f at q
  rw [q] at eq
  have l := Nat.mul_le_mul_right f (s y x)
  have j := Nat.mul_le_mul_right f h
  rw [moves,card_sigma]
  change n*f ≤ 2*∑ i ∈ U, a i
  change n*f ≤ (V.card+(f+3))*f at l
  nlinarith


def count (f : ℕ) (P : Graph n → Prop) := (univ.filter (fun G : Reg n f => P G.val)).card

/-- For an ordered triangle xyz, switch xy and uv into xu and yv.
Both edges through z survive. Keeping u,v in the image makes the map injective. -/
theorem switch_count (x y z : Fin n) (hs : 4*(f+3) ≤ n) (hf : 1 ≤ f) :
    n*count f (fun G => tri G x y z) ≤ 2*f*count f (fun G => wedge G x y z) := by
  let A := univ.filter (fun G : Reg n f => tri G.val x y z)
  let B := univ.filter (fun G : Reg n f => wedge G.val x y z)
  let S := A.sigma (fun G => moves G.val x y z)
  let T := B.sigma (fun G => N G.val x ×ˢ N G.val y)
  have s : A.card*(n*f) ≤ 2*S.card := by
    unfold S
    rw [card_sigma,mul_sum]
    simpa using sum_le_sum (s := A) (fun G _ => move_lower G.property x y z hs)
  have t : T.card = B.card*(f*f) := by
    unfold T
    rw [card_sigma]
    simp [fun G : Reg n f => G.property x,fun G : Reg n f => G.property y]
  have inj : S.card ≤ T.card := by
    let j : ↥S → ↥T := fun p =>
      let g := p.val.1
      let u := p.val.2.1
      let v := p.val.2.2
      have a := mem_sigma.mp p.property
      have w := valid g.property (mem_filter.mp a.1).2 a.2
      ⟨⟨⟨flip g.val x y u v,w.1⟩,(u,v)⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,w.2.1⟩,
         mem_product.mpr ⟨mem_N.mpr w.2.2.1,mem_N.mpr w.2.2.2⟩⟩⟩
    rw [← Fintype.card_coe,← Fintype.card_coe]
    apply Fintype.card_le_of_injective j
    rintro ⟨⟨G,u,v⟩,p⟩ ⟨⟨H,a,b⟩,q⟩ e
    have pairs : (u,v) = (a,b) := congrArg (fun w : ↥T => w.val.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pairs
    have eq : flip G.val x y u v = flip H.val x y u v :=
      congrArg (fun w : ↥T => w.val.1.val) e
    have gh : G = H := Subtype.ext (by rw [← flip_twice G.val x y u v,eq,flip_twice])
    subst H
    rfl
  rw [t] at inj
  change n*A.card ≤ 2*f*B.card
  apply Nat.le_of_mul_le_mul_right _ hf
  nlinarith

lemma ordered_tri (G : Graph n) :
    (∑ x, ∑ y, ∑ z, if tri G x y z then 1 else 0) = ∑ x, rooted G x := by
  apply sum_congr rfl
  intro x _
  rw [rooted,N,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases e : G.Adj x y
  · simp only [tri,e,true_and,ite_true,← card_filter]
    congr 1
    ext z
    rw [mem_filter,mem_inter]
    simp [wedge,N]
  simp [tri,e]

lemma ordered_wedge (G : Reg n f) :
    (∑ x, ∑ y, ∑ z, if wedge G.val x y z then 1 else 0) = n*f*f := by
  have e (x y z) : (if wedge G.val x y z then 1 else 0 : ℕ) =
      (if G.val.Adj z x then 1 else 0)*(if G.val.Adj z y then 1 else 0) := by
    unfold wedge
    rw [G.val.adj_comm x z,G.val.adj_comm y z]
    split_ifs <;> grind
  have d (z) : (∑ x, if G.val.Adj z x then 1 else 0 : ℕ) = f := by
    rw [← card_filter]; exact (card_N G.val z).trans (G.property z)
  simp only [e]
  conv_lhs =>
    enter [2,x]
    rw [sum_comm]
  simp only [← mul_sum,d]
  rw [sum_comm]
  simp only [← sum_mul,d,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem total_bound (hs : 4*(f+3) ≤ n) (hf : 1 ≤ f) :
    ∑ G : Reg n f, ∑ x, rooted G.val x ≤ Fintype.card (Reg n f) * (2*f^3) := by
  have a := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun y _ => sum_le_sum (s := univ) (fun z _ => switch_count x y z hs hf)))
  have swap (P : Graph n → Fin n → Fin n → Fin n → Prop) :
      (∑ x, ∑ y, ∑ z, count f (fun G => P G x y z)) =
       ∑ G : Reg n f, ∑ x, ∑ y, ∑ z, if P G.val x y z then 1 else 0 := by
    simp only [count,card_filter]
    rw [sum_comm (s := univ) (t := univ) (f := fun (G : Reg n f) x =>
      ∑ y, ∑ z, if P G.val x y z then 1 else 0)]
    apply sum_congr rfl
    intro x _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
  simp only [← mul_sum,swap tri,swap wedge,ordered_tri,ordered_wedge,sum_const,
    card_univ,smul_eq_mul] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  nlinarith
end Switch

def meanTriangles (n f : ℕ) := (∑ G : Reg n f, t₃ G.val) / graphCount n f

theorem mean_triangles (hn : 64 ≤ n) (hf : 1 ≤ f) (hs : f^3 ≤ n) :
    meanTriangles n f ≤ 4/3*(f:ℝ)^3 := by
  have r : 4*(f+3) ≤ n := by
    by_cases h : f ≤ 4
    · omega
    nlinarith [Nat.mul_le_mul_right (f^2) (show 5 ≤ f by omega)]
  have b := Switch.total_bound r hf
  rw [meanTriangles,graphCount,Nat.card_eq_fintype_card]
  by_cases c : Fintype.card (Reg n f) = 0
  · rw [c,Nat.cast_zero,div_zero]; positivity
  rw [div_le_iff₀ (by positivity)]
  simp only [t₃,← sum_div,← Nat.cast_sum]
  have u := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at u
  nlinarith [show 0 ≤ (Fintype.card (Reg n f):ℝ)*(f:ℝ)^3 by positivity]


namespace Evaluation
open StsV4 StsV4.Ledger StsV4.SecondOrder

/-- Write m = n-1, p = f/m, y = 1/f. The log discrepancy has the form
m² times this function plus a continuous term vanishing at zero. -/
def bulk (p y : ℝ) :=
  let x := p*y
  (1+x)*(1-p)/6*(log (1-x)-log (1+x)-log (1-p)) -
  (1+x)*p/2*log (1+x) - (1+x)*p/6 + p^2/12 + p*x/4 +
  (x+2*x^2)*(-p/3-p^2/12-log (1-p/2)/2) + (x+x^2)/3

def tiny (p : ℝ) := regular (1-p) - (log 2-11/72) - log (1-p)/2

def third (p y : ℝ) :=
  -p*y/12-1/12-p*y^2/24-5*y/48+p*y^3/4-y^2/12

set_option maxHeartbeats 1500000 in
lemma bulk_identity (p y : ℝ) :
    bulk p y = p^3*third p y +
    (1+p*y)*(1-p)/6*(remLog p (-y) 0-remLog p y 0-remLog p (-1) 0) -
    (1+p*y)*p/2*remLog p y 0 -
    (p*y+2*(p*y)^2)/2*remLog p (-1/2) 0 := by
  simp only [bulk,third,remLog,quad,mul_zero,add_zero,mul_neg,mul_one,← sub_eq_add_neg,
    ← mul_div_assoc]
  ring_nf

variable {ι : Type} {l : Filter ι}
theorem bulk_limit {p y W : ι → ℝ} (hp : Tendsto p l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hw : Tendsto (fun i => W i*p i^3) l (𝓝 0)) :
    Tendsto (fun i => W i*bulk (p i) (y i) + tiny (p i)) l (𝓝 0) := by
  have t : ContinuousAt tiny 0 := by
    unfold tiny regular
    fun_prop (disch := norm_num)
  have tz : tiny 0 = 0 := by norm_num [tiny,regular]; ring
  have c : ContinuousAt (fun z : ℝ × ℝ => third z.1 z.2) (0,0) := by unfold third; fun_prop
  have w := hw.mul (c.tendsto.comp (hp.prodMk_nhds hy))
  have z := tendsto_const_nhds (f := l) (x := (0:ℝ))
  have o := tendsto_const_nhds (f := l) (x := (1:ℝ))
  have a := log_small hp hw hy.neg z
  have b := log_small hp hw hy z
  have d := log_small hp hw o.neg z
  have e := log_small hp hw (o.neg.div_const 2) z
  have x := hp.mul hy
  have u := ((((w.add ((((o.add x).mul (o.sub hp)).div_const 6).mul ((a.sub b).sub d))).sub
    ((((o.add x).mul hp).div_const 2).mul b)).sub
      (((x.add ((x.pow 2).const_mul 2)).div_const 2).mul e)).add (t.tendsto.comp hp))
  simp only [Function.comp_apply,tz,zero_mul,mul_zero,add_zero,sub_zero] at u
  refine u.congr' ?_
  filter_upwards with i
  rw [bulk_identity]
  ring

def pack (N H : ℝ) (I : ℕ) :=
  let B := N*(N-1)/6
  let z := N*H/6
  (I:ℝ)*log (B*(N-2)) - log I.factorial + 3*(fallLog z I - I*log B) +
    (N+1)*SecondOrder.f (I/B) + g (I/B)

lemma partial_eq {I : ℕ} (hn : (2:ℝ) < n) (hf : (0:ℝ) < f)
    (eq : (n:ℝ)*f/6 + I = blockBound n) :
    partialFormula n I = exp (pack n f I) := by
  let B := blockBound n
  let z := (n:ℝ)*f/6
  change z + I = B at eq
  have hz : 0 < z := by unfold z; positivity
  have hi : (I:ℝ) < B := by linarith
  have hb : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) I]
  have hq : (I:ℝ)/B < 1 := (div_lt_one hb).mpr hi
  have ht : (n.choose 3:ℝ) = B*((n:ℝ)-2) := by
    rw [Partial.Loop.choose_three (by exact_mod_cast hn)]
    unfold B blockBound
    ring
  have hw : fallLog z I = log (Gamma (B+1)) - log (Gamma (B-I+1)) := by
    rw [← Analysis.Telescoping.log_falling _ hi, ← sum_range_reflect (fun i => log (B-i))]
    apply sum_congr rfl
    intro i h
    rw [Nat.cast_sub (by have := mem_range.mp h; omega),Nat.cast_sub
      (by have := mem_range.mp h; omega),Nat.cast_one]
    congr 1
    linarith
  have hp := Gamma_pos_of_pos (show 0 < B+1 by positivity)
  have hm := Gamma_pos_of_pos (show 0 < B-I+1 by linarith)
  have ht' : 0 < B*((n:ℝ)-2) := mul_pos hb (by linarith)
  have hi' : (0:ℝ) < I.factorial := by positivity
  change 1 / (I.factorial:ℝ) * (n.choose 3:ℝ)^I *
    (Gamma (B+1) / (Gamma (B-I+1)*B^I))^3 *
    exp (((n:ℝ)+1)*PalomarStsV4.fFun (I/B)+PalomarStsV4.gFun (I/B)) = _
  rw [Interop.f_eq,Interop.g_eq (by positivity) hq,ht]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div one_ne_zero hi'.ne',log_one,log_pow,log_pow,log_div hp.ne' (by positivity),
    log_mul hm.ne' (by positivity),log_pow,pack]
  dsimp only
  unfold z at hw
  rw [hw]
  unfold B blockBound
  ring

def reduced (N H I : ℝ) :=
  let p := H/(N-1)
  let q := 1-p
  I*(log (N-2)-log q-2) - N*H/2*log p -
  (log (2*π*I))/2 - log p/2 + (N+1)*SecondOrder.f q + regular q

lemma pack_reduced {N H : ℝ} {I : ℕ} (hn : 2 < N) (hh : 0 < H) (hi : (0:ℝ) < I)
    (e : N*H/6+I = N*(N-1)/6) :
    pack N H I = reduced N H I - remainder I - 3*ratioError (N*H/6) I := by
  let B := N*(N-1)/6
  let z := N*H/6
  change z + I = B at e
  have h : 0 < N := by linarith
  have h1 : 0 < N-1 := by linarith
  have h2 : 0 < N-2 := by linarith
  have hb : 0 < B := by unfold B; positivity
  have hz : 0 < z := by unfold z; positivity
  have hp : H/(N-1) = z/B := by unfold z B; field_simp
  have hq : 1-H/(N-1) = (I:ℝ)/B := by rw [hp]; field_simp; linarith
  have r : 1-(I:ℝ)/B = z/B := by field_simp; linarith
  unfold pack reduced g remainder ratioError stir
  dsimp only
  unfold B z at *
  rw [hq,r,hp,e,log_mul hb.ne' h2.ne',log_div hz.ne' hb.ne',log_div hi.ne' hb.ne',← e]
  ring

def base (N H : ℝ) := mainLog N - N*H/6*log N + H^2/6
def extra (N H : ℝ) := (N-1)*log 2 + N*H/2*(log (N*H)-1) + log (π*(N*H))/2 -
  N*H*log N + H*(H+1)/4
def err (N H : ℝ) :=
  (N-1)^2 * bulk (H/(N-1)) (1/H) + tiny (H/(N-1))

set_option maxHeartbeats 2200000 in
lemma scale (N H I : ℝ) (hn : 2 < N) (hh : 0 < H)
    (e : N*H/6+I = N*(N-1)/6) :
    let p := H/(N-1)
    let x := 1/(N-1)
    err N H = I*(log (1-x)-log (1+x)-log (1-p)) - N*H/2*log (1+x) -
      N*H/6 + H^2/12 + H/4 + (N+1)*(-p/3-p^2/12-log (1-p/2)/2) + N/3 + tiny p := by
  have h : 0 < N-1 := by linarith
  simp only [err,bulk,show H/(N-1)*(1/H) = 1/(N-1) by field_simp]
  rw [show I = N*(N-1)/6-N*H/6 by linarith]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma cancellation (N H I : ℝ) (hn : 2 < N) (hh : 0 < H) (hi : 0 < I)
    (e : N*H/6+I = N*(N-1)/6) :
    reduced N H I + extra N H = base N H + err N H := by
  let p := H/(N-1)
  let x := 1/(N-1)
  have h : 0 < N-1 := by linarith
  have n₀ : 0 < N := by linarith
  have h₂ : 0 < N-2 := by linarith
  have q : 0 < 1-p := by
    unfold p
    rw [sub_pos,div_lt_one h]
    apply lt_of_mul_lt_mul_left _ n₀.le
    linarith
  have li : log (2*π*I) = log π-log 3+log N+log (N-1)+log (1-p) := by
    rw [show 2*π*I = π/3*N*(N-1)*(1-p) by
      unfold p; rw [show I = N*(N-1)/6-N*H/6 by linarith]; field_simp; ring,
      log_mul (by positivity) q.ne',log_mul (by positivity) h.ne',
      log_mul (by positivity) n₀.ne',log_div (by positivity) (by norm_num)]
  have la : log (1-x) = log (N-2)-log (N-1) := by
    rw [← log_div h₂.ne' h.ne',show 1-x = (N-2)/(N-1) by unfold x; field_simp; ring]
  have lb : log (1+x) = log N-log (N-1) := by
    rw [← log_div n₀.ne' h.ne',show 1+x = N/(N-1) by unfold x; field_simp; ring]
  have lf : SecondOrder.f (1-p) = 5/12-log 2/2-p/3-p^2/12-log (1-p/2)/2 := by
    rw [SecondOrder.f,show 1+(1-p) = 2*(1-p/2) by ring,log_mul (by norm_num) (by linarith)]
    ring
  rw [scale N H I hn hh e]
  simp only [reduced,base,extra,mainLog,tiny]
  unfold p x at *
  rw [li,la,lb,lf,log_mul pi_pos.ne' (by positivity),log_mul n₀.ne' hh.ne',
    show log (H/(N-1)) = log H - log (N-1) by exact log_div hh.ne' h.ne',
    show I = N*(N-1)/6 - N*H/6 by linarith]
  ring

def coeff (n f : ℕ) : ℝ := 2^(n-1) * ((n*f).doubleFactorial:ℝ) / (n:ℝ)^(n*f) *
  exp ((f:ℝ)*(f+1)/4)

lemma coeff_log (hn : 0 < n) (hf : 0 < f) (he : Even (n*f)) :
    coeff n f = exp (extra n f + remainder (n*f/2)) := by
  have c := Nat.mul_div_cancel' he.two_dvd
  have h : 0 < n*f/2 := by have := Nat.mul_pos hn hf; omega
  have g := log_even _ h
  rw [c] at g
  have d : (2:ℝ)*↑(n*f/2) = (n:ℝ)*f := by exact_mod_cast c
  rw [d,show (↑(n*f/2):ℝ) = n*(f:ℝ)/2 by linarith] at g
  have := Nat.doubleFactorial_pos (n*f)
  unfold coeff extra
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_exp,log_mul (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,g,Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul]
  ring

def level (n f : ℕ) := (n*(n-1)-n*f)/6
def residual (n f : ℕ) :=
  err n f - remainder (level n f) - 3*ratioError ((n:ℝ)*f/6) (level n f) + remainder (n*f/2)

lemma indices (hn : 4 ≤ n) (hf : 1 ≤ f) (hs : 2*f ≤ n-1) (hd : DivReg n f) :
    Even (n*f) ∧ (n:ℝ)*f/6+level n f = blockBound n ∧ n ≤ 6*level n f := by
  have a := hd.2
  have b := (Nat.even_mul_pred_self n).two_dvd
  have h : n*f ≤ n*(n-1) := Nat.mul_le_mul_left _ (by omega)
  have e : 6*level n f + n*f = n*(n-1) := by unfold level; omega
  refine ⟨Nat.even_iff.mpr (by omega),?_,?_⟩
  · have c : (6:ℝ)*level n f+n*(f:ℝ) = n*((n:ℝ)-1) := by
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n)]
      exact_mod_cast e
    unfold blockBound
    linarith
  have := Nat.mul_le_mul_left n (show 1+f ≤ n-1 by omega)
  nlinarith

theorem evaluated {θ : ℝ} (hn : 4 ≤ n) (hf : 1 ≤ f) (hs : 2*f ≤ n-1) (hd : DivReg n f)
    (a : (PalomarStsV4.partialStsCount n (level n f):ℝ) = partialFormula n (level n f) * exp θ) :
    (PalomarStsV4.partialStsCount n (level n f):ℝ)*coeff n f = calAReg n f * exp (residual n f + θ) := by
  obtain ⟨he,e,b⟩ := indices hn hf hs hd
  have u : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have v : (0:ℝ) < f := by positivity
  have w : (0:ℝ) < level n f := by exact_mod_cast (show 0 < level n f by omega)
  rw [a,partial_eq u v e,pack_reduced u v w e,coeff_log (by omega) hf he,
    ← exp_add,← exp_add,calAReg,← exp_add,residual]
  congr 1
  have c := cancellation n f (level n f) u v w e
  unfold base at c
  linarith
end Evaluation

section Uniform
variable {ι : Type} {l : Filter ι} {n f : ι → ℕ}

lemma sparse_range (hn : Tendsto n l atTop) (hf : ∀ᶠ i in l, 1 ≤ f i)
    (hs : Tendsto (fun i => (f i:ℝ)^3/n i) l (𝓝 0)) :
    ∀ᶠ i in l, 64 ≤ n i ∧ 1 ≤ f i ∧ 2*f i ≤ n i-1 ∧ f i^3 ≤ n i ∧ 512*f i ≤ n i := by
  filter_upwards [hn.eventually (eventually_ge_atTop 64),hf,
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/512))] with i a b c
  have e := (div_lt_iff₀ (by positivity : (0:ℝ) < n i)).mp c
  have j : 512*f i^3 ≤ n i := by exact_mod_cast (show 512*(f i:ℝ)^3 ≤ n i by linarith)
  have := le_self_pow₀ b (by decide : 3 ≠ 0)
  exact ⟨a,b,by omega,by omega,by omega⟩

lemma div_even {n f : ℕ} (d : DivReg n f) : Even (n*f) := by
  have := d.2
  have := (Nat.even_mul_pred_self n).two_dvd
  rw [Nat.even_iff]
  omega

lemma factor_limit {A B δ : ι → ℝ} (t : Tendsto δ l (𝓝 0))
    (h : ∀ᶠ i in l, 0 < B i ∧ ∃ e, |e| ≤ δ i ∧ A i = B i*exp e) :
    Tendsto (fun i => A i/B i) l (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (exp_zero_limit (show Tendsto (fun i => -δ i) l (𝓝 0) by simpa using t.neg))
    (exp_zero_limit t)
  all_goals
    filter_upwards [h] with i ⟨p,e,b,a⟩
    rw [a,mul_div_cancel_left₀ _ p.ne',exp_le_exp]
    first | exact (abs_le.mp b).1 | exact (abs_le.mp b).2

open Evaluation
open StsV4.Ledger (ratio_bound)
/-- The cubic Taylor error is controlled by m²p³ = f³/(n-1). -/
lemma residual_limit (hn : Tendsto n l atTop) (hf : Tendsto (fun i => (f i:ℝ)) l atTop)
    (hs : Tendsto (fun i => (f i:ℝ)^3/n i) l (𝓝 0))
    (hd : ∀ᶠ i in l, DivReg (n i) (f i)) :
    Tendsto (fun i => residual (n i) (f i)) l (𝓝 0) := by
  have pos : ∀ᶠ i in l, 1 ≤ f i :=
    (hf.eventually (eventually_ge_atTop 1)).mono fun i h => by exact_mod_cast h
  have u := sparse_range hn pos hs
  have y : Tendsto (fun i => 1/(f i:ℝ)) l (𝓝 0) := by
    simpa [Pi.inv_def] using hf.inv_tendsto_atTop
  have v : Tendsto (fun i => (f i:ℝ)^3/((n i:ℝ)-1)) l (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun i => 2*((f i:ℝ)^3/n i)) l (𝓝 0)
      by simpa using hs.const_mul 2)
    · filter_upwards [u] with i a
      have : (1:ℝ) < n i := by exact_mod_cast (show 1 < n i by have := a.1; omega)
      exact div_nonneg (by positivity) (by linarith)
    filter_upwards [u] with i a
    have r : (2:ℝ) ≤ n i := by exact_mod_cast (show 2 ≤ n i by have := a.1; omega)
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (f i:ℝ)^3)]
  have p : Tendsto (fun i => (f i:ℝ)/((n i:ℝ)-1)) l (𝓝 0) := by
    have a := v.mul (y.pow 2)
    rw [zero_mul] at a
    apply a.congr'
    filter_upwards [u] with i ⟨a,b,_⟩
    have : (1:ℝ) < n i := by exact_mod_cast (show 1 < n i by omega)
    have : 0 < (n i:ℝ)-1 := by linarith
    field_simp
  have w : Tendsto (fun i => ((n i:ℝ)-1)^2*((f i:ℝ)/((n i:ℝ)-1))^3) l (𝓝 0) := by
    apply v.congr'
    filter_upwards [u] with i ⟨a,_⟩
    have : (1:ℝ) < n i := by exact_mod_cast (show 1 < n i by omega)
    have : 0 < (n i:ℝ)-1 := by linarith
    field_simp
  have r := bulk_limit p y w
  have i₀ : Tendsto (fun i => level (n i) (f i)) l atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [u,hd,hn.eventually (eventually_ge_atTop (6*k))] with i ⟨a,b,c,_⟩ d e
    have := (indices (by omega : 4 ≤ n i) b c d).2.2
    omega
  have j : Tendsto (fun i => n i*f i/2) l atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [pos,hn.eventually (eventually_ge_atTop (2*k))] with i a b
    have := Nat.le_mul_of_pos_right (n i) a
    omega
  have z : Tendsto (fun i => 4*((n i:ℝ)*f i/6)) l atTop := by
    apply tendsto_atTop_mono' l _ (tendsto_natCast_atTop_atTop.comp hn)
    filter_upwards [hf.eventually (eventually_ge_atTop 2)] with i a
    change (n i:ℝ) ≤ _
    nlinarith [Nat.cast_nonneg (α := ℝ) (n i)]
  have b : Tendsto (fun i => StsV4.Ledger.ratioError ((n i:ℝ)*f i/6) (level (n i) (f i)))
      l (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop z)
    all_goals
      filter_upwards [u] with i ⟨a,b,_⟩
      have t := ratio_bound (by positivity : (0:ℝ) < (n i:ℝ)*f i/6) (level (n i) (f i))
      first | exact t.1 | exact t.2
  simpa [Evaluation.residual,err,Function.comp_def] using
    ((r.sub (remainder_limit.comp i₀)).sub (b.const_mul 3)).add (remainder_limit.comp j)

def packingTerm (n f : ℕ) : ℝ := partialStsCount n (level n f)*coeff n f

theorem thm_1_3_b {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, DivReg (n i) (f i) ∧ (n i:ℝ)^κ ≤ f i ∧
      (f i:ℝ) ≤ (n i:ℝ)^(1/3-ε)) :
    Tendsto (fun i => calAReg (n i) (f i)/packingTerm (n i) (f i)) l (𝓝 1) := by
  have t := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn
  have hf : Tendsto (fun i => (f i:ℝ)) l atTop :=
    tendsto_atTop_mono' l (h.mono fun _ a => a.2.1) ((tendsto_rpow_atTop hk).comp t)
  have hs := cube_small (by linarith : (1:ℝ)/3-ε < 1/3) hn (h.mono fun _ a => a.2.2)
  have r := residual_limit hn hf hs (h.mono fun _ a => a.1)
  have u := sparse_range hn (f := f)
    ((hf.eventually (eventually_ge_atTop 1)).mono fun i a => by exact_mod_cast a) hs
  obtain ⟨C,N₀,main⟩ := StsV4.Partial.Theorem12.main_thm_1_2_count
    (lt_min hk (by norm_num : (0:ℝ) < 1/2)) (by exact (min_le_right _ _).trans_lt (by norm_num))
  have z : Tendsto (fun i => C*log (n i)/n i) l (𝓝 0) := by
    simpa [Function.comp_def,← mul_div_assoc] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t).const_mul C)
  have v : Tendsto (fun i => packingTerm (n i) (f i)/calAReg (n i) (f i)) l (𝓝 1) := by
    apply factor_limit (show Tendsto (fun i => |residual (n i) (f i)| + C*log (n i)/n i)
      l (𝓝 0) by simpa using r.abs.add z)
    filter_upwards [u,h,hn.eventually (eventually_ge_atTop N₀)] with i ⟨a,b,c,_⟩ ⟨d,s,_⟩ g
    have e := (indices (by omega : 4 ≤ n i) b c d).2.1
    have np : (1:ℝ) < n i := by exact_mod_cast (by omega : 1 < n i)
    have bp : 0 < blockBound (n i) := by unfold blockBound; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    have q : (level (n i) (f i):ℝ) < blockBound (n i) := by
      linarith [show 0 < (n i:ℝ)*f i by positivity]
    have j : (n i:ℝ)^(min κ (1/2)) ≤ (n i:ℝ)*(1-level (n i) (f i)/blockBound (n i)) := by
      apply ((Real.rpow_le_rpow_of_exponent_le np.le (min_le_left _ _)).trans s).trans
      field_simp
      unfold blockBound at *
      nlinarith [congrArg (fun x : ℝ => (n i:ℝ)*x) e,show 0 < (n i:ℝ)*f i by positivity]
    obtain ⟨θ,θb,θe⟩ := main _ g _ q j
    exact ⟨exp_pos _,Evaluation.residual (n i) (f i)+θ,(abs_add_le _ θ).trans (by gcongr),evaluated (by omega) b c d θe⟩
  simpa [Pi.inv_def] using v.inv₀ one_ne_zero
end Uniform

def exceptional (n f : ℕ) (ε : ℝ) :=
  (↑(univ.filter (fun G : Reg n f => ε*n < t₃ G.val)).card:ℝ) / graphCount n f

theorem thm_1_3_c_markov (hn : 64 ≤ n) (hf : 1 ≤ f) (hs : f^3 ≤ n) {ε : ℝ} (e : 0 < ε) :
    exceptional n f ε ≤ (4/3)*(f:ℝ)^3/(n*ε) := by
  let S := univ.filter (fun G : Reg n f => ε*n < t₃ G.val)
  have a : ∑ _G ∈ S, ε*n ≤ ∑ G : Reg n f, t₃ G.val :=
    (sum_le_sum (fun G m => (mem_filter.mp m).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => t₃_nonneg _))
  rw [sum_const,nsmul_eq_mul] at a
  rw [le_div_iff₀ (by positivity),exceptional,div_mul_eq_mul_div,mul_comm (n:ℝ)]
  apply le_trans _ (mean_triangles hn hf hs)
  exact div_le_div_of_nonneg_right a (by positivity)

lemma no_triangle_factor {G : Graph n} {δ : ℝ}
    (a : |(tdCount Gᶜ:ℝ)/(calAReg n f * exp (-t₃ G/n)) - 1| ≤ δ) :
    |(tdCount Gᶜ:ℝ)/calAReg n f - 1| ≤ δ + t₃ G/n := by
  let x := t₃ G/n
  have p : 0 ≤ x := div_nonneg (t₃_nonneg _) (by positivity)
  have u : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have v := add_one_le_exp (-x)
  rw [neg_div,← div_div] at a
  have w := mul_le_mul_of_nonneg_right a (exp_pos (-x)).le
  rw [← abs_of_pos (exp_pos (-x)),← abs_mul,abs_of_pos (exp_pos (-x)),sub_mul,
    div_mul_cancel₀ _ (exp_pos (-x)).ne',one_mul] at w
  have d := (abs_nonneg _).trans a
  apply le_trans (abs_sub_le _ (exp (-x)) _)
  exact add_le_add (w.trans (mul_le_of_le_one_right d u)) (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma graph_positive (hn : 1 ≤ n) (hf : 1 ≤ f) (he : Even (n*f)) (hs : 512*f ≤ n) :
    0 < graphCount n f := by
  obtain ⟨θ,_,e⟩ := mckay_wormald_bound hn hf he hs
  exact_mod_cast (show (0:ℝ) < graphCount n f by rw [e]; exact mul_pos (graphTerm_pos ..) (exp_pos _))

lemma mean_small_bound {δ : ℝ} (hn : 64 ≤ n) (hf : 1 ≤ f) (hs : f^3 ≤ n)
    (hp : 0 < graphCount n f)
    (h : ∀ G : Reg n f, |(tdCount G.valᶜ:ℝ)/(calAReg n f * exp (-t₃ G.val/n)) - 1| ≤ δ) :
    |meanTD n f/calAReg n f - 1| ≤ δ + 4/3*(f:ℝ)^3/n := by
  have s := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum fun G _ => no_triangle_factor (h G))
  rw [sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,
    ← Nat.card_eq_fintype_card] at s
  have t := mean_triangles hn hf hs
  unfold meanTriangles at t
  have p : (0:ℝ) < graphCount n f := by positivity
  rw [meanTD,div_right_comm,div_sub_one p.ne',abs_div,abs_of_pos p,div_le_iff₀ p,add_mul,mul_comm δ]
  apply s.trans
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ p).mp t) (by positivity)

/-- The host-count input used here only needs regular forbidden graphs. -/
structure RegularInput : Prop where
  bound : ∀ α : ℝ, 0 ≤ α → α < 1/200 →
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n f, 0 < n → DivReg n f →
    (f:ℝ) ≤ (n:ℝ)^α → ∀ G : Graph n, Regular G f →
      |(tdCount Gᶜ:ℝ)/(calAReg n f * exp (-t₃ G/n)) - 1| ≤ δ n

theorem RegularInput.ofMainII (M : MainII) : RegularInput :=
  ⟨fun _ a b => cor_1_2_regular M a b⟩

section Limits
variable {ι : Type} {l : Filter ι} {n f : ι → ℕ}

theorem thm_1_3_c (M : RegularInput) {α : ℝ} (a : 0 ≤ α) (b : α < 1/200)
    (hn : Tendsto n l atTop) {ε : ι → ℝ} (e : Tendsto ε l (𝓝 0))
    (G : ∀ i, Graph (n i))
    (h : ∀ᶠ i in l, DivReg (n i) (f i) ∧ (f i:ℝ) ≤ (n i:ℝ)^α ∧
      Regular (G i) (f i) ∧ t₃ (G i) ≤ ε i*n i) :
    Tendsto (fun i => tdCount (G i)ᶜ/calAReg (n i) (f i)) l (𝓝 1) := by
  obtain ⟨δ,t,u⟩ := M.bound α a b
  apply tends_one (show Tendsto (fun i => δ (n i)+ε i) l (𝓝 0) by simpa using (t.comp hn).add e)
  filter_upwards [hn.eventually (eventually_gt_atTop 0),h] with i p ⟨d,s,g,w⟩
  exact (no_triangle_factor (u _ _ p d s _ g)).trans
    (by gcongr; exact (div_le_iff₀ (by positivity : (0:ℝ) < n i)).mpr w)

theorem thm_1_3_c_typical {α : ℝ} (a : α < 1/200) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, 1 ≤ f i ∧ (f i:ℝ) ≤ (n i:ℝ)^α) :
    Tendsto (fun i => exceptional (n i) (f i) ((n i:ℝ)^(-(1:ℝ)/2))) l (𝓝 0) := by
  have s := h.mono fun _ e => e.2
  have v := sparse_range hn (h.mono fun _ e => e.1) (cube_small (by linarith : α < 1/3) hn s)
  have t := power_small (by linarith : 3*α < 1/2) hn s
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold exceptional; positivity) _
    (show Tendsto (fun i => 4/3*((f i:ℝ)^3/(n i:ℝ)^((1:ℝ)/2))) l (𝓝 0) by
      simpa using t.const_mul (4/3))
  filter_upwards [v] with i ⟨u,p,_,r,_⟩
  apply (thm_1_3_c_markov u p r (by positivity)).trans
  rw [← mul_div_assoc,show (n i:ℝ)*(n i:ℝ)^(-(1:ℝ)/2) = (n i:ℝ)^((1:ℝ)/2) by
    have eq := Real.rpow_add (by positivity : 0 < (n i:ℝ)) 1 (-(1:ℝ)/2)
    rw [Real.rpow_one,show (1:ℝ)+ -1/2 = 1/2 by norm_num] at eq
    exact eq.symm]

theorem mean_small (M : RegularInput) {α : ℝ} (a : 0 ≤ α) (b : α < 1/200)
    (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, DivReg (n i) (f i) ∧ 1 ≤ f i ∧ (f i:ℝ) ≤ (n i:ℝ)^α) :
    Tendsto (fun i => meanTD (n i) (f i)/calAReg (n i) (f i)) l (𝓝 1) := by
  obtain ⟨δ,t,u⟩ := M.bound α a b
  have s := cube_small (by linarith : α < 1/3) hn (h.mono fun _ e => e.2.2)
  have v := sparse_range hn (h.mono fun _ e => e.2.1) s
  apply tends_one (show Tendsto (fun i => δ (n i)+4/3*(f i:ℝ)^3/n i) l (𝓝 0)
    by simpa [← mul_div_assoc] using (t.comp hn).add (s.const_mul (4/3)))
  filter_upwards [h,v] with i ⟨d,p,r⟩ ⟨m,_,_,c,j⟩
  exact mean_small_bound m p c (graph_positive (by omega) p (div_even d) j)
    (fun G => u _ _ (by omega) d r G.val G.property)
end Limits

/-- The constant-list specialization of the numerator in Section 11. -/
def pinTerm (n f : ℕ) : ℝ :=
  (partialStsCount n (Evaluation.level n f):ℝ) * 2^(n-1) *
    (n*f).factorial / ((n:ℝ)^(n*f) * (f.factorial:ℝ)^n) * exp (((f:ℝ)+1)/4)

structure Pinning : Prop where
  constant : ∀ {ι : Type} {l : Filter ι} {n f : ι → ℕ} {κ ε : ℝ},
    0 < κ → 0 < ε → Tendsto n l atTop →
    (∀ᶠ i in l, DivReg (n i) (f i) ∧ (n i:ℝ)^κ ≤ f i ∧ (f i:ℝ) ≤ (n i:ℝ)^(1/3-ε)) →
    Tendsto (fun i => numerator (n i) (f i)/pinTerm (n i) (f i)) l (𝓝 1)

theorem quotient_identity (hn : 0 < n) (he : Even (n*f)) :
    pinTerm n f = packingTerm n f * graphTerm n f := by
  unfold pinTerm packingTerm graphTerm Evaluation.coeff
  rw [StsV4.Ledger.even_double _ he]
  push_cast
  rw [show ((f:ℝ)+1)/4 = (f:ℝ)*(f+1)/4 + -((f:ℝ)^2-1)/4 by ring,exp_add]
  field_simp

theorem mean_large (P : Pinning) {ι : Type} {l : Filter ι} {n f : ι → ℕ}
    {κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, DivReg (n i) (f i) ∧ (n i:ℝ)^κ ≤ f i ∧
      (f i:ℝ) ≤ (n i:ℝ)^(1/3-ε)) :
    Tendsto (fun i => meanTD (n i) (f i)/calAReg (n i) (f i)) l (𝓝 1) := by
  have s := cube_small (by linarith : (1:ℝ)/3-ε < 1/3) hn (h.mono fun _ a => a.2.2)
  have a : ∀ᶠ i in l, 1 ≤ n i ∧ 1 ≤ f i ∧ Even (n i*f i) := by
    filter_upwards [h,hn.eventually (eventually_ge_atTop 1)] with i ⟨d,b,_⟩ e
    exact ⟨e,by exact_mod_cast (Real.one_le_rpow (by exact_mod_cast e) hk.le).trans b,div_even d⟩
  have t := ((P.constant hk he hn h).div (mckay_wormald a s) one_ne_zero).div
    (thm_1_3_b hk he hn h) one_ne_zero
  rw [div_one,div_one] at t
  apply t.congr'
  have nz := (thm_1_3_b hk he hn h).eventually_ne one_ne_zero
  filter_upwards [a,nz] with i ⟨u,_,d⟩ v
  simp only [Pi.div_apply]
  rw [mean_quotient,quotient_identity u d]
  have g := graphTerm_pos (n i) (f i)
  have p : packingTerm (n i) (f i) ≠ 0 := by
    intro z
    exact v (by rw [z,div_zero])
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  rw [show ∀ a b c d e : ℝ, a*(b⁻¹*c⁻¹)*(d⁻¹*c)*(e⁻¹*b) =
    a*d⁻¹*e⁻¹*(b⁻¹*b)*(c⁻¹*c) by intros; ring,inv_mul_cancel₀ p,inv_mul_cancel₀ g.ne',mul_one,mul_one]

theorem thm_1_3_a (M : RegularInput) (P : Pinning) {ι : Type} {l : Filter ι} {n f : ι → ℕ}
    {ε : ℝ} (he : 0 < ε) (hn : Tendsto n l atTop)
    (h : ∀ᶠ i in l, DivReg (n i) (f i) ∧ 1 ≤ f i ∧ (f i:ℝ) ≤ (n i:ℝ)^(1/3-ε)) :
    Tendsto (fun i => meanTD (n i) (f i)/calAReg (n i) (f i)) l (𝓝 1) := by
  let S := {i | (f i:ℝ) ≤ (n i:ℝ)^((1:ℝ)/400)}
  have split : l ⊓ 𝓟 S ⊔ l ⊓ 𝓟 Sᶜ = l := by rw [← inf_sup_left,sup_principal]; simp
  rw [← split,tendsto_sup]
  constructor
  · apply mean_small M (α := 1/400) (by norm_num) (by norm_num) (hn.mono_left inf_le_left)
    rw [eventually_inf_principal]
    exact h.mono fun i a m => ⟨a.1,a.2.1,m⟩
  apply mean_large P (κ := 1/400) (by norm_num) he (hn.mono_left inf_le_left)
  rw [eventually_inf_principal]
  exact h.mono fun i a m => ⟨a.1,le_of_not_ge m,a.2.2⟩


/-- In the constant-list fibre the level is forced, even before taking limits. -/
theorem omega_size (Q : omegaReg n f) : Q.val.card = Evaluation.level n f := by
  have r : Regular (covered Q.val) (n-1-f) := by
    intro x
    have h := Q.property.2 x
    unfold deg at h
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] at h
    rw [deg,covered,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
      SimpleGraph.degree_compl,Fintype.card_fin,h]
  have e := (vol_covered Q.property.1).symm.trans (vol_reg r)
  rw [Nat.mul_sub] at e
  unfold Evaluation.level
  omega

theorem numerator_degreeProb (n f : ℕ) :
    PalomarStsV4.degreeProb n (Evaluation.level n f) (fun _ => f) =
      numerator n f / (partialStsCount n (Evaluation.level n f):ℝ) := by
  let T := {P : PalomarStsV4.PartialSTS n (Evaluation.level n f) //
    ∀ x, PalomarStsV4.leaveDeg P.val x = f}
  have eq (Q : Blocks n) (x : Fin n) : PalomarStsV4.leaveDeg Q x = deg (leaveGraph Q) x := by
    rw [PalomarStsV4.leaveDeg,deg,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
  let a : omegaReg n f → T := fun Q => ⟨⟨Q.val,Q.property.1,omega_size Q⟩,fun x =>
    (eq Q.val x).trans (Q.property.2 x)⟩
  have b : Function.Bijective a := by
    constructor
    · intro A B e
      exact Subtype.ext (congrArg (fun w : T => w.val.val) e)
    rintro ⟨⟨Q,p,_⟩,e⟩
    exact ⟨⟨Q,p,fun x => (eq Q x).symm.trans (e x)⟩,rfl⟩
  unfold PalomarStsV4.degreeProb numerator
  rw [Nat.card_congr (Equiv.ofBijective a b)]

/-- The algebraic consistency check at the end of Section 11. -/
theorem irregular_exponent (h v : ℝ) (hh : h ≠ 0) :
    (h+1)/4-v/4-v^2/(4*h^2)+((h+v/h)^2-1)/4 = (h+v+h^2)/4 := by
  field_simp
  ring

#print axioms Switch.total_bound
#print axioms Evaluation.bulk_limit
#print axioms mean_exact
#print axioms mean_quotient
#print axioms omega_size
#print axioms numerator_degreeProb
#print axioms Switch.switch_count
#print axioms mean_triangles
#print axioms Evaluation.evaluated
#print axioms residual_limit
#print axioms thm_1_3_b
#print axioms thm_1_3_c_markov
#print axioms thm_1_3_c
#print axioms thm_1_3_c_typical
#print axioms RegularInput.ofMainII
#print axioms mean_small
#print axioms quotient_identity
#print axioms mean_large
#print axioms thm_1_3_a
#print axioms irregular_exponent
end TdHost
end
end
