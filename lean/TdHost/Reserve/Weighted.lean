module

public import TdHost.Reserve.Reindex

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs.
-/

@[expose] public section
noncomputable section
namespace TdHost.Reserve.Return
open Finset StsV4
open scoped Classical


open Three.TwoReserves (Blocks Big Nice hit old_big enlarge_big covered nice_of_good good_of_nice
  big_block big_pair big_iff link_no_big)
variable {n k : ℕ} {F : SimpleGraph (Fin n)} {S R : Finset (Fin n)}
  {B C : Blocks n} {x y z : Fin n}

open Real Colour.Palette
open Three.TwoReserves (fac compare_exp)

def weight (F : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) :=
  exp (((n:ℝ)-k)*fac k -
    (((n:ℝ)-1)*k + ∑ r ∈ S, (forbDeg F r:ℝ))/2*log k +
    (k.choose 2:ℝ)*(log k-log (k-1:ℕ)) + ((k:ℝ)-1)/2*log 2 + ((k:ℝ)-1)/4)

def err (k : ℕ) : ℝ := 10/((k:ℝ)-1)^2

lemma wp (F : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : 0 < weight F k S := exp_pos _

lemma weight_bounds {t : ReservePattern R} (h : Clean F t) (s : Fin k ↪ R)
    {j : ℕ} (r : R.card = k+j) (hr : R.card ≤ 3*k) (hd : PalomarTdHost.IsDivisible F)
    (hm : maxForbDeg F ≤ k) (hk : 152 ≤ k) (hn : k^100 ≤ n-3*k) :
    exp (-err k)*weight F k (chosen s) ≤ (k.factorial:ℝ)^j * meanCol (K F t s) ∧
    (k.factorial:ℝ)^j * meanCol (K F t s) ≤ exp (err k)*weight F k (chosen s) := by
  have a := outside_card R
  obtain ⟨p,q⟩ := log_model (admissible h hd hm hr s) hk (by omega)
  have e : D (K F t s) + k*(2*R.card) + (∑ v ∈ chosen s, forbDeg F v) = k*(n+1) := by
    have b := sum_congr (s₁ := univ) rfl fun i _ => support_size h s i
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul,← Palettes.total_support] at b
    rwa [chosen,sum_image (fun _ _ _ _ eq => s.injective (Subtype.ext eq))]
  have u : (D (K F t s):ℝ) + k*(2*(R.card:ℝ)) + (∑ v ∈ chosen s, (forbDeg F v:ℝ)) =
      k*((n:ℝ)+1) := by exact_mod_cast e
  have v : (Fintype.card (Outside R):ℝ) + R.card = n := by exact_mod_cast a
  have z : (R.card:ℝ) = k+(j:ℝ) := by exact_mod_cast r
  apply compare_exp (wp F k _) (by positivity)
  rw [log_mul (by positivity) p.ne',log_pow,weight,log_exp]
  rw [factorial_model h s (by omega)] at q
  convert q using 2
  unfold fac
  linear_combination
    (log k/2)*u + (log k.factorial - k * log k)*v - log k.factorial*z
  rfl

def small (F : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ u : Enum n k, weight F k u.1 * (stages F u.1 u.1).card

def large (F : SimpleGraph (Fin n)) (k : ℕ) : ℝ :=
  ∑ u : Enum n (3*k), weight F k (lastSet (seq u)) * (stages F (lastSet (seq u)) u.1).card

lemma ordered {r : ℕ} (u : Enum n r) : u.1.card = r := by simpa using (Fintype.card_congr u.2).symm

lemma sum_bounds {α : Type} [Fintype α] (a b : ℝ) (f g : α → ℝ)
    (h : ∀ i, a * f i ≤ g i ∧ g i ≤ b * f i) :
    a * ∑ i, f i ≤ ∑ i, g i ∧ ∑ i, g i ≤ b * ∑ i, f i := by
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (h i).1,sum_le_sum fun i _ => (h i).2⟩

variable (hd : PalomarTdHost.IsDivisible F) (hm : maxForbDeg F ≤ k) (hk : 152 ≤ k)
  (hn : k^100 ≤ n-3*k)
include hd hm hk hn

theorem small_bounds :
    exp (-err k)*small F k ≤ reserveSum F k ∧ reserveSum F k ≤ exp (err k)*small F k := by
  rw [small,reserveSum,regroup]
  apply sum_bounds
  intro u
  rw [stage_count,Nat.cast_sum,mul_sum]
  apply sum_bounds
  intro t
  have b := weight_bounds t.property u.2.toEmbedding (j := 0) (ordered u)
    (by rw [ordered];omega) hd hm hk hn
  rw [show chosen u.2.toEmbedding = u.1 from seq_image u,pow_zero,one_mul] at b
  simp only [summand,← small_count t.property u.2,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right b.1 (by positivity),mul_le_mul_of_nonneg_right b.2 (by positivity)⟩

theorem large_bounds :
    exp (-err k)*large F k ≤ (k.factorial:ℝ)^(2*k)*∑ p : Pattern F (3*k), averagedTerm p ∧
    (k.factorial:ℝ)^(2*k)*(∑ p : Pattern F (3*k), averagedTerm p) ≤ exp (err k)*large F k := by
  rw [large,regroup,mul_sum _ _ ((k.factorial:ℝ)^(2*k))]
  apply sum_bounds
  intro u
  rw [stage_count,Nat.cast_sum,mul_sum,mul_sum _ _ ((k.factorial:ℝ)^(2*k))]
  apply sum_bounds
  intro t
  let p : Pattern F (3*k) := ⟨u.1,u.2,t⟩
  let s : Fin k ↪ u.1 := ⟨fun j => split p (2,j),fun _ _ e => (Prod.mk.inj ((split p).injective e)).2⟩
  have b := weight_bounds t.property s (j := 2*k) (by rw [ordered];omega) (ordered u).le hd hm hk hn
  change exp (-err k)*(weight F k (lastSet (seq u))*_) ≤ _ * (meanCol (K F t.val s) * _) ∧
    _ * (meanCol (K F t.val s)*_) ≤ exp (err k)*(weight F k (lastSet (seq u))*_)
  rw [← large_count (split p) t.val t.property]
  simp only [← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right b.1 (by positivity),mul_le_mul_of_nonneg_right b.2 (by positivity)⟩

#print axioms small_bounds
#print axioms large_bounds

end TdHost.Reserve.Return
end
end
