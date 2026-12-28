module

public import TdHost.Palettes.Tuples

/-!
James Kurz (james.kurz@gmail.com, ORCID 0009-0005-1784-7675), Independent Researcher.
The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs, §6.
-/

@[expose] public section
noncomputable section
namespace TdHost.Palettes

open StsV4 StsV4.Colour StsV4.Colour.Palette Finset Real
open scoped Classical

open Filter Topology Prob.Finite
open StsV4.Colour.Disjoint (Tuples)

variable {α : Type} {l : Filter α} {n k q : α → ℕ} {C : ℕ}

/-- The power law from Proposition 6.5 implies the range used by the finite bounds. -/
theorem power_range {κ c : ℝ} (hκ : 0 < κ) (hu : κ < 1/100) (hc : 0 < c)
    (hn : Tendsto n l atTop)
    (h : ∀ᶠ a in l, (n a:ℝ)^κ / c ≤ k a ∧ (k a:ℝ) ≤ c * (n a:ℝ)^κ) :
    Tendsto k l atTop ∧ ∀ᶠ a in l, k a ^ 100 ≤ n a := by
  have t : Tendsto (fun a => (n a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have a : Tendsto (fun a => (n a:ℝ)^κ) l atTop := (tendsto_rpow_atTop hκ).comp t
  have b : Tendsto (fun a => (n a:ℝ)^(1-κ*100)) l atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1-κ*100)).comp t
  constructor
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [h,a.eventually (eventually_ge_atTop (m*c))] with i hi he
    exact_mod_cast ((le_div_iff₀ hc).mpr he).trans hi.1
  · filter_upwards [h,b.eventually (eventually_ge_atTop (c^100)),
      t.eventually (eventually_gt_atTop 0)] with i hi he hp
    have : (k i:ℝ)^100 ≤ n i := by
      calc
        _ ≤ (c*(n i:ℝ)^κ)^100 := pow_le_pow_left₀ (by positivity) hi.2 _
        _ = c^100*(n i:ℝ)^(κ*100) := by
          rw [mul_pow,← Real.rpow_mul_natCast hp.le]; norm_num
        _ ≤ (n i:ℝ)^(1-κ*100)*(n i:ℝ)^(κ*100) := by gcongr
        _ = _ := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    exact_mod_cast this

variable {d : ∀ a, Fin (q a) → Fin (n a) → ℕ}
  {G : ∀ a, SimpleGraph (Fin (n a))} {H : ∀ a, Finset (Fin (n a))}
  {i j : ∀ a, Fin (q a)} {P R : ∀ a, Fin (n a) → Finset (Fin (k a))}

theorem tuples_eventually (hk : Tendsto k l atTop)
    (hs : ∀ᶠ a in l, TupleSystem (d a) (G a) (H a) (k a) C ∧ k a ^ 100 ≤ n a) :
    ∀ᶠ a in l, Nonempty (Tuples (d a) (G a)) := by
  filter_upwards [hs,hk.eventually (eventually_ge_atTop 152),
    hk.eventually (eventually_ge_atTop (C+3))] with a ha b c
  exact tuples_exist ha.1 b c (by simpa using ha.2)

theorem tuple_in_probability (hk : Tendsto k l atTop)
    (hs : ∀ᶠ a in l, TupleSystem (d a) (G a) (H a) (k a) C ∧ k a ^ 100 ≤ n a)
    (hp : ∀ᶠ a in l, PaletteAt (d a) (H a) C (i a) (P a)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun a => uProb (fun t : Tuples (d a) (G a) =>
      ε ≤ |normalized (d a) (G a) (i a) (P a) t - 1|)) l (𝓝 0) := by
  have t : Tendsto (fun a => (k a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have b : Tendsto (fun a => (2:ℝ)/k a) l (𝓝 0) := tendsto_const_nhds.div_atTop t
  have r := b.div_const (ε^2)
  rw [zero_div] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
  · exact Eventually.of_forall fun _ => by rw [prob_card]; positivity
  filter_upwards [hs,hp,hk.eventually (eventually_ge_atTop 152),
    hk.eventually (eventually_ge_atTop (C+3))] with a ha pa u v
  exact (tuple_deviation ha.1 u v (by simpa using ha.2) pa).2 ε he

theorem tuple_limits (hk : Tendsto k l atTop)
    (hs : ∀ᶠ a in l, TupleSystem (d a) (G a) (H a) (k a) C ∧ k a ^ 100 ≤ n a)
    (hp : ∀ᶠ a in l, PaletteAt (d a) (H a) C (i a) (P a))
    (hr : ∀ᶠ a in l, PaletteAt (d a) (H a) C (j a) (R a))
    (hne : ∀ᶠ a in l, i a ≠ j a) :
    let f := fun a => normalized (d a) (G a) (i a) (P a)
    let g := fun a => normalized (d a) (G a) (j a) (R a)
    Tendsto (fun a => uExp (fun t => f a t * g a t)) l (𝓝 1) ∧
    Tendsto (fun a => uExp (fun t => f a t ^ 2 * g a t ^ 2)) l (𝓝 1) := by
  have t : Tendsto (fun a => (k a:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have b : Tendsto (fun a => (1:ℝ)/k a) l (𝓝 0) := tendsto_const_nhds.div_atTop t
  have r := b.sqrt.const_mul 36
  rw [Real.sqrt_zero,mul_zero] at r
  dsimp only
  constructor <;> apply tendsto_iff_dist_tendsto_zero.mpr <;>
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
      (Eventually.of_forall fun _ => dist_nonneg)
  all_goals
    filter_upwards [hs,hp,hr,hne,hk.eventually (eventually_ge_atTop 152),
      hk.eventually (eventually_ge_atTop (C+3))] with a ha pa ra ne u v
    rw [Real.dist_eq]
    have m := tuple_moments ha.1 u v (by simpa using ha.2) pa ra ne
    first | exact m.1 | exact m.2

end TdHost.Palettes
end
end
