# The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs

**James Kurz** (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

[Paper (PDF)](paper/paper.pdf) · [Lean statements](lean/TdHostChallenge.lean) · [Lean guide](lean/README.md) · [Zenodo (latest version)](https://doi.org/10.5281/zenodo.25703383) · [Hexagon](https://hexagonmath.org/2612.09921) · [Companion STS repo](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics)

How many ways can you partition the edges of $K_n \setminus F$ into edge-disjoint triangles when $F$ is a sparse forbidden graph with $m$ edges, degrees $a_v$, and $t_3(F)$ triangles? Whenever $K_n \setminus F$ satisfies the necessary divisibility conditions, this paper proves the uniform $(1 + o(1))$ asymptotic formula:

$$\mathrm{TD}(K_n \setminus F) = (1 + o(1)) \sqrt{\frac{3}{2}}\,\mathrm{e}^{19/72}\left(\frac{n}{\mathrm{e}^2}\right)^{n(n-1)/6}\mathrm{e}^{\left(\frac{1}{12} + \frac{\log 2}{2}\right)n}\, n^{-m/3}\exp\!\left(\frac{1}{4n}\sum_v a_v^2 - \frac{m^2}{3n^2} - \frac{t_3(F)}{n}\right),$$

uniformly over all divisible $F$ with $\Delta(F) \le n^\alpha$ for any fixed $\alpha < 1/300$, and up to $\alpha < 1/200$ whenever $\max a_v - \min a_v \le C$ (in particular for regular $F$). Up to $1 + o(1)$, the count depends on $F$ solely through its edge count, degree-square sum, and triangle count. Consequences proved in the same package include the mean over $f$-regular graphs up to $f \le n^{1/3-\varepsilon}$ (Theorem 1.3), containment probabilities for growing sparse partial Steiner triple systems (Corollary 1.4), the asymptotic mean number of parallel classes in a random Steiner triple system $\sqrt{3}\,\mathrm{e}^{1/3}(n/(2\mathrm{e}^2))^{n/3}$ (Corollary 1.5), and the asymptotic number of $3$-group divisible designs with small groups (Corollary 1.6).

All ten flagship statements and supporting sections (Sections 2–12) are formalized unconditionally in **Lean 4.37.0** over Mathlib (`125` Lean files, `29,117` lines, `1,114` source theorems/lemmas in `TdHost/**`), pinning the verified companion Lean library [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) (`61e1526307b8a7b398685c0305e6d49ef5ec5947`) via Lake. One command verifies both the deterministic Python checks and the complete Lean proof.

## Verify in One Command

```bash
git clone https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs.git
cd triangle-decompositions-nearly-complete-graphs
./verify_all.sh
```

The script exits `0` only if every gate passes:

- **Python consistency checks.** [`scripts/verify_paper19.py`](scripts/verify_paper19.py) runs `25,908` deterministic assertions under `python3 -I -W error`, checking exact small-order counts (`63` graphs up to $n = 16$), `12,800` random edge-deletion telescoping orders, marginal relations up to $N = 60{,}001$, and high-precision asymptotic ledger cancellations (`145`/`200` digits for $F = \emptyset$ and up to `860`/`915` digits for mixed irregular examples).
- **Source hygiene & strict Lean 4.37.0 build.** Every `.lean` file (`125/125`) starts with a Lean 4 `module` header; zero files outside `TdHostChallenge.lean` contain `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; `lake build --wfail TdHost TdHostSolution TdHostAudit TdHostAxiomSweep` compiles with zero errors and zero warnings; and `lake build TdHostChallenge` compiles the Mathlib-only specification separately.
- **Independent kernel replay.** `LEAN_NUM_THREADS=1 lake env leanchecker` replays `TdHostSolution`, `TdHost`, `TdHostAudit`, and `TdHostAxiomSweep` through the Lean kernel a second time.
- **Strict standard-axiom audit & full-project sweep.** [`lean/TdHostAudit.lean`](lean/TdHostAudit.lean) enforces `43` `#guard_msgs` axiom checks on all `10` flagship theorems and key section results, and [`lean/TdHostAxiomSweep.lean`](lean/TdHostAxiomSweep.lean) programmatically sweeps every constant in `TdHost.*` and `PalomarTdHost.*` (`72,453` constants reached in total across `TdHost`, `StsV4`, and Mathlib, including all `3,688` project constants), failing if any constant uses anything outside `[propext, Classical.choice, Quot.sound]`.
- **Kernel-level statement comparator.** [`lean/scripts/KernelComparator.lean`](lean/scripts/KernelComparator.lean) checks in kernel terms that all `10/10` proved theorems in [`lean/TdHostSolution.lean`](lean/TdHostSolution.lean) are definitionally identical to the Mathlib-only specifications in [`lean/TdHostChallenge.lean`](lean/TdHostChallenge.lean).

| Option | Use |
| :--- | :--- |
| `--python-only` | Run only `scripts/verify_paper19.py` (~40 seconds) |
| `--lean-only` | Run only the Lean 4.37.0 verification gates |
| `--keep-build` | Build incrementally instead of fetching cache first |
| `--skip-build` | Repeat `leanchecker`, `TdHostAudit`, `TdHostAxiomSweep`, and comparator on an existing build |
| `--jobs N` | Limit Lean build threads |

You need `git`, Python 3, and [elan](https://github.com/leanprover/elan).

### 5-Minute Referee Statement Check

Because the Lean kernel, `leanchecker`, `TdHostAxiomSweep`, and `KernelComparator` verify all proof steps, axiom dependencies, and definitional equality of the ten selected theorem types and reachable definitions, a focused five-minute check of the formal statements starts with the 325-line Mathlib-only file [`lean/TdHostChallenge.lean`](lean/TdHostChallenge.lean) (which imports only Mathlib and leaves the ten proofs as intentional `sorry` stubs).

**1. Core definitions** ([`TdHostChallenge.lean`](lean/TdHostChallenge.lean#L50-L152)):

```lean
def IsTriangleDecomp (G : SimpleGraph α) (B : Finset (Finset α)) : Prop :=
  (∀ b ∈ B, b.card = 3) ∧
  (∀ b ∈ B, ∀ u ∈ b, ∀ v ∈ b, u ≠ v → G.Adj u v) ∧
  ∀ u v : α, G.Adj u v → ∃! b, b ∈ B ∧ u ∈ b ∧ v ∈ b

abbrev TriangleDecomp {n : ℕ} (G : SimpleGraph (Fin n)) := {B : Finset (Finset (Fin n)) // IsTriangleDecomp G B}

noncomputable def tdCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := Fintype.card (TriangleDecomp G)

def IsDivisible (F : SimpleGraph (Fin n)) : Prop :=
  (∀ v, vdeg F v % 2 = (n - 1) % 2) ∧ 3 ∣ (n.choose 2 - edgeCount F)

noncomputable def calA {n : ℕ} (F : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (mainL n + cLin * n + cZero - (edgeCount F : ℝ) / 3 * Real.log n +
    1 / (4 * (n : ℝ)) * ∑ v, (vdeg F v : ℝ) ^ 2 - (edgeCount F : ℝ) ^ 2 / (3 * (n : ℝ) ^ 2))
```

**2. Theorem 1.1 (i) and (ii)** ([`TdHostChallenge.lean`](lean/TdHostChallenge.lean#L233-L246)):

```lean
theorem main_thm_1_1_i (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 300) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n

theorem main_thm_1_1_ii (α C : ℝ) (hα₀ : 0 ≤ α) (hα : α < 1 / 200) (hC : 0 ≤ C) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (F : SimpleGraph (Fin n)), IsDivisible F → (maxDeg F : ℝ) ≤ (n : ℝ) ^ α →
        (maxDeg F : ℝ) - minDeg F ≤ C →
          |(tdCount (forbComplement F) : ℝ) / (calA F * Real.exp (-(t3 F : ℝ) / n)) - 1| ≤ ε n
```

## Paper-to-Lean Theorem Map

| Paper result | Description | Lean declaration |
| :--- | :--- | :--- |
| **Theorem 1.1 (i)** | Uniform formula for arbitrary divisible $F$, $\Delta(F) \le n^\alpha$, $\alpha < 1/300$ | [`PalomarTdHost.main_thm_1_1_i`](lean/TdHostSolution.lean#L26) |
| **Theorem 1.1 (ii)** | Uniform formula for bounded degree spread, $\alpha < 1/200$ | [`PalomarTdHost.main_thm_1_1_ii`](lean/TdHostSolution.lean#L34) |
| **Corollary 1.2** | Uniform formula for $f$-regular forbidden graphs, $\alpha < 1/200$ | [`PalomarTdHost.cor_1_2_regular`](lean/TdHostSolution.lean#L43) |
| **Theorem 1.3 (a)** | Mean over $f$-regular graphs for $1 \le f \le n^{1/3-\varepsilon}$ | [`PalomarTdHost.thm_1_3_a_mean`](lean/TdHostSolution.lean#L51) |
| **Theorem 1.3 (b)** | Comparison of $\mathcal{A}(n,f)$ with $a_I(n) 2^{n-1} (nf)!! n^{-nf} \mathrm{e}^{f(f+1)/4}$ ($n^{\kappa_0} \le f \le n^{1/3-\varepsilon}$) | [`PalomarTdHost.thm_1_3_b_compare`](lean/TdHostSolution.lean#L59) |
| **Theorem 1.3 (c)** | Markov tail for $t_3(F)$ and typical regular graphs ($1 \le f \le n^\alpha$, $\alpha < 1/200$) | [`PalomarTdHost.thm_1_3_c_typical`](lean/TdHostSolution.lean#L69) |
| **Corollary 1.4** | Containment probability for growing sparse partial systems (general & $o(1)$) | [`PalomarTdHost.cor_1_4_partial`](lean/TdHostSolution.lean#L82), [`cor_1_4_partial_o1`](lean/TdHostSolution.lean#L91) |
| **Corollary 1.5** | Mean number of parallel classes in a random STS($n$) ($n \equiv 3 \pmod 6$) | [`PalomarTdHost.cor_1_5_parallel`](lean/TdHostSolution.lean#L101) |
| **Corollary 1.6** | Asymptotic count of $3$-GDDs of type $g^{n/g}$, $\alpha < 1/200$ | [`PalomarTdHost.cor_1_6_gdd`](lean/TdHostSolution.lean#L109) |
| **Section 2** | All 9 quoted inputs proved from pinned `StsV4` | `TdHost.Inputs.*` ([`lean/TdHost/Inputs.lean`](lean/TdHost/Inputs.lean)) |
| **Section 3** | Link smoothing & empty-host tests (Lemmas 3.1–3.4) | `TdHost.Tests` ([`lean/TdHost/Tests.lean`](lean/TdHost/Tests.lean)) |
| **Section 4** | Second-order fixed-host local law (Theorem 4.1–Corollary 4.8) | `TdHost.LocalLaw`, `TdHost.AllTests.Base` |
| **Section 5** | Degree pinning at arbitrary levels (Theorem 5.1–Lemma 5.4) | `TdHost.Pinning`, `TdHost.AllTests.pinning_ratio` |
| **Section 6** | Colourings with unequal supports (Propositions 6.1, 6.5) | `TdHost.Palettes` ([`lean/TdHost/Palettes.lean`](lean/TdHost/Palettes.lean)) |
| **Section 7** | Concentration & switching for all packings (Proposition 7.1–Corollary 7.6) | `TdHost.AllTests` ([`lean/TdHost/AllTests.lean`](lean/TdHost/AllTests.lean)) |
| **Section 8** | Edge-by-edge removal & Vizing $\Delta + 1$ edge colouring (Proposition 8.1) | `TdHost.Removal.Connected`, `TdHost.Removal.Fan.vizing` |
| **Section 9** | Three-group non-exchangeable reserve reduction (Proposition 9.1) | `TdHost.Reserve`, `TdHost.Main.proposition_9_1` |
| **Section 10** | Cancellation table and asymptotic evaluation | `TdHost.Evaluation` ([`lean/TdHost/Evaluation.lean`](lean/TdHost/Evaluation.lean)) |
| **Section 11** | Regular mean, Lemma 11.1, and McKay–Wormald count | `TdHost.Regular.Mean`, `TdHost.Regular.McKayWormald` |
| **Section 12** | Partial systems, parallel classes, and $3$-GDDs | `TdHost.Applications`, `TdHost.Main` |

## Repository Structure

```text
.
├── verify_all.sh                     # One-command verifier (Python + Lean + leanchecker + TdHostAudit + TdHostAxiomSweep + comparator)
├── paper/
│   ├── paper.pdf                      # Compiled manuscript (v2.0, 47 pages)
│   ├── paper.tex                      # Main LaTeX source
│   ├── triangle_decompositions_v2.tex # Flattened single-file LaTeX source
│   └── sections/                      # Section-by-section LaTeX sources
├── scripts/
│   ├── verify_paper19.py              # Deterministic verifier (25,908 assertions)
│   ├── count_decompositions.c         # Exact small-order triangle decomposition counter
│   └── data/                          # Exact count tables (63 graphs, n <= 16)
├── lean/
│   ├── TdHostChallenge.lean           # Standalone Mathlib-only specification (10 challenge stubs)
│   ├── TdHostSolution.lean            # One-term wrappers discharging all 10 stubs (zero sorry)
│   ├── TdHost.lean                    # Library root importing all 119 proof modules
│   ├── TdHost/                        # 119 Lean 4.37.0 proof modules (28,130 lines; pins StsV4 via Lake)
│   ├── TdHostAudit.lean               # 43 guarded #print axioms checks
│   ├── TdHostAxiomSweep.lean          # Full-project constant-level axiom sweep (3,688 project constants)
│   ├── comparator_p19.json            # Palomar comparator configuration
│   ├── formalization.yaml             # Palomar v0.4 formalization metadata
│   ├── scripts/KernelComparator.lean  # Kernel-level statement equivalence verifier
│   └── verify_all.sh                  # 5-gate Lean verification script
└── .github/workflows/verify.yml       # GitHub Actions CI (Python + strict Lean build + leanchecker + TdHostAxiomSweep + comparator)
```

## Provenance, Verification Scope, and License

- **Author:** James Kurz (`james.kurz@gmail.com`, ORCID [`0009-0005-1784-7675`](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.
- **Companion work:** Pins [`jameskurz-personal/steiner-triple-systems-asymptotics`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) at verified commit `61e1526307b8a7b398685c0305e6d49ef5ec5947` (v5.0, DOI [`10.5281/zenodo.25704666`](https://doi.org/10.5281/zenodo.25704666)).
- **AI disclosure:** The author chose the problem, set the targets, directed the proof architecture and formalization, and takes full responsibility for the content. The mathematical proofs, manuscript, verification scripts, and Lean 4.37.0 formalization were produced under this direction using large language models and automated proof-checking tools, with independent cross-family adversarial reviews.
- **Scope note:** Mechanical verification in Lean 4 checks that all formalized theorems follow from Mathlib, the pinned `StsV4` library, and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Remark 11.2 is formalized only at the level of its algebraic identity (`irregular_exponent`). Mechanical verification does not replace human peer review of the prose manuscript or human inspection of statement fidelity in `TdHostChallenge.lean`.
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](LICENSE)).
