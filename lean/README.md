# Lean 4.37.0 Formalization Guide (`TdHost`)

**Author:** James Kurz (`james.kurz@gmail.com` · ORCID `0009-0005-1784-7675`), Independent Researcher.

This directory contains the complete, unconditional Lean 4.37.0 formalization of the version 2.0 foundation of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs*, pinning the verified companion library [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) (`61e1526307b8a7b398685c0305e6d49ef5ec5947`) via Lake, together with the additive 28-theorem companion module [`TdV21CompensatedAndPalette.lean`](TdV21CompensatedAndPalette.lean) (audited in [`TdV21Audit.lean`](TdV21Audit.lean) and documented in [`COMPENSATED_PALETTE_FIDELITY.md`](COMPENSATED_PALETTE_FIDELITY.md)) formalizing the finite algebraic, analytic, and abstract recursion cores behind Lemmas 4.10 and 6.6 and the Section 13 compensated local law and edge-deletion telescoping. The full probabilistic derivations of Lemmas 4.10 and 6.6 and the higher-degree extensions added in version 3.0 (Sections 13 to 16: bounded-spread enumeration up to $\Delta(F) \le n^{1/3-\varepsilon}$ and $n^{1/2-\varepsilon}$, compensated pair-marginal / maximum-entropy scaling equivalence, third-order pinning and regular averages up to $n^{2/3-\varepsilon}$, $3$-GDDs up to $g \le n^{1/2-\varepsilon}$, and growing-$k$ parallel-class limit laws) remain proved on paper.

## Summary Metrics

- **Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`
- **Pinned dependency:** `sts_v4` (`jameskurz-personal/steiner-triple-systems-asymptotics` @ `61e1526307b8a7b398685c0305e6d49ef5ec5947`, `subDir = "lean"`)
- **`TdHost` library size:** `119` modules (`TdHost/**`), `28,130` lines of Lean (`1,114` source `theorem` and `lemma` declarations)
- **Additive companion module:** `TdV21CompensatedAndPalette.lean` (`1,459` lines, `28` audited public theorems, zero non-Mathlib imports) + `TdV21Audit.lean` (`107` lines, `28/28` `#guard_msgs` axiom checks); see [`COMPENSATED_PALETTE_FIDELITY.md`](COMPENSATED_PALETTE_FIDELITY.md) for per-theorem fidelity and explicit paper-only boundaries
- **Total Lean files:** `127` files (`30,683` lines: the unchanged `125` `TdHost` files totaling `29,117` lines plus `TdV21CompensatedAndPalette.lean` and `TdV21Audit.lean`)
- **Proof hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe` outside the intentional `10` challenge stubs in `TdHostChallenge.lean`
- **Module headers:** Every `.lean` file (`127/127`) begins with `module` on line 1
- **Axioms:** `43/43` guarded checks in `TdHostAudit.lean`, `28/28` guarded checks in `TdV21Audit.lean`, and full-project `TdHostAxiomSweep.lean` (`72,453` constants reached in total across `TdHost`, `StsV4`, and Mathlib, including all `3,688` project constants) depend strictly on `[propext, Classical.choice, Quot.sound]`
- **Kernel replay:** `LEAN_NUM_THREADS=1 lake env leanchecker` exits `0` on `TdHostSolution`, `TdHost`, `TdHostAudit`, `TdHostAxiomSweep`, `TdV21CompensatedAndPalette`, and `TdV21Audit`
- **Comparator:** `scripts/KernelComparator.lean` confirms exact definitional equality between `TdHostChallenge` and `TdHostSolution` on all `10/10` version 2.0 flagship statements

## Architecture by Paper Section (Version 2.0 Foundation)

| Paper Section | Modules | Highlights |
| :--- | :--- | :--- |
| **Core & Inputs (Sec. 2)** | `Defs`, `PalomarDefs`, `Inputs` | Definitions matching `TdHostChallenge`, all 9 Section 2 inputs proved unconditionally from `StsV4` |
| **Section 3 (Tests)** | `Tests`, `Tests/*` | Link-chain counting, smoothing lemma, empty-host tests, random-graph tests at real scale |
| **Section 4 (Local Law)** | `LocalLaw`, `LocalLaw/*` | Second-order fixed-host local law (Theorem 4.1), exact one-pair formula with `-card(F_i ∩ F_j)/N`, switching ratio |
| **Section 5 (Pinning)** | `Pinning`, `Pinning/*` | Degree pinning at arbitrary levels up to $N^{1/3-\varepsilon}$ (Theorem 5.1, Lemmas 5.2–5.4) |
| **Section 6 (Palettes)** | `Palettes`, `Palettes/*` | Unequal-support Gaussian permanent identity, Propositions 6.1 and 6.5 |
| **Section 7 (All Tests)** | `AllTests`, `AllTests/*` | Concentration for all packings (Proposition 7.1), switching for all packings (Corollary 7.6), full-space local law |
| **Section 8 (Removal)** | `Removal`, `Removal/*` | Edge-by-edge removal (Proposition 8.1), exact triangle telescoping, Vizing's `Δ + 1` edge colouring (`Removal.Fan.vizing`) |
| **Section 9 (Reserve)** | `Reserve`, `Reserve/*` | Non-exchangeable three-group reserve reduction (Proposition 9.1) |
| **Section 10 (Evaluation)** | `Evaluation`, `Evaluation/*` | Exact cancellation table and proof of Theorem 1.1(i) and the $\alpha < 1/200$ case of (ii) |
| **Sections 11–12** | `Regular/McKayWormald`, `Regular/Mean`, `Applications` | Unconditional McKay–Wormald count, Theorem 1.4(a)–(c), baseline Corollaries |
| **Grand Closing** | `Main`, `TdHost`, `TdHostSolution`, `TdHostAudit`, `TdHostAxiomSweep` | Unconditional wiring of all 10 version 2.0 flagship theorems, 43 guarded checks, full-project axiom sweep |
| **Compensated & Palette Core** | `TdV21CompensatedAndPalette`, `TdV21Audit` | 28 audited finite/algebraic, Taylor, invariant-restricted decoupling, and bounded-horizon recursion theorems (see `COMPENSATED_PALETTE_FIDELITY.md`) |

## Running Locally

```bash
cd lean
./verify_all.sh
```
