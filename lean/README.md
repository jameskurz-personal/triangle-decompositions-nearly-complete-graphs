# Lean 4.37.0 Formalization Guide (`TdHost`)

**Author:** James Kurz (`james.kurz@gmail.com` · ORCID `0009-0005-1784-7675`), Independent Researcher.

This directory contains the complete, unconditional Lean 4.37.0 formalization of *The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs* (version 2.0), pinning the verified companion library [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) (`61e1526307b8a7b398685c0305e6d49ef5ec5947`) via Lake. The two analytic extension lemmas added to the manuscript in version 2.1 (Lemma 4.10 and Lemma 6.6) are proved on paper and lie outside this unchanged version 2.0 Lean formalization.

## Summary Metrics

- **Toolchain:** `leanprover/lean4:v4.37.0` with Mathlib `v4.37.0`
- **Pinned dependency:** `sts_v4` (`jameskurz-personal/steiner-triple-systems-asymptotics` @ `61e1526307b8a7b398685c0305e6d49ef5ec5947`, `subDir = "lean"`)
- **`TdHost` library size:** `119` modules (`TdHost/**`), `28,130` lines of Lean (`1,114` source `theorem` and `lemma` declarations)
- **Total Lean files:** `125` files (`29,117` lines including `TdHost.lean`, `TdHostChallenge.lean`, `TdHostSolution.lean`, `TdHostAudit.lean`, `TdHostAxiomSweep.lean`, and `scripts/KernelComparator.lean`)
- **Proof hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe` outside the intentional `10` challenge stubs in `TdHostChallenge.lean`
- **Module headers:** Every `.lean` file (`125/125`) begins with `module` on line 1
- **Axioms:** `43/43` guarded checks in `TdHostAudit.lean` plus full-project `TdHostAxiomSweep.lean` (`72,453` constants reached in total across `TdHost`, `StsV4`, and Mathlib, including all `3,688` project constants) depend strictly on `[propext, Classical.choice, Quot.sound]`
- **Kernel replay:** `LEAN_NUM_THREADS=1 lake env leanchecker` exits `0` on `TdHostSolution`, `TdHost`, `TdHostAudit`, and `TdHostAxiomSweep`
- **Comparator:** `scripts/KernelComparator.lean` confirms exact definitional equality between `TdHostChallenge` and `TdHostSolution` on all `10/10` flagship statements

## Architecture by Paper Section

| Paper Section | Modules | Highlights |
| :--- | :--- | :--- |
| **Core & Inputs (Sec. 2)** | `Defs`, `PalomarDefs`, `Inputs` | Definitions matching `TdHostChallenge`, all 9 Section 2 inputs proved unconditionally from `StsV4` |
| **Section 3 (Tests)** | `Tests`, `Tests/*` | Link-chain counting, smoothing lemma, empty-host tests, random-graph tests at real scale |
| **Section 4 (Local Law)** | `LocalLaw`, `LocalLaw/*` | Second-order fixed-host local law (Theorem 4.1), exact one-pair formula with `-card(F_i ∩ F_j)/N`, switching ratio |
| **Section 5 (Pinning)** | `Pinning`, `Pinning/*` | Degree pinning at arbitrary levels (Theorem 5.1, Lemmas 5.2–5.4) |
| **Section 6 (Palettes)** | `Palettes`, `Palettes/*` | Unequal-support Gaussian permanent identity, Propositions 6.1 and 6.5 |
| **Section 7 (All Tests)** | `AllTests`, `AllTests/*` | Concentration for all packings (Proposition 7.1), switching for all packings (Corollary 7.6), full-space local law |
| **Section 8 (Removal)** | `Removal`, `Removal/*` | Edge-by-edge removal (Proposition 8.1), exact triangle telescoping, Vizing's `Δ + 1` edge colouring (`Removal.Fan.vizing`) |
| **Section 9 (Reserve)** | `Reserve`, `Reserve/*` | Non-exchangeable three-group reserve reduction (Proposition 9.1) |
| **Section 10 (Evaluation)** | `Evaluation`, `Evaluation/*` | Exact cancellation table and proof of Theorem 1.1(i)–(ii) |
| **Sections 11–12** | `Regular/McKayWormald`, `Regular/Mean`, `Applications` | Unconditional McKay–Wormald count, Theorem 1.3(a)–(c), Corollaries 1.2, 1.4, 1.5, 1.6 |
| **Grand Closing** | `Main`, `TdHost`, `TdHostSolution`, `TdHostAudit`, `TdHostAxiomSweep` | Unconditional wiring of all 10 flagship theorems, 43 guarded checks, full-project axiom sweep |

## Running Locally

```bash
cd lean
./verify_all.sh
```
