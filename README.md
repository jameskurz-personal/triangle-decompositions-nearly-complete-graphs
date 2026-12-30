# The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

When a prescribed set of edges is removed from a large complete graph, the number of ways to tile the remaining edges into triangles shifts by a precise formula in the deleted subgraph's statistics. Previous uniform asymptotic counts reached missing degree roughly $n^{1/200}$ per vertex. This release extends exact $(1+o(1))$ enumeration to $n^{1/2 - \varepsilon}$ missing edges per vertex for near-regular holes, lifts regular-graph averages past the square-root barrier to $n^{2/3 - \varepsilon}$, and resolves parallel-class and group-divisible-design counting across polynomial scales.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean statements](lean/TdHostChallenge.lean) · [Lean guide](lean/README.md) · [Steiner enumeration repo](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics)

## What is new in version 3.0

Let $F$ be a simple graph on $n$ labelled vertices with $m$ edges, degrees $a_v$, maximum degree $\Delta = \Delta(F)$, and $t_3(F)$ triangles such that $K_n \setminus F$ is triangle-divisible (every vertex has even degree and $3$ divides $\binom{n}{2} - m$). Write $\mathcal{B}_n$ for the complete-graph Steiner baseline and $\Phi_n^{(1)}(F) = -\frac{m}{3}\log n + \frac{1}{4n}\sum_v a_v^2 - \frac{m^2}{3n^2} - \frac{t_3(F)}{n}$ for the three-statistic host functional.

| Result | Regime | Asymptotic formula / limit law |
| :--- | :--- | :--- |
| **Theorem 1.1 (i)** | Arbitrary divisible $F$, $\Delta \le n^\alpha$, $\alpha < 1/300$ | $\log \mathrm{TD}(K_n \setminus F) = \mathcal{B}_n + \Phi_n^{(1)}(F) + o(1)$ |
| **Theorem 1.1 (ii)** | Bounded degree spread ($\max a_v - \min a_v \le C$), $\Delta \le n^{1/3-\varepsilon}$ | $\log \mathrm{TD}(K_n \setminus F) = \mathcal{B}_n + \Phi_n^{(1)}(F) + o(1)$ |
| **Theorem 1.2** | Bounded degree spread, $\Delta \le n^{1/2-\varepsilon}$ | $\log \mathrm{TD}(K_n \setminus F) = \mathcal{B}_n + \Phi_n^{\mathrm{resum}}(F) + o(1)$ (matching one-loop-shifted maximum-entropy pair-marginal scaling) |
| **Theorem 1.3** | Empty-host pinning, $N^{\kappa_0} \le h \le N^{2/3-\varepsilon}$ | Exact third-order binomial pinning with $+\frac{3h^2}{16N} - \frac{h\mathcal{V}}{4N^2}$ |
| **Theorem 1.4 (d)** | Uniform $f$-regular $F \in \mathcal{G}(n, f)$, $n^{\kappa_0} \le f \le n^{2/3-\varepsilon}$ | Exact $(1+o(1))$ ratio $\mathbb{E}[\mathrm{TD}(K_n \setminus F)] / a_I(n)$ via Liebenau–Wormald |
| **Corollary 1.6** | Ordered $k$-tuples of disjoint parallel classes in random $\mathrm{STS}(n)$ | Sharp $L^2$ convergence and $\binom{k}{2}$-dim TV overlap law to $\mathrm{Pois}(2/3)^{\otimes \binom{k}{2}}$ up to $k = o(n^{1/3})$; cubic first-moment shift $-\frac{2k^3}{9n}$ up to $k \le n^{1/2-\varepsilon}$ |
| **Corollary 1.7** | $3$-GDDs of type $g^u$ and spanning $g$-subsystem factors, $g \le n^{1/2-\varepsilon}$ | $\log \mathrm{GDD}(g^u) = \mathcal{B}_n - \frac{n(g-1)}{6}\log n + \frac{g-1}{6} - \frac{g^3}{9n} + o(1)$ |

Three ingredients carry the proof to these scales:
- **Decoupling the forbidden degree from the reserve.** Keeping the reserve small ($k = \lfloor n^\kappa \rfloor$, $\kappa < \min(1/100, 2\varepsilon/3)$) while compensating the second-order local law removes the $O(X\Delta/(hN))$ error and telescopes exactly along Vizing colour classes.
- **Third-order local law and compensated pair-marginal scaling equivalence.** Adding an explicit $O(1/N^2)$ potential cancels both marginal residuals identically, telescopes asymptotically along Vizing colour classes to capture cubic degree, $4$-cycle, diamond, and triangle-degree invariants, and matches the one-loop-shifted Cuckler-Kahn maximum-entropy pair-marginal scaling dual potential (cf. Kwan-Safavi-Wang 2026 and Traverso Gianini 2026) throughout $\Delta \le n^{1/2-\varepsilon}$.
- **Cubic empty-host pinning.** A single cubic block-count potential $-\mathsf{b} h^3/(3N^3)$ cancels the leading $h^3/N^3$ block-marginal residual (via $-1/3 + 1/2 - 1/6 = 0$) and drops out identically in degree exchanges, lifting empty-host pinning and regular-graph averages past $n^{1/2}$ to $n^{2/3-\varepsilon}$.

Three open boundaries remain: crossing $\Delta = n^{1/2}$ for uniform bounded-spread hosts, reaching the constant-order boundary $h \asymp N^{2/3}$ in empty-host pinning, and extending arbitrary hosts with unbounded degree spread (such as a single growing clique $K_w$) beyond $\Delta \le n^\alpha$ ($\alpha < 1/300$).

## Reproducing the checks

```sh
# Deterministic Python consistency and version 3.0 exact-arithmetic checks:
./verify_all.sh --python-only

# Full verification including the Lean 4.37.0 build, leanchecker, axiom sweep, and 10/10 comparator:
./verify_all.sh
```

See [`lean/README.md`](lean/README.md) and the 325-line Mathlib-only specification [`lean/TdHostChallenge.lean`](lean/TdHostChallenge.lean) for the formal definitions and statement walkthrough of the version 2.0 foundation.

## Layout

- [`paper/`](paper/): Self-contained LaTeX source (`paper.tex`), compiled manuscript (`paper.pdf`), and CC BY 4.0 notice (`LICENSE.md`).
- [`scripts/`](scripts/): Baseline deterministic checker (`verify_paper19.py`, 25,908 assertions), version 3.0 exact rational and 50-digit diagnostic suite (`verify_w5_sts1.py`), exact small-order C counter (`count_decompositions.c`), and exact count tables (`data/`).
- [`lean/`](lean/): Unchanged Lean 4.37.0 formalization of all ten version 2.0 main theorems and Sections 2 to 12 (`TdHost/`, `TdHostChallenge.lean`, `TdHostSolution.lean`, `TdHostAudit.lean`, `TdHostAxiomSweep.lean`, `scripts/KernelComparator.lean`), plus the additive 28-theorem companion module `TdV21CompensatedAndPalette.lean` (`TdV21Audit.lean`, [`lean/COMPENSATED_PALETTE_FIDELITY.md`](lean/COMPENSATED_PALETTE_FIDELITY.md)), and [`lean/verify_all.sh`](lean/verify_all.sh).

## Program Context

Building on the complete-graph Steiner count and pinned `StsV4` Lean library in [`steiner-triple-systems-asymptotics`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics), this paper carries **Program II (Steiner Triple Systems & Design Enumeration)** ([`program-steiner-designs`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-steiner-designs)) to triangle-divisible hosts $K_n \setminus F$ with sparse missing graphs $F$.

Its host-enumeration and palette estimates feed directly into the parallel-class and Gaussian fluctuation laws in [`steiner-triple-systems-limit-laws`](https://github.com/jameskurz-personal/steiner-triple-systems-limit-laws), while [`subsystems-random-steiner-triple-systems`](https://github.com/jameskurz-personal/subsystems-random-steiner-triple-systems) studies fixed subsystems and [`maximum-entropy-design-enumeration`](https://github.com/jameskurz-personal/maximum-entropy-design-enumeration) handles dense irregular hosts and zero-quota faces. A directory of all seven research programs is maintained at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About

**Verification scope.** The unchanged version 2.0 Lean 4.37.0 library (`125` files, `29,117` lines) checks all ten main theorems and supporting sections of version 2.0 (arbitrary $\alpha < 1/300$, bounded-spread $\alpha < 1/200$, regular averages to $f \le n^{1/3-\varepsilon}$, and baseline corollaries) over Mathlib and the pinned [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) library (v5.0, DOI `10.5281/zenodo.25704666`) using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Remark 11.2 is formalized only at its algebraic identity (`irregular_exponent`). The additive companion module `TdV21CompensatedAndPalette.lean` (`1,459` lines, `28` checked theorems in `TdV21Audit.lean`, `127` Lean files and `30,683` lines total) machine-checks the finite algebraic, Taylor, invariant-restricted decoupling, and bounded-horizon recursion cores behind Lemmas 4.10 and 6.6 and the Section 13 compensated local law and edge-deletion telescoping (see [`lean/COMPENSATED_PALETTE_FIDELITY.md`](lean/COMPENSATED_PALETTE_FIDELITY.md)). The full probabilistic derivations of Lemmas 4.10 and 6.6 and all higher-degree extensions added in version 3.0 (Sections 13 to 16: bounded-spread enumeration up to $n^{1/3-\varepsilon}$ and $n^{1/2-\varepsilon}$, maximum-entropy pair-marginal scaling equivalence, third-order pinning and regular averages up to $n^{2/3-\varepsilon}$, $3$-GDDs up to $g \le n^{1/2-\varepsilon}$, and growing-$k$ parallel-class limit laws) are proved on paper and supported by deterministic exact-arithmetic checks (`scripts/verify_w5_sts1.py`); they have not undergone external human peer review.

**Authorship and AI disclosure.** I chose the problem, set the mathematical targets, directed the research, and take responsibility for the claims. AI systems assisted substantially with proof exploration, adversarial auditing, mathematical exposition, verification scripts, and Lean code. Mechanical verification in Lean does not replace human peer review of the prose manuscript or human inspection of statement fidelity in `TdHostChallenge.lean`. Corrections are welcome at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code and Lean files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under Creative Commons Attribution 4.0 International ([CC BY 4.0](paper/LICENSE.md)). Citation metadata is in [CITATION.cff](CITATION.cff). Archival records: [Zenodo Concept DOI 10.5281/zenodo.25703383](https://doi.org/10.5281/zenodo.25703383) and [Hexagon 2612.09921](https://hexagonmath.org/2612.09921).
