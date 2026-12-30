# The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Three statistics of the missing edges predict how many ways a nearly complete graph can be split into triangles. They are the total number missing, the sum of squared degrees in the missing graph, and its triangle count. Under the sparsity and divisibility conditions below, the relative error tends to zero.

[Read the paper (PDF)](paper/paper.pdf) · [Lean statements](lean/TdHostChallenge.lean) · [Lean guide](lean/README.md) · [Steiner enumeration repo](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics)

## Main results

Let $F$ be a graph on $n$ labelled vertices with $m$ edges, degrees $a_v$, and $t_3(F)$ triangles such that the host $K_n \setminus F$ is triangle-divisible (all degrees even and edge count divisible by three). Theorem 1.1 proves that

$$\mathrm{TD}(K_n \setminus F) = (1 + o(1)) \sqrt{\frac{3}{2}}\,\mathrm{e}^{19/72}\left(\frac{n}{\mathrm{e}^2}\right)^{n(n-1)/6}\mathrm{e}^{\left(\frac{1}{12} + \frac{\log 2}{2}\right)n}\, n^{-m/3}\exp\!\left(\frac{1}{4n}\sum_v a_v^2 - \frac{m^2}{3n^2} - \frac{t_3(F)}{n}\right)$$

uniformly over all triangle-divisible $K_n \setminus F$ with $\Delta(F) \le n^\alpha$ for any fixed $\alpha < 1/300$, and up to $\alpha < 1/200$ whenever $\max a_v - \min a_v \le C$ (in particular for regular $F$). The same paper derives the mean over $f$-regular graphs up to $f \le n^{1/3 - \varepsilon}$ (Theorem 1.3; this is a regular average, not a uniform host bound), containment probabilities for growing sparse partial Steiner triple systems (Corollary 1.4), the asymptotic mean number of parallel classes in a random Steiner triple system $\sqrt{3}\,\mathrm{e}^{1/3}(n/(2\mathrm{e}^2))^{n/3}$ (Corollary 1.5), and the asymptotic number of $3$-group divisible designs with small groups (Corollary 1.6).

## Paper-to-Lean map (v2.0 formalization vs. v2.1 paper-only lemmas)

| Paper result | Description | Lean 4.37.0 status |
| :--- | :--- | :--- |
| **Theorem 1.1 (i)** | Uniform formula for triangle-divisible $K_n \setminus F$, $\Delta(F) \le n^\alpha$, $\alpha < 1/300$ | [`PalomarTdHost.main_thm_1_1_i`](lean/TdHostSolution.lean#L26) |
| **Theorem 1.1 (ii)** | Uniform formula for triangle-divisible $K_n \setminus F$ with bounded degree spread, $\alpha < 1/200$ | [`PalomarTdHost.main_thm_1_1_ii`](lean/TdHostSolution.lean#L34) |
| **Corollary 1.2** | Uniform formula for triangle-divisible $K_n \setminus F$ with $f$-regular $F$, $\alpha < 1/200$ | [`PalomarTdHost.cor_1_2_regular`](lean/TdHostSolution.lean#L43) |
| **Theorem 1.3 (a)–(c)** | Regular average ($f \le n^{1/3 - \varepsilon}$), comparison formula, and Markov tail for typical regular graphs | [`PalomarTdHost.thm_1_3_a_mean`](lean/TdHostSolution.lean#L51) |
| **Corollaries 1.4–1.6** | Partial systems, mean parallel classes in STS($n$), and $3$-GDDs | [`PalomarTdHost.cor_1_4_partial`](lean/TdHostSolution.lean#L82)–[`cor_1_6_gdd`](lean/TdHostSolution.lean#L109) |
| **Sections 2–12 (v2.0)** | All v2.0 proof sections over pinned `StsV4` (`61e1526307b8a7b398685c0305e6d49ef5ec5947`); Remark 11.2 formalized only at its algebraic identity `irregular_exponent` | [`lean/TdHost/`](lean/TdHost/) |
| **Lemmas 4.10 & 6.6 (v2.1)** | Homogeneous signed alternating-path contraction (`lem:hom-contraction`) and quantitative $O(1/k)$ palette variance rate (`lem:palette-rate`) | **Paper-only** (not in Lean; v2.0 Lean is unchanged) |

## Reproducing the checks

```sh
# Deterministic Python consistency checks (~40 seconds):
./verify_all.sh --python-only

# Full verification including Lean 4.37.0 build, leanchecker, axiom sweep, and comparator:
./verify_all.sh
```

See [`lean/README.md`](lean/README.md) and the 325-line Mathlib-only specification [`lean/TdHostChallenge.lean`](lean/TdHostChallenge.lean) for the formal definitions and statement walkthrough.

## Layout

- [`paper/`](paper/): Manuscript (`paper.pdf`, `paper.tex`, flattened `triangle_decompositions_v21.tex`, and `sections/`).
- [`lean/`](lean/): Lean 4.37.0 formalization of all v2.0 theorems and Sections 2–12 (`TdHost/`, `TdHostChallenge.lean`, `TdHostSolution.lean`, `TdHostAudit.lean`, `TdHostAxiomSweep.lean`, `scripts/KernelComparator.lean`, and [`lean/verify_all.sh`](lean/verify_all.sh)).
- [`scripts/`](scripts/): Deterministic Python verification script (`verify_paper19.py`), exact small-order C counter (`count_decompositions.c`), and exact count tables (`data/`).

## About

**Scope.** The Lean 4.37.0 library checks all ten main theorems and supporting sections from version 2.0 against Mathlib, the pinned [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) library (v5.0, DOI `10.5281/zenodo.25704666`), and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Remark 11.2 is formalized only at the level of its algebraic identity (`irregular_exponent`). The two analytic extension lemmas added in version 2.1 (**Lemma 4.10** and **Lemma 6.6**) are strictly paper-only and are not formalized in Lean; the author has not checked every line of Lemmas 4.10 and 6.6 by hand, and they have not yet undergone external human peer review.

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems produced most of the written proofs, exposition, verification scripts, and Lean code. Mechanical verification in Lean does not replace human peer review of the prose manuscript or human inspection of statement fidelity in `TdHostChallenge.lean`. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code and Lean files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under Creative Commons Attribution 4.0 International ([CC BY 4.0](paper/LICENSE.md)). Citation metadata is in [CITATION.cff](CITATION.cff). Archival records: [Zenodo 10.5281/zenodo.25703383](https://doi.org/10.5281/zenodo.25703383) and [Hexagon 2612.09921](https://hexagonmath.org/2612.09921).
