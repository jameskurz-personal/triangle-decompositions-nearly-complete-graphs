module

public import TdHost.AllTests
public import TdHost.AllTests.Base
public import TdHost.AllTests.Coloured
public import TdHost.AllTests.Deletion
public import TdHost.AllTests.Law
public import TdHost.AllTests.Moments
public import TdHost.AllTests.Sampling
public import TdHost.AllTests.Scheme
public import TdHost.Applications
public import TdHost.Defs
public import TdHost.Evaluation
public import TdHost.Evaluation.Aggregate
public import TdHost.Evaluation.Choice
public import TdHost.Evaluation.Correction
public import TdHost.Evaluation.Count
public import TdHost.Evaluation.Data
public import TdHost.Evaluation.Expansion
public import TdHost.Evaluation.Factors
public import TdHost.Evaluation.Limits
public import TdHost.Evaluation.Packing
public import TdHost.Evaluation.Parameters
public import TdHost.Evaluation.Relabel
public import TdHost.Evaluation.Squares
public import TdHost.Evaluation.Sum
public import TdHost.Evaluation.Support
public import TdHost.Evaluation.Transport
public import TdHost.Evaluation.Triangles
public import TdHost.Evaluation.Uniform
public import TdHost.Evaluation.Window
public import TdHost.Inputs
public import TdHost.LocalLaw
public import TdHost.LocalLaw.Bounds
public import TdHost.LocalLaw.Centered
public import TdHost.LocalLaw.Chains
public import TdHost.LocalLaw.Consequences
public import TdHost.LocalLaw.Contraction
public import TdHost.LocalLaw.Increments
public import TdHost.LocalLaw.Labels
public import TdHost.LocalLaw.Law
public import TdHost.LocalLaw.Marginals
public import TdHost.LocalLaw.Polynomial
public import TdHost.LocalLaw.Switch
public import TdHost.LocalLaw.SwitchCounts
public import TdHost.LocalLaw.SwitchPsi
public import TdHost.LocalLaw.SwitchTests
public import TdHost.LocalLaw.Toggles
public import TdHost.LocalLaw.Transfer
public import TdHost.LocalLaw.Uniform
public import TdHost.LocalLaw.Weights
public import TdHost.Main
public import TdHost.Palettes
public import TdHost.Palettes.Audit
public import TdHost.Palettes.Basic
public import TdHost.Palettes.Cells
public import TdHost.Palettes.Laplace
public import TdHost.Palettes.Local
public import TdHost.Palettes.Moments
public import TdHost.Palettes.Pairing
public import TdHost.Palettes.Stirling
public import TdHost.Palettes.Tilt
public import TdHost.Palettes.Tuples
public import TdHost.PalomarDefs
public import TdHost.Pinning
public import TdHost.Pinning.Main
public import TdHost.Pinning.Normalize
public import TdHost.Pinning.Poisson
public import TdHost.Pinning.Ratio
public import TdHost.Pinning.Window
public import TdHost.Regular.McKayWormald
public import TdHost.Regular.Mean
public import TdHost.Removal
public import TdHost.Removal.Bounds
public import TdHost.Removal.Cases
public import TdHost.Removal.Connected
public import TdHost.Removal.Endpoint
public import TdHost.Removal.Exact
public import TdHost.Removal.Identities
public import TdHost.Removal.Log
public import TdHost.Removal.Order
public import TdHost.Removal.Pin
public import TdHost.Removal.Powers
public import TdHost.Removal.Product
public import TdHost.Removal.Sandwich
public import TdHost.Removal.Tested
public import TdHost.Removal.Uniform
public import TdHost.Removal.Vizing
public import TdHost.Reserve
public import TdHost.Reserve.Assembly
public import TdHost.Reserve.At
public import TdHost.Reserve.Average
public import TdHost.Reserve.Compare
public import TdHost.Reserve.Extend
public import TdHost.Reserve.Fibres
public import TdHost.Reserve.First
public import TdHost.Reserve.Fixed
public import TdHost.Reserve.Grouping
public import TdHost.Reserve.Iteration
public import TdHost.Reserve.Large
public import TdHost.Reserve.Links
public import TdHost.Reserve.Means
public import TdHost.Reserve.Moments
public import TdHost.Reserve.Patterns
public import TdHost.Reserve.Reindex
public import TdHost.Reserve.Retreat
public import TdHost.Reserve.Sampling
public import TdHost.Reserve.Scale
public import TdHost.Reserve.Sequences
public import TdHost.Reserve.Stage
public import TdHost.Reserve.Switch
public import TdHost.Reserve.Weighted
public import TdHost.Tests
public import TdHost.Tests.Chains
public import TdHost.Tests.EmptyHost
public import TdHost.Tests.Engine
public import TdHost.Tests.PathTypes
public import TdHost.Tests.RandomGraph
public import TdHost.Tests.RowCompare
public import TdHost.Tests.Smoothing
public import TdHost.Tests.Strong

/-!
# The Asymptotic Number of Triangle Decompositions of Nearly Complete Graphs

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The root of the library: all modules of the formalization of *The Asymptotic Number of Triangle Decompositions of
Nearly Complete Graphs*. The main theorems are in `TdHost.Main`. The library `StsV4` formalizes *The Asymptotic Number
of Steiner Triple Systems*, v5.0 (Concept DOI 10.5281/zenodo.25651760, v5.0 DOI 10.5281/zenodo.25704666).

| Paper | Entry point |
| :-- | :-- |
| Sections 1 and 2 | `TdHost.PalomarDefs`, `TdHost.Defs`, `TdHost.Inputs` |
| Section 3 | `TdHost.Tests` |
| Section 4 | `TdHost.LocalLaw` |
| Section 5 | `TdHost.Pinning` |
| Section 6 | `TdHost.Palettes` |
| Section 7 | `TdHost.AllTests` |
| Section 8 | `TdHost.Removal`, `TdHost.Removal.Connected` |
| Section 9 | `TdHost.Reserve` |
| Section 10 | `TdHost.Evaluation` |
| Section 11 | `TdHost.Regular.McKayWormald`, `TdHost.Regular.Mean` |
| Section 12 | `TdHost.Applications` |
| Theorems 1.1 and 1.3, Corollaries 1.2, 1.4, 1.5 and 1.6 | `TdHost.Main` |
-/
