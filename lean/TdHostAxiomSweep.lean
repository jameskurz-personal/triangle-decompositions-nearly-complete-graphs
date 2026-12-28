module

public meta import Lean
public import TdHostSolution
public import TdHost

/-!
# Axiom sweep over the whole library

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

The command at the end loads the compiled modules `TdHostSolution` and `TdHost` with their private data, so that all
proof terms are present. A constant is a target if it is declared in one of the modules `TdHost`, `TdHost.*` and
`TdHostSolution`, or if its name, without the prefix of private names, begins with `TdHost` or `PalomarTdHost`. The
sweep follows types and values from all targets, through `StsV4` and Mathlib, and collects all axioms. The build fails

* if axioms other than `propext`, `Classical.choice` and `Quot.sound` occur,
* if a target is itself assumed without proof, or is not a safe total declaration,
* if a constant that is used is missing,
* if no target, or not one of the ten main statements, is found.
-/

open Lean Elab Command

namespace AxiomSweep

/-- The axioms that are permitted. -/
meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The ten main statements. -/
meta def flagship : List Name := [
  `PalomarTdHost.main_thm_1_1_i,
  `PalomarTdHost.main_thm_1_1_ii,
  `PalomarTdHost.cor_1_2_regular,
  `PalomarTdHost.thm_1_3_a_mean,
  `PalomarTdHost.thm_1_3_b_compare,
  `PalomarTdHost.thm_1_3_c_typical,
  `PalomarTdHost.cor_1_4_partial,
  `PalomarTdHost.cor_1_4_partial_o1,
  `PalomarTdHost.cor_1_5_parallel,
  `PalomarTdHost.cor_1_6_gdd]

/-- The module of a constant. -/
meta def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The constants that the sweep starts from. -/
meta def isTarget (env : Environment) (n : Name) : Bool :=
  let m := moduleOf env n
  let u := (privateToUserName n).getRoot
  m.getRoot == `TdHost || m == `TdHostSolution || u == `TdHost || u == `PalomarTdHost

/-- All constants reachable from `start` through types and values, and the missing ones. -/
meta def reach (env : Environment) (start : Array Name) : Std.HashSet Name × Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut missing := #[]
  let mut todo := start
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | none => missing := missing.push n
      | some c =>
        todo := todo ++ c.getUsedConstantsAsSet.toArray
        if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
  return (seen, missing)

/-- The axioms in a set of constants. -/
meta def axiomsIn (env : Environment) (s : Std.HashSet Name) : List Name :=
  s.toList.filter fun n => match env.find? n with
    | some (.axiomInfo _) => true
    | _ => false

/-- The sweep over the modules `mods`. It returns a summary, or throws an error. -/
meta def sweep (mods : Array Name) (expected : List Name) : IO String := do
  let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (level := .private)
  let mut targets := #[]
  let mut thms := 0
  let mut defs := 0
  for (n, c) in env.constants.map₁.foldl (fun l n c => (n, c) :: l) ([] : List (Name × ConstantInfo)) do
    if isTarget env n then
      targets := targets.push n
      if c.isUnsafe || c.isPartial then throw <| IO.userError s!"{n} is not a safe total declaration"
      match c with
      | .axiomInfo _ => throw <| IO.userError s!"{n} is assumed without proof"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo _ => defs := defs + 1
      | _ => pure ()
  if targets.isEmpty then throw <| IO.userError "no target was found"
  for n in expected do
    unless targets.contains n && (env.find? n matches some (.thmInfo _)) do
      throw <| IO.userError s!"{n} is not among the theorems"
  let (seen, missing) := reach env targets
  unless missing.isEmpty do throw <| IO.userError s!"missing constants: {missing}"
  let ax := axiomsIn env seen
  unless ax.all permitted.contains do
    let bad := targets.filter fun n => !(axiomsIn env (reach env #[n]).1).all permitted.contains
    throw <| IO.userError s!"axioms {ax} occur; the first constants that use one: {bad.toList.take 20}"
  let modules := env.header.moduleNames.filter fun m => m.getRoot == `TdHost
  return s!"{modules.size} modules of TdHost, {targets.size} constants ({thms} theorems, {defs} definitions, \
    {targets.size - thms - defs} others), {seen.size} constants reached, axioms: {ax}"

end AxiomSweep

run_cmd
  logInfo (← AxiomSweep.sweep #[`TdHostSolution, `TdHost] AxiomSweep.flagship)
