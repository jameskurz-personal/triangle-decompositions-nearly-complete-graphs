module

public import Lean

/-!
# Kernel comparator for the Palomar challenge and solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Usage, after `lake build TdHostChallenge TdHostSolution`:

    lake env lean --run scripts/KernelComparator.lean comparator_p19.json

The compiled modules are loaded into two separate environments, with private data. The program checks, on the
kernel terms:

1. `TdHostChallenge` is not among the modules behind the solution.
2. Every listed theorem is a theorem in both, with the same universe parameters and the same type.
3. Every constant that is reachable from these types is in both environments. The constants of the project are equal
   in type and value; the constants of the libraries come from the same module.
4. The axioms behind every listed theorem of the solution are the three standard ones.
-/

open Lean

namespace KernelComparator

/-- The axioms that are permitted. -/
public def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module of a constant. -/
public def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The modules of the project. -/
public def isProject (m : Name) : Bool :=
  m == `TdHostChallenge || m == `TdHostSolution || m.getRoot == `StsV4 || m.getRoot == `TdHost

/-- All constants reachable from `start` through types and values. -/
public def reach (env : Environment) (start : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := start
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some c := env.find? n then
        todo := todo ++ c.getUsedConstantsAsSet.toArray
        if let .inductInfo v := c then todo := todo ++ v.ctors.toArray
  return seen

/-- Equality of two constants of the project: kind, universe parameters, type and value. -/
public def same (c s : ConstantInfo) : Bool :=
  c.levelParams == s.levelParams && c.type == s.type &&
  match c, s with
  | .defnInfo c, .defnInfo s => c.value == s.value && c.safety == s.safety
  | .thmInfo c, .thmInfo s => c.value == s.value
  | .opaqueInfo c, .opaqueInfo s => c == s
  | .inductInfo c, .inductInfo s => c == s
  | .ctorInfo c, .ctorInfo s => c == s
  | .recInfo c, .recInfo s => c == s
  | _, _ => false

/-- The comparison. -/
public def run (file : String) : IO UInt32 := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let get (k : String) := do IO.ofExcept ((← IO.ofExcept (json.getObjVal? k)).getStr?)
  let chalM := (← get "challenge_module").toName
  let solM := (← get "solution_module").toName
  let thms := (← IO.ofExcept (fromJson? (α := Array String) (← IO.ofExcept (json.getObjVal? "theorem_names")))).map
    String.toName
  initSearchPath (← findSysroot)
  let chal ← importModules #[{ module := chalM, importAll := true }] {} (level := .private)
  let sol ← importModules #[{ module := solM, importAll := true }] {} (level := .private)
  let bad ← IO.mkRef (0 : Nat)
  let check (label : String) (ok : Bool) : IO Unit := do
    unless ok do
      IO.println s!"  FAIL  {label}"
      bad.modify (· + 1)
  IO.println s!"[1] {solM}: {sol.header.moduleNames.size} modules"
  check s!"{chalM} is behind the solution" (!sol.header.moduleNames.contains chalM)
  IO.println s!"[2] {thms.size} theorem statements"
  let mut start := #[]
  for n in thms do
    match chal.find? n, sol.find? n with
    | some (.thmInfo c), some (.thmInfo s) =>
      check s!"{n}: levelParams" (c.levelParams == s.levelParams)
      check s!"{n}: type" (c.type == s.type)
      if c.type == s.type then IO.println s!"  ok    {n}"
      start := start ++ c.type.getUsedConstants
    | _, _ => check s!"{n}: is a theorem in both" false
  let mut project := 0
  let mut library := 0
  for n in reach chal start do
    match chal.find? n, sol.find? n with
    | some c, some s =>
      if isProject (moduleOf chal n) then
        project := project + 1
        check s!"{n}: differs" (same c s)
      else
        library := library + 1
        check s!"{n}: comes from different modules" (moduleOf chal n == moduleOf sol n)
    | _, _ => check s!"{n}: missing" false
  IO.println s!"[3] reachable from the statements: {project} constants of the project, {library} of the libraries"
  IO.println "[4] axioms of the solution"
  for n in thms do
    let ax := (reach sol #[n]).toList.filter fun m => match sol.find? m with
      | some (.axiomInfo _) => true
      | _ => false
    check s!"{n}: {ax}" (ax.all permitted.contains)
    IO.println s!"  {n}: {ax}"
  let k ← bad.get
  IO.println (if k == 0 then "PASS" else s!"FAIL: {k} checks failed")
  return if k == 0 then 0 else 1

end KernelComparator

/-- The entry point. -/
public def main (args : List String) : IO UInt32 :=
  KernelComparator.run (args.headD "comparator_p19.json")
