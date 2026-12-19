import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Data.Json

/-!
  Supplementary declaration audit for Lean 4.34.0-rc1.

  The executable itself imports only the Lean distribution. It loads the proof
  as kernel data with extension initializers disabled. It never asks Lean's
  cached imported-axiom extension for results. See README.md for the trust
  boundary, output schema and reproducibility instructions.
-/

open Lean

namespace ProofAudit

def claims : Array (Name × Name) := #[
  (`PlainHaefliger.solution, `HTSmooth),
  (`DirectQuestion.extend, `DirectAnswer)]

def questions : Array (Name × Name) := #[
  (`PlainHaefliger.Question, `PlainQuestion),
  (`DirectQuestion.Extension, `DirectQuestion)]

def expectedQuestion (n : Name) : IO Name := do
  for i in [:claims.size] do
    if claims[i]!.1 == n then return questions[i]!.1
  throw <| IO.userError s!"Unknown proof root: {n}"

def standards : Array (Name × Name) := #[
  (`propext, `Init.Core), (`Classical.choice, `Init.Prelude), (`Quot.sound, `Init.Core)]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def safety (c : ConstantInfo) : String :=
  if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"

def observe (c : ConstantInfo) : Bool :=
  c.isUnsafe || c.isPartial || c matches .axiomInfo _ | .quotInfo _ | .opaqueInfo _

def validateExpr (n : Name) (e : Expr) : IO Unit := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars then
    throw <| IO.userError s!"Open or unresolved kernel term in {n}"

def getDecl (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.toKernelEnv.find? n | throw <| IO.userError s!"Missing declaration: {n}"
  unless c.name == n do throw <| IO.userError s!"Name mismatch for {n}"
  return c

def origin (env : Environment) (n : Name) : IO Nat := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No origin for {n}"
  unless idx.toNat < env.header.modules.size do
    throw <| IO.userError s!"Invalid module index for {n}"
  return idx.toNat

def quoteString (s : String) : String := (Json.str s).compress

def nameText (n : Name) : String := quoteString n.toString

/-- Extra links used in a conservative replay slice. The 'all' field
on ordinary definitions and theorems is non-kernel display metadata.
Mutual inductives and their constructors, in contrast, are one kernel
declaration. Recursor computation rules are checked as well. -/
def extra (c : ConstantInfo) : IO (Array Name) := do
  let mut xs := #[]
  match c with
  | .inductInfo v => xs := (v.all ++ v.ctors).toArray
  | .ctorInfo v => xs := #[v.induct]
  | .recInfo v =>
    xs := v.all.toArray
    for r in v.rules do
      validateExpr c.name r.rhs
      xs := (xs.push r.ctor) ++ r.rhs.getUsedConstants
  | _ => pure ()
  return (xs.filter (fun n => n != c.name)).toList.eraseDups.toArray

def sameRecord (a b : ConstantInfo) : Bool :=
  match a,b with
  | .axiomInfo x, .axiomInfo y => x == y
  | .defnInfo x, .defnInfo y => x == y
  | .thmInfo x, .thmInfo y => x == y
  | .opaqueInfo x, .opaqueInfo y =>
      x.toConstantVal == y.toConstantVal && x.value == y.value &&
      x.isUnsafe == y.isUnsafe && x.all == y.all
  | .quotInfo x, .quotInfo y =>
      x.toConstantVal == y.toConstantVal && x.kind.ctorIdx == y.kind.ctorIdx
  | .ctorInfo x, .ctorInfo y => x == y
  | .recInfo x, .recInfo y => x == y
  | .inductInfo x, .inductInfo y =>
      x.toConstantVal == y.toConstantVal && x.numParams == y.numParams &&
      x.numIndices == y.numIndices && x.all == y.all && x.ctors == y.ctors &&
      x.numNested == y.numNested && x.isRec == y.isRec && x.isUnsafe == y.isUnsafe &&
      x.isReflexive == y.isReflexive
  | _,_ => false

def moduleInventory (env : Environment) (inputs : Std.HashMap Name ConstantInfo)
    (dir : System.FilePath) : IO Unit := do
  let owners ← IO.FS.Handle.mk (dir / "owners.tsv") .write
  owners.putStrLn "moduleId\tname\tmatch"
  let modules ← IO.FS.Handle.mk (dir / "imports.tsv") .write
  let risk ← IO.FS.Handle.mk (dir / "inventory.tsv") .write
  modules.putStrLn "id\tmodule\tolean\tdeclarations\timportedNames"
  risk.putStrLn "moduleId\tname\tkind\tsafety"
  unless env.header.modules.size == env.header.moduleData.size do
    throw <| IO.userError "Module data mismatch"
  for i in [:env.header.modules.size] do
    let m := env.header.modules[i]!.module
    let md := env.header.moduleData[i]!
    let path ← findOLean m
    let deps : Json := Json.arr (md.imports.map fun j => .str j.module.toString)
    modules.putStrLn s!"{i}\t{nameText m}\t{quoteString path.toString}\t{md.constants.size}\t{deps.compress}"
    for c in md.constants do
      if let some chosen := inputs[c.name]? then
        let identical := sameRecord chosen c
        owners.putStrLn s!"{i}\t{nameText c.name}\t{identical}"
      if observe c then
        risk.putStrLn s!"{i}\t{nameText c.name}\t{kind c}\t{safety c}"
  modules.flush
  risk.flush
  owners.flush

def typeSpec (name : Name) : IO (Name × Array Name) := do
  if name == claims[0]!.1 then
    return (`EndpointTypes.connectivityTarget,
      #[`EndpointTypes.connectivityPositiveRank, `EndpointTypes.connectivityPositiveDegree,
        `EndpointTypes.connectivityOpenEndpoint, `EndpointTypes.connectivityUnframed,
        `EndpointTypes.connectivityConstantNormal])
  if name == claims[1]!.1 then
    return (`EndpointTypes.extensionTarget,
      #[`EndpointTypes.extensionAllRanks, `EndpointTypes.extensionPositiveDegree,
        `EndpointTypes.extensionOpenEndpoint, `EndpointTypes.extensionWrongDimension,
        `EndpointTypes.extensionIgnoreBoundary, `EndpointTypes.extensionUnframed])
  throw <| IO.userError s!"Unexpected claim in type check: {name}"

/-- Read the restatements as data. Inline their local definitions and
compiler-generated proof terms. This never imports Types into a proof
environment. No template constant can be used to justify either answer. -/
def template (dir : System.FilePath) (n : Name) : IO Expr := do
  let (m,_) ← readModuleData (dir / "Types.olean")
  let names := (m.imports.map (·.module)).filter (· != `Init)
  unless names == questions.map (·.2) do
    throw <| IO.userError "Templates must import exactly the two question modules"
  let some (.defnInfo d) := m.constants.find? (·.name == n)
    | throw <| IO.userError s!"No template definition {n}"
  unless d.levelParams.isEmpty && d.safety == .safe && d.type == mkSort .zero do
    throw <| IO.userError s!"Invalid template {n}"
  let mut v := d.value
  for _ in [:m.constants.size + 1] do
    let mut replacements : Std.HashMap Name Expr := {}
    for q in v.getUsedConstants do
      let some c := m.constants.find? (·.name == q) | continue
      unless c.levelParams.isEmpty && !c.isUnsafe && !c.isPartial do
        throw <| IO.userError s!"Invalid local template dependency {q}"
      let w ← match c with
        | .defnInfo a => pure a.value
        | .thmInfo a => do
          unless q.toString.contains "._proof_" do
            throw <| IO.userError s!"Unexpected template proof {q}"
          pure a.value
        | _ => throw <| IO.userError s!"Unexpected template declaration {q}"
      validateExpr q w
      replacements := replacements.insert q w
    if replacements.isEmpty then return v
    let subs := replacements
    v := v.replace fun t => match t with
      | .const q [] => subs[q]?
      | _ => none
  throw <| IO.userError s!"Recursive local definitions in {n}"

def checkProposition (env : Environment) (n : Name) (v : Expr) : IO Unit := do
  validateExpr n v
  for q in v.getUsedConstants do
    if (claims ++ questions).any (fun a => a.1 == q) then
      throw <| IO.userError s!"Self-referential target or answer dependency in template {n}: {q}"
    unless (env.toKernelEnv.find? q).isSome do
      throw <| IO.userError s!"Missing template dependency {n}: {q}"
  let .ok s := Kernel.check env {} v
    | throw <| IO.userError s!"Kernel rejected independent proposition {n}"
  unless Kernel.isDefEqGuarded env {} s (.sort .zero) do
    throw <| IO.userError s!"Template is not a proposition: {n}"

def typeChecks (env : Environment) (dir : System.FilePath) (tag : String)
    (n : Name) (actual : Expr) : IO Unit := do
  let (expected,controls) ← typeSpec n
  let v ← template dir expected
  checkProposition env expected v
  unless Kernel.isDefEqGuarded env {} actual v do
    throw <| IO.userError s!"Theorem statement differs from independent template {expected}"
  IO.println s!"{tag}: type matches {expected}"
  for m in controls do
    let wrong ← template dir m
    checkProposition env m wrong
    let .ok false := Kernel.isDefEq env {} actual wrong
      | throw <| IO.userError s!"Kernel did not reject incorrect statement {m}"
    IO.println s!"{tag}: wrong type rejected: {m}"
  let extra := Expr.forallE `unauthorizedPremise (.const `False []) v .default
  checkProposition env n extra
  let .ok false := Kernel.isDefEq env {} actual extra
    | throw <| IO.userError s!"Kernel did not reject extra False premise for {n}"
  IO.println s!"{tag}: extra premise rejected: {n}"

/-- Check that each root is a closed theorem of a proposition whose proof
infers a type definitionally equal to the stored statement in the kernel. -/
def checkClaims (env : Environment) (dir : System.FilePath) (tag : String)
    (targets : Array (Name × Name) := claims) : IO Unit := do
  let out ← IO.FS.Handle.mk (dir / s!"proof-types-{tag}.txt") .write
  for (name, _) in targets do
    let .thmInfo v ← getDecl env name | throw <| IO.userError s!"Not a theorem: {name}"
    unless v.levelParams.isEmpty do
      throw <| IO.userError s!"Unexpected top-level universe parameters for {name}"
    let q ← expectedQuestion name
    unless v.type == mkConst q do
      throw <| IO.userError s!"{name} does not have the exact named type {q}"
    let .defnInfo prop ← getDecl env q
      | throw <| IO.userError s!"Question must be a definition: {q}"
    unless prop.levelParams.isEmpty && prop.type == mkSort .zero do
      throw <| IO.userError s!"Unexpected signature for {q}"
    validateExpr name v.type
    validateExpr name v.value
    typeChecks env dir tag name v.type
    let .ok s := Kernel.check env {} v.type
      | throw <| IO.userError s!"Kernel rejected statement of {name}"
    unless Kernel.isDefEqGuarded env {} s (.sort .zero) do
      throw <| IO.userError s!"Statement is not in Prop: {name}"
    let .ok t := Kernel.check env {} v.value
      | throw <| IO.userError s!"Kernel rejected proof of {name}"
    unless Kernel.isDefEqGuarded env {} t v.type do
      throw <| IO.userError s!"Proof type mismatch: {name}"
    out.putStrLn s!"{name}\ndeclared: {v.type}\ninferred: {t}\n"
    IO.println s!"{tag}: checked proof and statement of {name}"
  out.flush

def guardSafety (env core : Environment) (c : ConstantInfo) (m : Name) : IO Unit := do
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Prohibited declaration {c.name}, safety {safety c}"
  match c with
  | .axiomInfo v =>
    unless standards.contains (v.name,m) do
      throw <| IO.userError s!"Unexpected axiom: {v.name} in {m}"
    let .axiomInfo original ← getDecl core v.name
      | throw <| IO.userError s!"Missing reference axiom {v.name}"
    unless original == v do
      throw <| IO.userError s!"Nonstandard axiom type or universe in {v.name}"
    IO.println s!"Checked reference axiom {v.name} ({m}): {v.type}"
  | .quotInfo v =>
    unless #[`Quot,`Quot.mk,`Quot.lift,`Quot.ind].contains v.name do
      throw <| IO.userError s!"Unexpected quotient primitive {v.name}"
    let .quotInfo u ← getDecl core v.name
      | throw <| IO.userError s!"Missing reference quotient {v.name}"
    unless sameRecord c (.quotInfo u) do
      throw <| IO.userError s!"Unexpected quotient primitive type: {v.name}"
  | _ => pure ()
  for (n,expected) in claims ++ questions do
    if c.name == n && m != expected then
      throw <| IO.userError s!"Wrong module for {n}: {m}"
  unless env.header.trustLevel == 0 do
    throw <| IO.userError "Nonzero kernel trust setting"

/-- These declarations exist in Lean's imports even in clean projects.
The trial calls exercise the same rejection path as the real walk. -/
def negativeControls (env core : Environment) : IO Unit := do
  for n in #[`sorryAx, `Lean.trustCompiler, `Lean.ofReduceBool, `Lean.ofReduceNat, `lcProof] do
    let c ← getDecl env n
    let i ← origin env n
    let denied ← try
      guardSafety env core c env.header.modules[i]!.module
      pure false
    catch _ => pure true
    unless denied do throw <| IO.userError s!"Negative control accepted: {n}"
    IO.println s!"Negative control rejected: {n}"

/-- Iterative traversal. References in the declared type, proof or
definition body, and inductive metadata get separate edge columns. -/
def walk (env core : Environment) (dir : System.FilePath) :
    IO (Std.HashMap Name ConstantInfo) := do
  let file ← IO.FS.Handle.mk (dir / "graph.tsv") .write
  file.putStrLn "id\tname\tmoduleId\tkind\tsafety\ttypeHash\tvalueHash\ttypeEdges\tvalueEdges\textraEdges"
  let mut inputs : Std.HashMap Name ConstantInfo := {}
  let mut ids : Std.HashMap Name Nat := {}
  let mut todo : Array Name := #[]
  for (n, _) in claims do
    ids := ids.insert n todo.size
    todo := todo.push n
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    let c ← getDecl env n
    let idx ← origin env n
    guardSafety env core c env.header.modules[idx]!.module
    validateExpr n c.type
    let v := c.value? (allowOpaque := true)
    if let some body := v then validateExpr n body
    let valueHash := v.elim "-" (fun z => toString (hash z))
    let mut line := s!"{i}\t{nameText n}\t{idx}\t{kind c}\t{safety c}\t{hash c.type}\t{valueHash}"
    for refs in #[c.type.getUsedConstants,v.elim #[] Expr.getUsedConstants,← extra c] do
      let mut neighbors := #[]
      for q in refs do
        let j := ids[q]?.getD todo.size
        if j == todo.size then
          ids := ids.insert q j
          todo := todo.push q
        neighbors := neighbors.push (toString j)
      line := line ++ "\t" ++ String.intercalate "," neighbors.toList
    file.putStrLn line
    inputs := inputs.insert n c
    i := i+1
    if i % 25000 == 0 then
      IO.println s!"Visited {i} kernel declarations, discovered {todo.size}"
  file.flush
  unless inputs.size == todo.size && ids.size == todo.size do
    throw <| IO.userError "Non-bijective node assignment"
  IO.println s!"Walked {inputs.size} declarations"
  return inputs

/-- Independently recover each root closure from the private kernel terms.
This second pass does not consume the serialized graph. Python checks both
closures again using the serialized edge columns. -/
def reachable (inputs : Std.HashMap Name ConstantInfo) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let some n := todo.back? | throw <| IO.userError "Broken worklist"
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := inputs[n]? | throw <| IO.userError s!"Missing reference {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then
      todo := todo ++ v.getUsedConstants
    todo := todo ++ (← extra c)
  return seen

/-- Recheck all declaration records in this slice. The earlier graph walk
has rejected unsafe and partial declarations before the replay routine can
skip them. Recursors and constructors are independently regenerated. -/
def replaySlice (base : Kernel.Environment) (inputs : Std.HashMap Name ConstantInfo) :
    IO Kernel.Environment := do
  let k ← base.replay inputs
  for (n, before) in inputs do
    let some after := k.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless sameRecord before after do
      throw <| IO.userError s!"Stored data changed during replay: {n}"
  return k

/-- Replay a complete root closure in its own empty trust-zero kernel.
No environment or pre-replayed common base is passed in. -/
def freshBranch (inputs : Std.HashMap Name ConstantInfo) (dir : System.FilePath)
    (i : Nat) : IO Unit := do
  let e ← mkEmptyEnvironment 0
  unless e.header.trustLevel == 0 && e.header.modules.isEmpty do
    throw <| IO.userError "Unexpected base environment"
  let base := e.toKernelEnv
  for (n, _) in inputs do
    if (base.find? n).isSome then
      throw <| IO.userError s!"Existing record in fresh environment: {n}"
  IO.println s!"Starting independent fresh replay {i} with {inputs.size} records."
  (← IO.getStdout).flush
  let branch ← replaySlice base inputs
  for other in #[claims[1-i]!.1, questions[1-i]!.1] do
    if (branch.find? other).isSome then
      throw <| IO.userError s!"Branch contains an endpoint of the other proof: {other}"
  checkClaims (Environment.ofKernelEnv branch) dir s!"replayed-{i}" #[claims[i]!]
  IO.println s!"Fresh replay {i}: {inputs.size} records checked."
  (← IO.getStdout).flush

def fresh (inputs : Std.HashMap Name ConstantInfo) (dir : System.FilePath) : IO Unit := do
  let connectivity ← reachable inputs claims[0]!.1
  let extension ← reachable inputs claims[1]!.1
  let flags ← IO.FS.Handle.mk (dir / "reach.tsv") .write
  flags.putStrLn "name\tmask"
  let mut shared : Std.HashMap Name ConstantInfo := {}
  let mut left : Std.HashMap Name ConstantInfo := {}
  let mut right : Std.HashMap Name ConstantInfo := {}
  for (n, c) in inputs do
    let a := connectivity.contains n
    let b := extension.contains n
    let mask : Nat := (if a then 1 else 0) + (if b then 2 else 0)
    flags.putStrLn s!"{nameText n}\t{mask}"
    match a, b with
    | true, true => shared := shared.insert n c
    | true, false => left := left.insert n c
    | false, true => right := right.insert n c
    | false, false => throw <| IO.userError s!"Extraneous node: {n}"
  flags.flush
  IO.println s!"Shared records, replayed twice: {shared.size}."
  IO.println s!"Separate branches: {left.size} only for connectivity, {right.size} only for extension."
  for i in [:2] do
    let mut selection := shared
    for (n,c) in (if i == 0 then left else right) do
      selection := selection.insert n c
    let scope := if i == 0 then connectivity else extension
    unless selection.size == scope.size do
      throw <| IO.userError "Replay branch cardinality disagrees with reachability"
    for n in scope do
      unless selection.contains n do
        throw <| IO.userError s!"Missing declaration for branch {i}: {n}"
    freshBranch selection dir i
  let types ← IO.FS.readFile (dir / "proof-types-replayed-0.txt")
  let more ← IO.FS.readFile (dir / "proof-types-replayed-1.txt")
  IO.FS.writeFile (dir / "proof-types-replayed.txt") (types ++ more)
  IO.FS.writeFile (dir / "branches.ok") s!"{shared.size}\n{left.size}\n{right.size}\n"
  IO.println s!"Replayed all {inputs.size} selected records. The two endpoint proofs were checked separately."

end ProofAudit

open ProofAudit
def main (args : List String) : IO Unit := do
  let [d] := args | throw <| IO.userError "Usage: Walk.lean OUTPUT_DIR"
  let dir := System.FilePath.mk d
  let some root ← IO.getEnv "LEAN_SYSROOT" | throw <| IO.userError "Set LEAN_SYSROOT explicitly"
  initSearchPath root
  IO.FS.createDirAll dir
  let core ← importModules #[{module := `Init.Core}] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let env ← importModules (claims.map fun p => {module := p.2}) {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  IO.println s!"Lean {Lean.versionString}, {env.header.modules.size} modules; kernel trust {env.header.trustLevel}"
  negativeControls env core
  checkClaims env dir "imported"
  let inputs ← walk env core dir
  moduleInventory env inputs dir
  fresh inputs dir
  IO.FS.writeFile (dir / "kernel.ok") s!"{Lean.versionString}\n{inputs.size}\n"
