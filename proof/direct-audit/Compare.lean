import Lean.Environment
import Lean.Data.Json

/-!
Compare the declarations in independently elaborated copies of local
single-part project modules. Extension data are intentionally separate.
-/

open Lean

namespace Recheck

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

def check (before nextDir : System.FilePath) (name : String) : IO Unit := do
  let path := name ++ ".olean"
  let (old,_) ← readModuleData (before / path)
  let (now,_) ← readModuleData (nextDir / path)
  if old.isModule || now.isModule then
    throw <| IO.userError "Expected the project's single-part modules"
  unless old.imports.map (·.module) == now.imports.map (·.module) do
    throw <| IO.userError s!"Import change in {name}"
  let mut table : Std.HashMap Name ConstantInfo := {}
  for c in old.constants do table := table.insert c.name c
  let mut changed := 0
  for c in now.constants do
    match table[c.name]? with
    | none =>
      IO.println s!"NEW\t{name}\t{(Json.str c.name.toString).compress}"
      changed := changed+1
    | some d =>
      if !sameRecord c d then
        IO.println s!"DIFFERENT\t{name}\t{(Json.str c.name.toString).compress}\t{c.type == d.type}\t{c.value? true == d.value? true}"
        changed := changed+1
      table := table.erase c.name
  for (c, _) in table do
    IO.println s!"MISSING\t{name}\t{(Json.str c.toString).compress}"
    changed := changed+1
  IO.println s!"CHECK\t{name}\t{old.constants.size}\t{now.constants.size}\t{changed}"

end Recheck

def main (args : List String) : IO Unit := do
  let before :: after :: names := args
    | throw <| IO.userError "Expected original and new object directories and a module list"
  for name in names do Recheck.check before after name
