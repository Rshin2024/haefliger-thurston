import HTSmooth
import Lean.DeclarationRange

open Lean in
run_cmd do
  let env ← getEnv
  let ms := env.header.moduleNames
  for i in [:ms.size] do
    let m := ms[i]!
    if !m.getPrefix.isAnonymous then continue
    for c in env.header.moduleData[i]!.constants do
      if let some p ← findDeclarationRanges? c.name then
        let s := p.selectionRange
        IO.println s!"range\t{m}\t{c.name}\t{s.pos.line}\t{s.pos.column}\t{s.endPos.line}\t{s.endPos.column}\t{p.range.pos.line}\t{p.range.endPos.line}"
