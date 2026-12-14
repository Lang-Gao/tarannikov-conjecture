import Lean
import Lean.Replay

open Lean

/-- Recheck all new constants in a fresh kernel environment containing only upstream modules. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  if mods.isEmpty then throw <| IO.userError "Pass the compiled project modules."
  let mut imps : Array Import := #[]
  let mut nComp := 0
  let mut nDup := 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    unless m.getRoot == `Tarannikov do throw <| IO.userError s!"Unexpected module {m}"
    let (d, _) ← readModuleData (← findOLean m)
    for i in d.imports do
      if i.module.getRoot == `Tarannikov then
        unless mods.contains i.module do
          throw <| IO.userError s!"Project import missing from replay: {i.module}"
      else
        unless i.module.getRoot == `Mathlib || i.module.getRoot == `Init do
          throw <| IO.userError s!"Unexpected external import: {i.module}"
        unless imps.any (fun j => j.module == i.module) do imps := imps.push i
    for c in d.constants do
      if c.isPartial then throw <| IO.userError s!"Partial constant: {c.name}"
      if c.isUnsafe then
        let nm := c.name.toString
        unless (nm.splitOn "._cstage").length > 1 || (nm.splitOn "._spec_").length > 1 ||
            (nm.splitOn "._elambda_").length > 1 do
          throw <| IO.userError s!"Unexpected executable helper: {c.name}"
        nComp := nComp + 1
        continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"New axiom: {c.name}"
      if let some prev := decls[c.name]? then
        unless prev.type == c.type && prev.value? == c.value? do
          throw <| IO.userError s!"Nonidentical redundant declaration: {c.name}"
        nDup := nDup + 1
      decls := decls.insert c.name c
  IO.println s!"Compiler data skipped: {nComp}, identical repeated constants: {nDup}."
  let base ← importModules imps {} 0
  for (n, _) in decls.toList do
    if base.contains n then throw <| IO.userError s!"Already present: {n}"
  let checked ← Environment.replay decls base
  for (n, _) in decls.toList do
    unless checked.contains n do throw <| IO.userError s!"Missing from kernel: {n}"
  IO.println s!"Kernel replay passed, {mods.length} modules and {decls.size} constants."
