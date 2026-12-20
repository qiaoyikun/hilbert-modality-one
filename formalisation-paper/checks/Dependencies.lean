import Lean

/-!
Read the compiled project declarations and emit a tab-separated list of project references.
As in Checks/Replay.lean, omit unsafe and partial code.
The first three columns give the module, constant name and kind. The last two give the
project constants mentioned in its type and value. This is a syntactic dependency report,
independent of the axiom audit and the kernel replay. Run after building HilbertModality.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut work : List Name := [`HilbertModality]
  let mut seen : NameSet := {}
  let mut allNames : NameSet := {}
  let mut data : Array (Name × ModuleData) := #[]
  while !work.isEmpty do
    let n :: tail := work | throw <| IO.userError "empty work list"
    work := tail
    if seen.contains n || !(`HilbertModality).isPrefixOf n then continue
    seen := seen.insert n
    let (md, _) ← readModuleData (← findOLean n)
    data := data.push (n, md)
    for c in md.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Excluded theorem {c.name}"
        continue
      allNames := allNames.insert c.name
    work := md.imports.toList.map (·.module) ++ work
  let names := allNames
  let refs := fun e : Expr ↦
    String.intercalate " " ((e.getUsedConstants.filter (names.contains ·)).toList.map toString)
  for (n, md) in data do
    for c in md.constants do
      if c.isUnsafe || c.isPartial then continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | _ => "other"
      let body := (c.value?.map refs).getD ""
      IO.println s!"{n}\t{c.name}\t{kind}\t{refs c.type}\t{body}"
