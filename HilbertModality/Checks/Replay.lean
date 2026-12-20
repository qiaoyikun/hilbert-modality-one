import Lean.Replay

/-!
Replay the project from its compiled declarations. The initial environment
contains the external dependencies only. As in Lean.Environment.replay,
exclude unsafe and partial compiler code. Check every theorem, including
the private ones. Identical copies of generated lemmas are replayed once.

Run after `lake build` with `lake env lean --run Checks/Replay.lean`.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  -- Process the project imports in dependency order without importing their proofs.
  let mut work : List (Name ⊕ ModuleData) := [.inl `HilbertModality]
  let mut seen : NameSet := {}
  let mut imports : Array Import := #[]
  let mut modules : Array ModuleData := #[]
  while !work.isEmpty do
    let item :: rest := work | throw <| IO.userError "Missing module"
    work := rest
    match item with
    | .inl n =>
      if seen.contains n then continue
      seen := seen.insert n
      if !(`HilbertModality).isPrefixOf n then
        imports := imports.push { module := n }
        continue
      let (data, _) ← readModuleData (← findOLean n)
      work := data.imports.toList.map (fun i ↦ .inl i.module) ++ .inr data :: work
    | .inr data => modules := modules.push data
  let base ← importModules imports {} (trustLevel := 0)
  if base.header.moduleNames.any ((`HilbertModality).isPrefixOf ·) then
    throw <| IO.userError "Unexpected project import"
  let mut kernel := base.toKernelEnv
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut copies := 0
  for data in modules do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then
          throw <| IO.userError s!"Unexpected theorem excluded {c.name}"
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Project axiom {c.name}"
      if let .thmInfo _ := c then theorems := theorems + 1
      if let some d := decls[c.name]? then
        unless c.type == d.type && c.levelParams == d.levelParams && c.value? == d.value? do
          throw <| IO.userError s!"Different copies of {c.name}"
        if let .thmInfo _ := c then copies := copies + 1
        continue
      decls := decls.insert c.name c
      batch := batch.insert c.name c
    -- Keep all kernel declarations. The elaborator's index of private names is
    -- local to a file, so give each module a fresh index.
    let env ← (Environment.ofKernelEnv kernel).replay batch
    kernel := env.toKernelEnv
  unless decls.contains `HilbertModality.intrinsicFiniteClassification &&
      decls.contains `HilbertModality.finiteClassification &&
      decls.contains `HilbertModality.remainingInfinitude &&
      decls.contains `HilbertModality.infinite_isomorphism_classes &&
      decls.contains `HilbertModality.finite_nonempty_classes_iff_shape &&
      decls.contains `HilbertModality.classCount_correct do
    throw <| IO.userError "Missing finite-classification theorems"
  for n in #[`HilbertModality.higherModalityBounds, `HilbertModality.residualBounds,
      `HilbertModality.classificationStatement, `HilbertModality.exactTwoStatement,
      `HilbertModality.fiveStatements, `HilbertModality.modality_at_most_one_iff_shape] do
    unless decls.contains n do throw <| IO.userError s!"Missing classification theorem {n}"
  unless decls.contains `HilbertModality.Examples.filteredExample do
    throw <| IO.userError "Missing proof of the filtered example"
  for n in #[`HilbertModality.Counts.count_one, `HilbertModality.Counts.count_at_most_one,
      `HilbertModality.Counts.counts, `HilbertModality.Counts.series_tests,
      `HilbertModality.Counts.numerator] do
    unless decls.contains n do throw <| IO.userError s!"Missing enumeration theorem {n}"
  for (n, _) in decls do
    unless (kernel.find? n).isSome do throw <| IO.userError s!"Missing after replay: {n}"
  IO.println s!"Checked {decls.size} distinct declarations from {modules.size} project modules"
  IO.println s!"Found {theorems} theorem entries, including {copies} identical repeats"
  IO.println "Kernel replay succeeded"
