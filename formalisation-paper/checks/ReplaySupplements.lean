import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Replay the seven report proofs (default) or the three project check files
(argument `project`) over their declared imports.
This is a separate run from the original project's Checks/Replay.lean.
Each .olean is supplied directly. None may be in the base environment.
-/

open Lean

def main (args : List String) : IO Unit := do
  let (dir, label, files, targets) ← match args with
    | [dir, "project"] => pure (dir, "project checks",
        #["OrbitOpenness", "Counts", "Proofs"],
        #[`HilbertModality.Verification.lawOrbit_open_in_closure,
          `HilbertModality.Verification.stratum_finite_of_zero,
          `HilbertModality.Verification.stratum_le_of_lifting,
          `HilbertModality.Counts.f_formula_17, `HilbertModality.Counts.f_sharp_17])
    | [dir] => pure (dir, "supplements",
        #["DenseFibres", "EtaleDerivations", "Correspondence", "PencilLift",
          "BinaryFamilies", "WeightedCurve", "Continuum"],
        #[`ModalityPaper.vanishingIdeal_of_fibrewise_principal_open,
          `ModalityPaper.existsUnique_extension_of_formallyEtale,
          `ModalityPaper.existsUnique_extension_of_isSeparable, `ModalityPaper.shape_summary,
          `ModalityPaper.real_exception_bound, `ModalityPaper.pencil_lower_by_lifting,
          `ModalityPaper.binary_avoidance, `ModalityPaper.binary_after,
          `ModalityPaper.Weighted.rowA_curve, `ModalityPaper.Weighted.annihilator,
          `ModalityPaper.Weighted.no_simultaneous_lifts, `ModalityPaper.continuum_iff_positive,
          `ModalityPaper.continuum_iff_off_list])
    | _ => throw <| IO.userError "Expected the directory of .olean files and optional 'project'"
  initSearchPath (← findSysroot)
  let mut modules : Array ModuleData := #[]
  let mut imports : Array Import := #[]
  for f in files do
    let (data, _) ← readModuleData (System.FilePath.mk dir / (f ++ ".olean"))
    modules := modules.push data
    for imp in data.imports do
      unless imports.any (·.module == imp.module) do imports := imports.push imp
  let base ← importModules imports {} (trustLevel := 0)
  if base.header.moduleNames.any (fun n ↦ files.contains n.toString) then
    throw <| IO.userError "Auxiliary proof imported before replay"
  let mut kernel := base.toKernelEnv
  let mut names : NameSet := {}
  let mut thms : Array Name := #[]
  let mut total := 0
  let mut copies := 0
  for data in modules, file in files do
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut count := 0
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Excluded theorem {c.name}"
        continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"Auxiliary axiom {c.name}"
      if let some d := kernel.find? c.name then
        unless c.type == d.type && c.levelParams == d.levelParams && c.value? == d.value? do
          throw <| IO.userError s!"Conflicting copy of {c.name}"
        copies := copies + 1
        continue
      if let .thmInfo _ := c then
        thms := thms.push c.name
        count := count + 1
      batch := batch.insert c.name c
      names := names.insert c.name
    if count == 0 then throw <| IO.userError s!"No new theorem in {file}"
    let env ← (Environment.ofKernelEnv kernel).replay batch
    kernel := env.toKernelEnv
    for (n, _) in batch do
      unless (kernel.find? n).isSome do throw <| IO.userError s!"Replay omitted {n}"
    total := total + batch.size
    IO.println s!"{file} — {batch.size} declarations, {count} theorems"
  for n in targets do
    unless names.contains n do throw <| IO.userError s!"Missing auxiliary proof {n}"
  let (_, s) := ((thms.forM CollectAxioms.collect).run (Environment.ofKernelEnv kernel)).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Replayed {total} declarations in {files.size} {label}, including {thms.size} theorem names"
  IO.println s!"Identical copies skipped {copies}. Axioms {s.axioms}"
