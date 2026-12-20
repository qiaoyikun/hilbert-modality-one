import HilbertModality
import Lean.Util.CollectAxioms

/-! Traverse every theorem in the imported project modules, including private lemmas. -/
open Lean

run_cmd
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HilbertModality).isPrefixOf mod then
      count := count + 1
      for c in data.constants do
        match c with
        | .thmInfo v => names := names.push v.name
        | _ => pure ()
  if names.isEmpty then throwError "No project theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.size} theorem declarations in {count} project modules. Axioms {s.axioms}"
