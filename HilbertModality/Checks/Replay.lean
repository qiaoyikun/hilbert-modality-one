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
  if base.header.moduleNames.any ((`FiniteHilbert).isPrefixOf ·) then
    throw <| IO.userError "Unexpected import from the finite-type project"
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
  for n in #[`HilbertModality.MainResults.threshold, `HilbertModality.MainResults.one_parameter,
      `HilbertModality.MainResults.embedding_bound, `HilbertModality.MainResults.quadratic_examples,
      `HilbertModality.MainResults.quadratic_threshold, `HilbertModality.MainResults.conditional_limits,
      `HilbertModality.ScalarTail.exists_power, `HilbertModality.ScalarTail.chain_of_power,
      `HilbertModality.ScalarTail.scalar_tail, `HilbertModality.ScalarTail.Chain.span,
      `HilbertModality.ScalarTail.Chain.rank_one, `HilbertModality.ScalarTail.Chain.decompose,
      `HilbertModality.ScalarTail.Chain.annihilate, `HilbertModality.ScalarTail.Chain.mixed,
      `HilbertModality.ScalarTail.Chain.graded,
      `HilbertModality.MainResults.quadratic_pencils,
      `HilbertModality.MainResults.terminal_formula,
      `HilbertModality.MainResults.terminal_threshold,
      `HilbertModality.MainResults.terminal_cases,
      `HilbertModality.MainResults.terminal_one_iff,
      `HilbertModality.MainResults.binary_terminal,
      `HilbertModality.MainResults.quadratic_formula,
      `TerminalGeometry.automorphism_dimension,
      `TerminalGeometry.Presentation.local_coordinates,
      `TerminalGeometry.Presentation.modality_by_open_ideals,
      `TerminalGeometry.Parameters.classOrbit_presentation,
      `TerminalGeometry.Parameters.generic_unique,
      `TerminalGeometry.Parameters.local_parameters,
      `TerminalGeometry.Terminal.Paired.dual_shifts,
      `TerminalGeometry.Terminal.Paired.recognition,
      `TerminalGeometry.Terminal.Paired.strict_minima,
      `TerminalGeometry.Terminal.Shape.uniform_formula,
      `TerminalGeometry.Terminal.Shape.uniform_boundary,
      `TerminalGeometry.Terminal.Shape.uniform_dense,
      `TerminalGeometry.Terminal.Shape.direct_extrema,
      `TerminalGeometry.Terminal.Shape.unique_stratum,
      `TerminalGeometry.Terminal.Shape.smaller_finite,
      `TerminalGeometry.Terminal.Shape.one_dense,
      `TerminalGeometry.Terminal.Shape.one_constructible,
      `TerminalGeometry.Terminal.Shape.finite_exceptional,
      `TerminalGeometry.Terminal.Shape.one_classification,
      `TerminalGeometry.Terminal.Paired.count_eq,
      `TerminalGeometry.Terminal.Shape.restriction_bound,
      `TerminalGeometry.Terminal.Shape.off_top_count,
      `TerminalGeometry.Terminal.Shape.integral_dense,
      `TerminalGeometry.Terminal.Shape.irregular_field,
      `TerminalGeometry.Terminal.Shape.one_incoming,
      `TerminalGeometry.Terminal.Shape.generic_arrows,
      `TerminalGeometry.TerminalQuartic.arrow_iff,
      `TerminalGeometry.TerminalQuartic.dimensions,
      `TerminalGeometry.TerminalQuartic.Relation.arrow_iff,
      `TerminalGeometry.TerminalQuartic.Relation.dimensions,
      `TerminalGeometry.Terminal.Quadrics.distinct_cost,
      `TerminalGeometry.Terminal.Quadrics.repeated_cost,
      `TerminalGeometry.Terminal.Quadrics.two_drops,
      `TerminalGeometry.Terminal.Flow.derivation_dimension,
      `TerminalGeometry.Terminal.Flow.stabilizer_dimension,
      `TerminalGeometry.Terminal.Flow.monomial_dimension,
      `TerminalGeometry.Terminal.Paired.dual_coordinate,
      `TerminalGeometry.Terminal.Paired.powers_coordinate,
      `TerminalGeometry.Terminal.Paired.dual_form_iff,
      `TerminalGeometry.IntegralTable.of_quotient,
      `TerminalGeometry.BinaryPencil.covers,
      `TerminalGeometry.BinaryPencil.dual_eq,
      `TerminalGeometry.BinaryPencil.project_fiber,
      `TerminalGeometry.BinaryPencil.project_le,
      `TerminalGeometry.BinaryPencil.project_arrow,
      `TerminalGeometry.BinaryPencil.project_moduli,
      `TerminalGeometry.BinaryPencil.square_criterion,
      `TerminalGeometry.BinaryPencil.real_obstruction,
      `TerminalGeometry.BinaryPencil.law_dimensions,
      `TerminalGeometry.TernaryCubic.unique_normal_form,
      `TerminalGeometry.TernaryCubic.eight_singular,
      `TerminalGeometry.TernaryCubic.Vertex.signature,
      `TerminalGeometry.TernaryCubic.dimensions,
      `TerminalGeometry.TernaryCubic.definition_fields,
      `TerminalGeometry.TernaryCubic.Input.recover_correct,
      `TerminalGeometry.TernaryCubic.Input.rank_correct,
      `TerminalGeometry.TernaryCubic.Input.classify_iff,
      `TerminalGeometry.TernaryCubic.Input.dual_classify_iff,
      `TerminalGeometry.Congruence.square_mod,
      `TerminalGeometry.Congruence.symmetrize,
      `TerminalGeometry.Congruence.simultaneous,
      `TerminalGeometry.SingularPencil.shear,
      `TerminalGeometry.SingularPencil.AllSingular.normal_four,
      `TerminalGeometry.SingularPencil.unique,
      `TerminalGeometry.SingularPencil.FourVariables.counts,
      `TerminalGeometry.Segre.Four.ternary_count,
      `TerminalGeometry.Segre.Four.score_complete,
      `TerminalGeometry.Segre.Four.generic_eq,
      `TerminalGeometry.Segre.Four.repeated_count,
      `TerminalGeometry.Segre.Four.counts,
      `TerminalGeometry.Segre.Five.collision,
      `TerminalGeometry.Coordinates.Leading.plane] do
    let some (.thmInfo _) := decls[n]?
      | throw <| IO.userError s!"Missing proof of {n}"
    pure ()
  for (n, _) in decls do
    unless (kernel.find? n).isSome do throw <| IO.userError s!"Missing after replay: {n}"
  IO.println s!"Checked {decls.size} distinct declarations from {modules.size} project modules"
  IO.println s!"Found {theorems} theorem entries, including {copies} identical repeats"
  IO.println "Kernel replay succeeded"
