import HilbertModality.Tables

/-! Executable tests of the numerical transcription only. No geometric conclusions. -/
open HilbertModality

private def compositions : ℕ → List HF
  | 0 => [[]]
  | n+1 => (compositions n).flatMap fun tail =>
    match tail with
    | [] => [[1]]
    | a :: rest => [1 :: a :: rest, (a+1) :: rest]

private def tags (H : HF) : List String :=
  let names := ["field","F1","F2","F3","F4","F5","F6","F7","F8","F9","F10","F11","F12",
                "A","B","C","D","E","F","G"]
  (names.zip (finiteTests ++ oneTests)).filterMap fun (name, test) =>
    if test H then some name else none

private def label (H : HF) : String :=
  if !admissibleTest H then "invalid" else
  match tags H with
  | [] =>
    let k := (H.drop 2).count 2 + 1
    let s := (H.drop 2).count 1
    if 3 ≤ k && H == narrow k s && exactTwoRange k s then "2" else ">=2"
  | [name] => name
  | _ => "overlap"

private def smallTable (emit : Bool) : IO Unit := do
  let mut seen := 0
  let mut zeroCount := 0
  let mut one := 0
  let mut exact := 0
  let mut rest := 0
  for m in [:15] do
    for tail in compositions m do
      seen := seen + 1
      let H := 1 :: tail
      let tag := label H
      if tag == "invalid" then continue
      if tag == "overlap" then throw (IO.userError s!"Overlapping templates at {H}")
      if tag == ">=2" then rest := rest + 1
      else if tag == "2" then exact := exact + 1
      else if tag.length == 1 then one := one + 1
      else zeroCount := zeroCount + 1
      if emit then IO.println s!"{String.intercalate "," (H.map toString)}\t{tag}"
  if (seen,zeroCount,one,exact,rest) != (16384,178,72,3,509) then
    throw (IO.userError s!"Unexpected totals {(seen,zeroCount,one,exact,rest)}")
  if !emit then
    IO.println s!"{seen} candidates, {zeroCount} finite, {one} one, {exact} exact two, {rest} other excluded"

private def samples : IO Unit := do
  let tests : List (HF × String) := [
    ([], "invalid"), ([0], "invalid"), ([1,0], "invalid"), ([1,1,0], "invalid"),
    ([1,2,4], "invalid"), ([1,2,2,3], "invalid"), ([1,3,6,9,13], "invalid"),
    ([1], "field"), ([1,8], "F1"), ([1,2,1], "F2"), ([1,3,3], "G"),
    ([1,2,2,2,1,1], "A"), ([1,3,2,2,1], "2"), ([1,4,9,16], "G"),
    ([1,2,3,2,1], "B"), ([1,2,3,2,1,1], "F7"), ([1,2,3,2,1,1,1], "B"),
    ([1,2,3,3,3,1,1,1], ">=2"), ([1,2,3,3,2,2,2], ">=2"),
    (narrow 3 0, "F10"), (narrow 3 2, "E"), (narrow 4 2, "2"),
    (narrow 5 3, "2"), (narrow 5 4, "E"),
    ([1,2,3] ++ block 2 5 ++ block 1 2, ">=2"),
    ([1,2,3] ++ block 2 5 ++ block 1 7, "B"),
    ([1,2,3] ++ block 2 5 ++ block 1 8, ">=2"),
    ([1,2,3] ++ block 2 5 ++ block 1 9, "B")]
  for (H, expected) in tests do
    if label H != expected then
      throw (IO.userError s!"{H}: expected {expected}, got {label H}")
  IO.println s!"{tests.length} syntax, boundary and example checks passed"

def main (args : List String) : IO Unit := do
  match args with
  | [] => samples; smallTable false
  | ["table"] => smallTable true
  | ["growth"] =>
    for i in [1:33] do
      for h in [1:65] do
        IO.println s!"{i} {h} {macaulay i h}"
  | ["stream"] =>
    let input ← IO.getStdin
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      let some H := (line.trim.splitOn ",").mapM String.toNat?
        | throw (IO.userError "Expected comma-separated natural numbers")
      IO.println (label H)
  | _ => throw (IO.userError "Expected no argument, table, growth or stream")
