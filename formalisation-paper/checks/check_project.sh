#!/usr/bin/env bash
# Usage from any directory: bash /path/to/formalisation-paper/checks/check_project.sh
# The report sits next to HilbertModality, manuscript and computations.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
base=$(cd "$here/.." && pwd)
scratch=$(mktemp -d)
project_proofs=(OrbitOpenness Counts Proofs)
proofs=(DenseFibres EtaleDerivations Correspondence PencilLift BinaryFamilies WeightedCurve Continuum)
cleanup_report_checks() {
  local name
  for name in "${proofs[@]}" "${project_proofs[@]}"; do
    rm -f "$scratch/$name.olean"
  done
  rm -f "$scratch/references.tsv" "$scratch/dependencies.txt"
  rmdir "$scratch"
}
trap cleanup_report_checks EXIT

cd "$base"
shasum -a 256 --check "$here/evidence/sources.sha256" > /dev/null
shasum -a 256 --check HilbertModality/Checks/sources.sha256
cd HilbertModality
lake env lean --version
lake build
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 308445d7985027f538e281e18df29ca16ede2ba3
lake env lean -DautoImplicit=false Checks/Audit.lean
lake env lean -DautoImplicit=false --run Checks/Replay.lean
for testname in "${project_proofs[@]}"; do
  lake env lean -DautoImplicit=false --root=Checks -o "$scratch/$testname.olean" "Checks/$testname.lean"
done
lake env lean -DautoImplicit=false --run "$here/checks/ReplaySupplements.lean" "$scratch" project
for testname in Inspect Examples; do
  lake env lean -DautoImplicit=false "Checks/$testname.lean"
done
lake env lean -DautoImplicit=false --run Checks/Arithmetic.lean
python3 -B Checks/compare.py ../computations
python3 -B "$here/checks/printed_counts.py"

lake env lean -DautoImplicit=false --run "$here/checks/Dependencies.lean" > "$scratch/references.tsv"
python3 -B "$here/checks/metrics.py" "$scratch/references.tsv" --check-report > "$scratch/dependencies.txt"
diff -u "$here/evidence/dependencies.txt" "$scratch/dependencies.txt"
cat "$scratch/dependencies.txt"

# Independent supplements. They do not enter the library totals.
lake build Mathlib.RingTheory.Etale.Kaehler Mathlib.RingTheory.Etale.Field Mathlib.SetTheory.Cardinal.Pigeonhole
for testname in "${proofs[@]}"; do
  lake env lean -DautoImplicit=false --root="$here/checks" -o "$scratch/$testname.olean" \
    "$here/checks/$testname.lean"
done
lake env lean -DautoImplicit=false --run "$here/checks/ReplaySupplements.lean" "$scratch"
