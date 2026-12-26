#!/usr/bin/env bash
# Usage: bash scripts/verify.sh [--full]
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/verify.sh [--full]" >&2
  exit 2
fi

shasum -a 256 -c formalisation-paper/evidence/sources.sha256 >/dev/null
shasum -a 256 -c HilbertModality/Checks/sources.sha256 >/dev/null
echo "Source hashes verified"
python3 -B scripts/audit.py
python3 -B computations/replay.py "$@"
if [[ $# -eq 0 ]]; then
  python3 -B formalisation-paper/checks/printed_counts.py
else
  python3 -B scripts/check_revision_rows.py
  bash formalisation-paper/checks/check_project.sh
  (cd HilbertModality && lake env lean -DautoImplicit=false ../companion/Reader.lean)
  (cd HilbertModality && lake env lean -DautoImplicit=false ../scripts/ReviewClassification.lean)
fi
