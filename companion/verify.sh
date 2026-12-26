#!/usr/bin/env bash
# Run from any directory after extracting the bundle.
set -euo pipefail
cd "$(dirname "$0")/../HilbertModality"
lake build
lake env lean -DautoImplicit=false ../companion/Reader.lean
lake env lean -DautoImplicit=false Checks/Counts.lean
lake env lean -DautoImplicit=false Checks/Audit.lean
lake env lean --run Checks/Replay.lean
