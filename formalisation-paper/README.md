# Formalising the Classification of Artinian Local Algebras of Modality at Most One in Lean

[Paper (PDF)](main.pdf) · [LaTeX](main.tex) · [Bibliography](references.bib) · [Project specifications](../HilbertModality/HilbertModality/Statements.lean) · [Mathematical companion](../manuscript/main.pdf)

The [mathematical paper](../manuscript/main.pdf) supplies the row tables and shared case proofs. This report focuses on the Lean arguments and keeps its seven supplementary proofs separate. All declaration names in the text are relative to `HilbertModality` unless another namespace is given.

## Build the paper

Run `latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -file-line-error main.tex` in this folder with TeX Live, pdfLaTeX and BibTeX. The [sections](sections/) are part of the source. The TeX build has no dependency on Lean. Kernel replay checks the Lean declarations. Correspondence with the mathematical statements requires a separate review.

GPT-6, working through Codex, was the main contributor to the mathematics, Lean formalisation and writing of both papers. The human contribution was small, chiefly choosing the problem and guiding revisions.

## Reproduce the checks

Run the following from this directory with Bash, Python 3.10 or newer, Git, `shasum` and the project's pinned Lean and Mathlib environment. Keep the repository directories together for the comparison checks. For initial toolchain and dependency setup see [the project's instructions](../HilbertModality/README.md).

```sh
bash checks/check_project.sh
```

The [script](checks/check_project.sh) verifies the [expanded source manifest](evidence/sources.sha256) relative to the parent directory and the project's own 18-file check, builds the library and runs the axiom, replay, statement and diagnostic checks. It replays `Checks/OrbitOpenness.lean`, `Checks/Counts.lean` and `Checks/Proofs.lean` together. It then builds the Mathlib modules needed by the seven report proofs and replays those proofs in a separate run. Each replay checks the axioms of the files it covers. The script compares a freshly computed dependency report with [the recorded results](evidence/dependencies.txt). The [selected verification output](evidence/verification.txt) distinguishes the project, the original checks and report-only additions.

For a short run, from the `HilbertModality` directory after `lake build`, execute

```sh
lake env lean -DautoImplicit=false Checks/Audit.lean
lake env lean -DautoImplicit=false --run Checks/Replay.lean
lake env lean -DautoImplicit=false Checks/Counts.lean
lake env lean -DautoImplicit=false Checks/OrbitOpenness.lean
lake env lean -DautoImplicit=false Checks/Proofs.lean
```

### What the additional files check

| File | Scope |
|---|---|
| [Dependencies.lean](checks/Dependencies.lean) | Reads compiled module data and lists the project references in the types and values of safe declarations. It excludes unsafe and partial definitions following the original replay policy. |
| [metrics.py](checks/metrics.py) | Verifies file coverage and computes the reflexive transitive closure of those references. Use `--check-report` to check the ten rows of the printed dependency table, or append `start:finish` pairs to trace shortest paths. |
| [DenseFibres.lean](checks/DenseFibres.lean) | Generalises the vanishing-ideal lemma to infinite fields. Imports Mathlib alone. |
| [EtaleDerivations.lean](checks/EtaleDerivations.lean) | Derives unique extension across a formally étale homomorphism from existing Kähler base change. Imports Mathlib alone. |
| [Correspondence.lean](checks/Correspondence.lean) | Bundles the intrinsic and geometric statement with freely indexed lists and gives the explicit bound at a real cutoff. Imports the checked project. |
| [Continuum.lean](checks/Continuum.lean) | Proves that the unmarked quotient is in bijection with $\mathbb C$ exactly at positive modality. The second statement specialises this to the complement of the finite list under admissibility. |
| [BinaryFamilies.lean](checks/BinaryFamilies.lean) | Checks the opening examples and row A boundaries. Restricts a law family away from a lower-dimensional constructible set, in particular from finitely many isomorphism classes at a positive threshold. |
| [WeightedCurve.lean](checks/WeightedCurve.lean) | Proves injectivity on orbits and polynomial dependence for the entire row A curve, computes the radical annihilator and rules out simultaneous lifts required by a standard grading. |
| [ReplaySupplements.lean](checks/ReplaySupplements.lean) | Replays the seven report proofs, or the three project checks with argument `project`, over their imports. Collects their axioms. |
| [printed_counts.py](checks/printed_counts.py) | Reads the series, initial and recurrence tables in the mathematical paper and the period vector and formulas in both papers. Compares these with the local generators through length 256. |
| [PencilLift.lean](checks/PencilLift.lean) | Verifies the alternative infinitesimal proof for the pencil of Hilbert function $(1,4,2)$ in Section 6.3. It uses the general `fromLaw` criterion. |

The library replay covered 12,347 distinct theorem names in 15,778 safe declarations, including private and generated ones. The seven supplementary files account for 65 more theorem names in their own replay. The dependency calculation measures references in expressions, including both directions of a quoted equivalence. The dependency analysis runs locally on the compiled library.
