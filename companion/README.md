# Hilbert functions of modality at most one

The five-page guide gives the statements without proofs. Open `hilbert-functions.pdf` in the distribution, or `output/pdf/hilbert-functions.pdf` in the source repository. The full paper in `manuscript/main.pdf` uses the same row letters, indices, ranges and theorem numbers. Page references in the following table are printed pages of that paper.

| Guide | Detailed expansion | Lean entry points |
| --- | --- | --- |
| 1. Classification and families | Definition 2.1 and Propositions 2.5, 2.7, pp. 6–9. Theorem 14.1 and Remark 14.2, pp. 85–87 | `Reader.classification`, `Reader.families`, `Reader.examples`, `MainResults.embedding_bound`, `TerminalGeometry.Presentation.continuum_iff_modality` |
| 2. Field, F1 to F12 and admissibility | Table 1, p. 4. Proposition 2.11, p. 10. Theorem 14.1, p. 85, and Theorem A.1, p. 91 | `FiniteShape`, `Reader.admissibility`, `Reader.listed`, `MainResults.threshold` |
| 3. A to G and exact modality two | Equation (1.2) and Tables 2 to 4, pp. 4–5. Theorem 11.4, p. 70. Theorem 14.1, p. 85 | `OneShape`, `InRowB`, `InRowC`, `Reader.listed`, `Reader.two` |
| 4. Presentations and the full-growth formula | Theorem 2.3, p. 7. Theorem 3.8, pp. 18–19. Proposition 4.2, p. 21 | `Reader.presentations`, `Reader.shift`, `Reader.fullGrowth`, `Reader.terminalList`, `TerminalGeometry.Terminal.Shape.direct_extrema`, `unique_stratum`, `smaller_finite` |
| 5. Exact counts and proportions | Theorems 15.1 and 15.2, Table 5 and Corollary 15.3, pp. 87–91 | `Reader.lengthCounts`, `Reader.sampleCount`, `Counts.count_one`, `Counts.count_at_most_one`, `Counts.f_formula_17`, `Counts.f_sharp_17`, `Counts.counts` |

## Verify the mathematics

Use Elan, Git and Bash. From the extracted directory containing `HilbertModality` and `companion`, run

```sh
bash companion/verify.sh
```

Lean and Mathlib are pinned to v4.21.0. The first run needs network access for any missing toolchain and package dependencies. The optional command below obtains cached Mathlib builds before verification.

```sh
(cd HilbertModality && lake exe cache get $(awk '/^import Mathlib\./ {print $2}' HilbertModality/*.lean HilbertModality/Terminal/*.lean | sort -u))
```

The script builds the entire proof library, elaborates `companion/Reader.lean`, checks `HilbertModality/Checks/Counts.lean` including the sharp finite-count cutoff at 17, audits the library axioms and replays its declarations in the Lean kernel. It exits on failure. The expected final line is `Kernel replay succeeded`. No sibling project, numerical calculator, typesetting system or manuscript is required for verification.

Read `companion/Reader.lean` for the precise propositions and the imported results that establish them. Unqualified library names in the guide are in the namespace `HilbertModality`. The two classification predicates are printed in full by the script. Their definitions are in `HilbertModality/HilbertModality/FiniteShape.lean` and `OneShape.lean`. The law space and thresholds are in `Laws.lean`. The file `Statements.lean` contains the five original targets, with the combined proof in `HigherClassification.lean`.

- The classification quantifies over all admissible lists. Every listed family is admissible. The bound of four on the embedding dimension concerns exact modality one. The exceptional set on page 3 describes exact modality two only for the indicated three-generator family.
- For row F the library uses the number of twos after the initial 4. This is the guide’s `k - 1`. For row E the upper inequality is written as `s + 7 ≤ 2*k`. Natural subtraction in the full-growth formula implements the positive part.
- For the orbit extrema, `TerminalGeometry.intrinsic_dimensions` and `TerminalGeometry.automorphism_dimension` identify the derivation dimension with the automorphism group dimension. The maximum is unique as an orbit **dimension** when the modality is positive.
- The initial counts and correction vector are taken directly from the Lean lists. The eight full-growth profiles are generated from `Reader.eight`, whose equivalence with modality one under the stated hypotheses is `Reader.terminalList`.

Lean checks the formal propositions. The mathematical reading of the definitions and the correspondence with the printed text are editorial checks. The full paper gives the arguments and discusses the translation in Appendix D.

## Rebuild the guide

The colour PDF is drawn by `companion/build.py` with Python and ReportLab. Set `FONT_DIR` to a directory containing the TrueType files for Crimson Pro, Open Sans, Noto Sans Mono and DejaVu. Subdirectories are searched recursively. Run `python3 companion/build.py` to write the guide under `output/pdf`. The fonts are needed only to regenerate the layout.

The main paper records contributions on page 1. The proofs here build independently of the earlier finite-type project. See the bundled attribution and licence notices for the earlier material.
