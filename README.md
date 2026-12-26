# Hilbert functions of modality at most one

[Five-page statement guide (PDF)](output/pdf/hilbert-functions.pdf) · [Mathematical paper (PDF)](manuscript/main.pdf) · [Formalisation paper (PDF)](formalisation-paper/main.pdf) · [Lean proofs](HilbertModality/README.md) · [Calculator](computations/README.md)

For which Hilbert functions do the isomorphism classes of commutative Artinian local complex algebras depend on at most one parameter?

For each algebra we take the dimensions of the successive quotients of its maximal-ideal powers, starting with $h_0=1$. Isomorphisms need not preserve a grading. Modality is the largest difference between the dimension of a stratum of fixed orbit dimension and the dimension of its orbits.

[Theorem 14.1](manuscript/sections/13-assembly.tex) answers the question in every length and embedding dimension. For the finite classification alone, see [Theorem A.1](manuscript/sections/appendix-a-finite.tex) on page 91 of the mathematical paper. The [statement guide](output/pdf/hilbert-functions.pdf) gives all the parameter ranges without proofs. Each page points to the detailed argument and its [Lean declarations](companion/Reader.lean).

| Modality | Admissible Hilbert functions |
| --- | --- |
| $0$ — finitely many isomorphism classes | The field $(1)$ and [F1–F12](HilbertModality/README.md#finite-list) |
| $1$ | [A–G](HilbertModality/README.md#modality-one-list) |
| At least $2$ | All other cases. [Theorem 11.4](manuscript/sections/11-narrow-two.tex) gives an exact value of $2$ for a family with three generators. |

For a full prefix ending in degree $d\ge2$ with $q$ outputs and $r=\binom{n+d-1}{d}-q$ relations, [Theorem 3.8](manuscript/sections/terminal.tex) gives the exact answer $\max(0,qr+1-n^2)$. In positive modality only the largest orbits attain it. At $qr=n^2$ the exceptional classes outside this stratum form a finite set. See the [proof of the upper bound](manuscript/sections/appendix-e-terminal.tex) and the [Lean theorem](HilbertModality/HilbertModality/Terminal/Threshold.lean).

Three calculations give explicit isomorphism tests. A [signed quartic](manuscript/sections/signed-quartic.tex) classifies binary cubic pencils. Two [sums of squares](manuscript/sections/pencil-types.tex) distinguish the twelve repeated-root regular pencils of quadrics in four variables. The [plane cubic test](manuscript/sections/plane-cubics.tex) uses ten evaluations and has an [executable Lean implementation](HilbertModality/HilbertModality/Terminal/PlaneTest.lean) for rational coefficients.

The [enumeration theorems](manuscript/sections/14-counts.tex) count **distinct Hilbert functions** by length. At length 35 the two lists give 51 finite-type and 31 modality-one functions. Among functions of modality at most one, the proportion of modality one tends to $3/8$.

The [main Lean theorems](HilbertModality/HilbertModality/MainResults.lean) include the unmarked classification, the embedding dimension bound and the [quadratic threshold](HilbertModality/HilbertModality/Terminal/Threshold.lean). The [scalar-tail lemma](HilbertModality/HilbertModality/ScalarTail.lean) starts from a single coefficient $h_d=1$. These modules belong to the library. Its only direct dependency is Mathlib. The finite classification is proved here and then used to establish the lower bound on A–G. See the [revision notes](revision/README.md) for the proof order and the scope of the changes.

## Try a Hilbert function

Appending a final one can increase or decrease the modality. Run these examples from the repository root with Python 3.10 or later. No third-party Python packages are needed.

```sh
python3 -B computations/modality.py 1 3 2 2        # 0
python3 -B computations/modality.py 1 3 2 2 1      # 2
python3 -B computations/modality.py 1 3 2 2 1 1    # 1
python3 -B computations/modality.py --terminal 1 3 6 5  # exact modality 17
python3 -B computations/lengths.py 35
```

Include the initial one and omit trailing zeros. The classifier rejects inadmissible sequences. The default output `>=2` gives a lower bound. The `--terminal` option gives the exact answer for the profiles of Theorem 3.8, and rejects earlier defects. For the [independent numerical checks](computations/README.md), run `python3 -B computations/replay.py --full` with assertions enabled.

## Read and verify

| Resource | Where to start |
| --- | --- |
| [Statement guide](output/pdf/hilbert-functions.pdf) | [Page-by-page correspondence](companion/README.md) · [Lean checks](companion/Reader.lean) · [PDF source](companion/build.py) |
| [Mathematical paper](manuscript/main.pdf) | [LaTeX source](manuscript/main.tex) · [Introduction and main table](manuscript/sections/01-introduction.tex) · [Finite list](manuscript/sections/appendix-a-finite.tex) |
| [Formalisation paper](formalisation-paper/main.pdf) | [LaTeX source](formalisation-paper/main.tex) · [Reproduction guide](formalisation-paper/README.md) · [Verification record](formalisation-paper/evidence/verification.txt) |
| [Lean project](HilbertModality/) | [Statements](HilbertModality/HilbertModality/Statements.lean) · [Classification](HilbertModality/HilbertModality/HigherClassification.lean) · [Paper-to-Lean guide](HilbertModality/TRANSLATION.md) |

Run `bash scripts/verify.sh` for the source hashes, cross-references, examples and printed tables. This short check uses Bash, `shasum` and Python. To verify the supplied PDFs and record before recompiling, run `shasum -a 256 -c SHA256SUMS`.

For the statement guide and its Lean proofs alone, run `bash companion/verify.sh` from the repository root. See the [guide instructions](companion/README.md) for dependencies and how to regenerate the colour PDF. To create a portable ZIP with the guide, the mathematical paper and all the Lean proofs they need, run `python3 -B companion/package.py`.

To rebuild either LaTeX paper, enter its directory and run `latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex` with TeX Live and BibTeX installed.

The Lean project pins Lean and Mathlib to **v4.21.0**. With Elan, Git, Bash, Python and `shasum` installed, run the following from the repository root. The first command fetches the Mathlib cache for the imports used here.

```sh
(cd HilbertModality && lake exe cache get $(awk '/^import Mathlib\./ {print $2}' HilbertModality/*.lean HilbertModality/Terminal/*.lean ../formalisation-paper/checks/*.lean | sort -u))
bash scripts/verify.sh --full
```

The [full run](scripts/verify.sh) includes the independent Python checks and the [Lean verification script](formalisation-paper/checks/check_project.sh). The Lean script builds the library, audits theorem axioms, replays declarations in Lean's kernel and compares the printed counts and dependency table. It checks the supplementary proofs separately. The full run also checks [the statement guide in Lean](companion/Reader.lean). A [separate Lean proof](scripts/ReviewClassification.lean) checks admissibility and disjointness of the lists. The [rational rank calculations](scripts/check_revision_rows.py) test selected examples.

The Lean proof establishes the formal statements. The [correspondence guide](HilbertModality/TRANSLATION.md) explains how they relate to the papers and where the arguments differ.

## Contributions and citation

GPT-6, working through Codex, was the main contributor to the mathematics, Lean formalisation and writing of both papers. The human contribution was small, chiefly choosing the problem and guiding revisions.

The [BibTeX entries](CITATION.bib) cover the mathematical paper, formalisation report and statement guide. See [notices and attribution](NOTICES.md) for the sources and licences of adapted material.
