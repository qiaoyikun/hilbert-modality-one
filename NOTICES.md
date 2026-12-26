# Notices and attribution

This repository proves the finite classification in Theorem A.1 of the [mathematical paper](manuscript/main.pdf). The following credits identify material adapted from [*Hilbert functions of finite type over Artinian local algebras* (2026), revision 49cbec5](https://github.com/qiaoyikun/finite-hilbert-functions/tree/49cbec5543406640528fc54a4d669245a33557b9) and the author’s working notes.

- Arguments adapted from the earlier manuscript and proof notes have been reorganised and revised for the classification at modality at most one. The earlier text carries the [Creative Commons Attribution 4.0 International licence](notices/CC-BY-4.0.txt).
- The [one-dimensional tail](HilbertModality/HilbertModality/ScalarTail.lean) and [terminal proofs](HilbertModality/HilbertModality/Terminal/) adapt the author's working material for the finite Hilbert functions project, under the same [CC BY 4.0 terms](notices/CC-BY-4.0.txt). The material was consolidated, renamed and modified for an independent build, with a new reduction of the finite cases and integration into rows B, D, F and G. [Revision notes](revision/README.md) identify the source snapshot and the changes to the arguments.
- The finite classifier and parts of the enumeration and rank checks in [computations](computations/) use code from the earlier project. The [original MIT notice](notices/MIT-prior.txt) is retained for that code. The current checks also treat modality one and selected higher-modality cases.

These notices identify the terms for the earlier material. No additional project-wide licence is specified here. Lean, Mathlib and other dependencies are obtained separately using the [pinned project files](HilbertModality/lake-manifest.json).
