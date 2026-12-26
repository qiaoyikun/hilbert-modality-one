# Modality one revision notes

The [mathematical paper](../manuscript/main.pdf) and [formalisation report](../formalisation-paper/main.pdf) revise [the source edition at 5b1888f](https://github.com/qiaoyikun/hilbert-modality-one/tree/5b1888f4f3481cc90573d45be74cb2b59155d413). The 95 suggestions are grouped below. The principal changes concern the one-dimensional tail, finite covers, the exact terminal formula, the interpretation of a single parameter and the conditional proportions.

## Independence of the finite-type project

The only direct Lake dependency is Mathlib. The clone has its own [manifest](../HilbertModality/lake-manifest.json) and Lean 4.21.0 toolchain pin. It needs no working tree, package path, generated table or theorem from the other project. Keep any subsequent dependency one-way. A later finite-type paper can cite this classification without making its own stronger results hypotheses here.

The terminal theorem has its own proof from local covers, parameter geometry and linear algebra. It enters the upper bounds at step 3 below. The proof order matters.

1. Prove the finite covers for the field and F1–F12, and prove infinitude off that list by direct bounds. [FiniteClassification.lean](../HilbertModality/HilbertModality/FiniteClassification.lean) combines these as `intrinsicFiniteClassification`. The equivalence between finiteness and modality zero is proved locally.
2. [HigherModalityBounds.lean](../HilbertModality/HilbertModality/HigherModalityBounds.lean) obtains `OneTemplate.lower` by admissibility and disjointness. This step uses the result of step 1. Using the assembled modality-one theorem to justify step 1 would be circular.
3. [HigherClassification.lean](../HilbertModality/HilbertModality/HigherClassification.lean) adds the upper bounds for A–G and the lower bound of two off both lists. The narrow range has its own upper bound. Counting uses the classification in this direction.

[Theorem A.1](../manuscript/sections/appendix-a-finite.tex) states the finite classification separately for use in subsequent work. The [attribution notices](../NOTICES.md) identify the historical source material. The formalisation report records comparisons with earlier arguments.

## What the Lean theorems say

The original [statement definitions](../HilbertModality/HilbertModality/Statements.lean) separate well-formed lists from admissible ones. The algebras are finite dimensional, commutative, local and unital over $\mathbb C$. Hilbert coefficients use ordinary maximal-ideal powers. Dimensions are those of closures, with the empty set assigned bottom. A law family has a closed irreducible affine source with polynomial coordinates and finite inverse image of **each whole isomorphism orbit**. This gives a geometric parameter count. Appendix E separately compares it with fields of definition up to algebraic extension.

| Result | Declaration and scope |
| --- | --- |
| Realisation and comparison, §2 | `fiveStatements` contains admissibility, the finite-orbit criterion and the comparison between laws, presentations and families. The bundled comparison uses $e\ge1$ for well-formed lists, including empty loci. `UnionShift` is restricted to constructible unions in one stratum. [`transportShift`](../HilbertModality/HilbertModality/TransportProof.lean) separately proves the shift for every invariant subset. The field is handled directly. |
| Openness and cardinality, §2 | [OrbitOpenness](../HilbertModality/Checks/OrbitOpenness.lean) treats arbitrary law orbits. The library proves `TerminalGeometry.Presentation.continuum_iff_modality` and `TerminalGeometry.classification` in [Classes](../HilbertModality/HilbertModality/Terminal/Classes.lean). The [Continuum supplement](../formalisation-paper/checks/Continuum.lean) provides another proof. |
| Scalar tail, §3.5 | [ScalarTail](../HilbertModality/HilbertModality/ScalarTail.lean) has `exists_power`, `chain_of_power` for **any** surviving $x^d$, `Chain.span`, `Chain.rank_one`, `Chain.decompose`, `Chain.annihilate`, `Chain.mixed` and `Chain.graded`. The functional lives on $\mathfrak m/\mathfrak m^2$. Its kernel and the mixed products include $d=e$. The pure formula requires $d<e$. |
| Threshold theorem, §§1 and 14 | `classificationStatement` and [`MainResults.threshold`](../HilbertModality/HilbertModality/MainResults.lean) apply to every admissible list. They identify the field and F1–F12 with modality zero, A–G with modality one and the complement with modality at least two. [The row checks](../scripts/ReviewClassification.lean) also prove admissibility and disjointness with free indices. `MainResults.one_parameter` compares polynomial law families with the presentation-stratum test and `MainResults.embedding_bound` proves $h_1\le4$. |
| Terminal profiles, §3 | [Threshold](../HilbertModality/HilbertModality/Terminal/Threshold.lean) proves the exact modality, all comparisons and the equivalence with the eight equality profiles. [Formula](../HilbertModality/HilbertModality/Terminal/Formula.lean) gives the unique maximizing stratum, strict boundary estimate, finiteness outside the largest orbits in modality one and the extrema. [Diagram](../HilbertModality/HilbertModality/Terminal/Diagram.lean) covers the marked order and both minimum labels. [Quartic](../HilbertModality/HilbertModality/Terminal/Quartic.lean) and [QuarticLabels](../HilbertModality/HilbertModality/Terminal/QuarticLabels.lean) give both binary quartic orders, all their covers and the presentation dimensions. |
| Quadratic case, §4 | `MainResults.quadratic_threshold` and `MainResults.quadratic_examples` now follow from the full formula. [TerminalRows](../HilbertModality/HilbertModality/TerminalRows.lean) applies the square test eight times in B, D, F and G. |
| Exact two, §11 | [`exactTwoStatement`](../HilbertModality/HilbertModality/NarrowClassification.lean) is an iff for $(1,3,2^{[k-1]},1^{[s]})$, $k\ge3$, $s\ge0$. The pairs are $(3,1)$, $(4,2)$ and the range $3\le s$, $s+7\le2k$. Elsewhere a lower bound of two does not imply equality. |
| Counts, §15 | [`Counts.count_one`](../HilbertModality/HilbertModality/CountOne.lean), [`Counts.count_at_most_one`](../HilbertModality/HilbertModality/CountAtMostOne.lean) and [`Counts.counts`](../HilbertModality/HilbertModality/CountCorollary.lean) concern distinct lists of each length. [Counts checks](../HilbertModality/Checks/Counts.lean) include all seven series, least eventual period 12 for the correction to the modality-one count, sharp cutoff 31 for the joint formulas and the earlier finite cutoff 17 with failure at 16. `MainResults.conditional_limits` gives $f_\ell/a_\ell\to5/8$ and $g_\ell/a_\ell\to3/8$ for $a_\ell=f_\ell+g_\ell>0$ at every positive length. |

**Scope of the certificate.** The classification and enumeration are formal theorems. The alternative geometric proofs in the article, descriptions of special strata and all refinements of the numbers of labels do not follow automatically from those theorem statements. For instance [`Ternary.finite`](../HilbertModality/HilbertModality/TripleFinite.lean) uses five Boolean coordinates. In F12 the written argument gives a cover by at most ten labels. Neither establishes that ten distinct classes occur. The example $\mathbb C[u,v]/(u^2,v^2)$ illustrating failure of purity at $d=e=2$ is a written calculation. Appendix D makes these distinctions explicit.

## Editorial decisions on the memo

The numbers below follow the memo. They group related suggestions and later replacements of earlier arguments. Deferred items remain proposals.

| Items | Decision and reason |
| --- | --- |
| 1–2 | Adopt the one-coefficient lemma, reuse it for F2 and F12, and give only the sufficient generator changes for F12. The correction has order $e-2$, and two corrections in a cubic have order at least $2e-3>e$, including $e=4$. Keep the complex hypotheses. |
| 3–4 | Strengthen the dimension shift to arbitrary corresponding unions using openness and relative closures. Keep fixed orbit dimensions for computing modality. Separate orbit openness from modality zero and state the continuum alternative once. Defer the full theorem on components. §3.1 already cites §2. Keep Appendix A's witnesses and identifiers used by the audits. |
| 5–6 | In the split case with $\lambda=0$, distinguish nine ordered labels from at most six at $s=0$. Preserve the $bw$ term, lift, resonance determinant and sign ambiguity for §11. Show both conditional proportions together. Omit the new density statement over all admissible functions. |
| 7, 17 | Use annihilator duality in all degrees. It preserves presentation dimensions and specialization. The law shift is nonzero for unequal complementary sizes. |
| 8 | Leave the universe change to `lawDim_biUnion_le` for a consumer that needs it. The quotient and family statements already compile without a change to the released API. |
| 9–16, 19 | Appendix E now includes the arithmetic interpretation and the generic conjugacy argument needed for 34–35. The rank minimum allows algebraic extension. No claim about a rational normal form is needed. |
| 18, 20–28 | Use the binary terminal formula at the endpoints and $y^2(x+zy)^{d-2}$ for the long tail. In the replacement of factors one at a time, a second $Y$ or $y$ remains to annihilate $\mathfrak m^d$. |
| 29 | Retain the explicit series and initial tables. They are checked against the printed article by [printed_counts.py](../formalisation-paper/checks/printed_counts.py). Preserve the two sharp cutoffs. |
| 30–46 | See the detailed changes below. |
| 47–55 | See [the explicit calculations](#items-4755) below. The uniform theorem still supplies the modality bounds. |
| 56–81 | The general marked order uses 43. The more detailed computations of individual orders, covers and minors are outside this revision. |
| 82–83 | Use the single polynomial family with square directions $0,\infty,1,t$ that matches [PencilFamily](../HilbertModality/HilbertModality/PencilFamily.lean). The first three directions fix the projectivity once their images are chosen, including at $t=0,1$. |
| 84–89 | Defer the arithmetic and common-boundary refinements. The paper concerns complex points and does not deduce descent from an unordered root set. |
| 90–95 | Use the uniform weight estimate and the deduction of extrema from the formula. The uniform estimate does not require the separate count of singular pencils. |

## Items 30–46

The later arguments supersede several earlier proofs of the same bound. The main text gives one theorem and the table of small products. [Appendix E](../manuscript/sections/appendix-e-terminal.tex) proves the estimates, including the boundary.

| Items | Implementation |
| --- | --- |
| 30–33, 44 | [§3](../manuscript/sections/terminal.tex) gives arbitrary-degree duality, both label shifts, the product test and the binary formula. Recover the peak from $b-P\le\mu$ **after** the upper bound. This removes the need for test planes from 32 or a separate sparse-level argument from 33. The cases with earlier defects still use filtered presentations. |
| 34–35 | [Parameters](../manuscript/sections/terminal-parameters.tex) gives the dimension of conjugates, uniqueness and existence of the dense conjugacy orbit, attainable ranks in a prescribed word chart and the open-set test. Rational points in terminal charts give integral models after a change of basis. [Consequences](../HilbertModality/HilbertModality/Terminal/Consequences.lean) proves density of integral models, the symmetric restriction estimate and simultaneous descent of all exceptional vertices to a finite extension. |
| 36–37 | Appendix E proves the moving-hyperplane bound, the direct restriction criterion and the image-first estimate. The repeated image argument of 39 handles the middle dimensions without numerical cutoffs. |
| 38–39 | [Cubics](../manuscript/sections/terminal-cubics.tex) bounds all cubic eigenspaces by degeneration. The independent Lean proof uses moving pairs and cyclic coefficients. Neither requires a previous answer for plane cubics. |
| 40–41, 45–46 | [Quadrics](../manuscript/sections/terminal-quadrics.tex) treats distinct weights by reflection paths and repeated weights by the second kernel. The first two drops handle every dimension from four letters on. The ternary net uses the same column count. This replaces the earlier case splits, including the separate four-letter proof. |
| 42–43 | Theorem 3.8 locates the unique maximizing stratum. [Corollary 3.10 and Example 3.11](../manuscript/sections/terminal-diagram.tex) give the finite marked order and the binary quartic example. The vertex $211$ has largest orbit dimension and is exceptional. Lean describes the special value by $-27/64$ in the normalised quartic parameter. |

The report checks the compiled dependencies of the uniform proof, including both quadratic weight estimates. The earlier proofs remain available for comparisons. The [calculator](../computations/modality.py) accepts `--terminal` for an exact answer, with its original threshold output retained by default.

## Items 47–55

| Item | Implementation |
| --- | --- |
| 47 | [§6.8](../manuscript/sections/signed-quartic.tex) keeps the scalar $\kappa$ along with the quartic. The signed normal forms give all covers, including the two different specializations at $t=\pm1$. The degree-four continuation retains its lifting argument. |
| 48 | The sign change is the annihilator dual. [SignedDiagram](../HilbertModality/HilbertModality/Terminal/SignedDiagram.lean) proves the quotient tests on classes, order and covers. The paper uses a finite morphism. [SignedLifts](../HilbertModality/HilbertModality/Terminal/SignedLifts.lean) proves the square test for finite nonzero $s$ and rules out a real lift at $27/64$. |
| 49 | [Lemma 12.3](../manuscript/sections/plane-cubics.tex) counts $3+2+3$ singular forms by the tangent cone. [§9](../manuscript/sections/09-ternary-tail.tex) retains the five with zero contraction radical. The proof by Koszul syzygies still applies to smooth forms of degree at least three. |
| 50 | [§3](../manuscript/sections/terminal.tex) splits derivations after choosing generators. [Derivations](../HilbertModality/HilbertModality/Terminal/Derivations.lean) counts each forbidden substitution once. For the bottom cubic pencil a single substitution suffices, and [two strict dimension increases](../HilbertModality/HilbertModality/Terminal/SignedRanks.lean) determine the other labels. |
| 51 | The same ten vectors recover the two Hessian coefficients and the rank. [PlaneTest](../HilbertModality/HilbertModality/Terminal/PlaneTest.lean) certifies the executable test for rational inputs up to complex equivalence. [PlaneModels](../HilbertModality/HilbertModality/Terminal/PlaneModels.lean) gives descent for arbitrary complex classes in both profiles over every base subfield of $\mathbb C$. |
| 52 | The one-relation formula in §3 gives the dual multiplication table with all multinomial factors. `IntegralTable.of_quotient` uses the number of words, closure under products and the presence of the generators to certify a basis. |
| 53 | [Lemma 4.3](../manuscript/sections/pencil-types.tex) makes the two input changes equal while keeping the prescribed output change. The same argument handles the affine action and both invertible and rank-one second forms in [§11](../manuscript/sections/11-narrow-two.tex). |
| 54 | Five singular members force a common three-dimensional summand after removing the common radical. The fourth variable contributes one nonzero square. This gives one new class. [Congruence](../HilbertModality/HilbertModality/Terminal/Congruence.lean) also verifies the shear eliminating the extra coefficient. |
| 55 | In [§4](../manuscript/sections/pencil-types.tex) two integers recover the partitions and their grouping. [PencilCount](../HilbertModality/HilbertModality/Terminal/PencilCount.lean) proves completeness for regular pencils with a repeated root and counts $12+9=21$ outside the family of four distinct roots on both profiles. The simple locus uses unordered roots up to projectivity. [PencilScores](../HilbertModality/HilbertModality/Terminal/PencilScores.lean) includes the collision in size five. |

The [dependency checks](../formalisation-paper/checks/metrics.py) test the selected calculations against each global classification and the exact terminal formula in both directions. In the paper the ternary pencil count supplies the small finite case. The uniform Lean proof already has the finite cover, so its proof term stays unchanged by the new count.

## Literature and proof obligations

For quadratic multiplication, [Poonen, Lemma 1.3(3) and the proof of Proposition 2.1](https://math.mit.edu/~poonen/papers/dimension6.pdf) identify the two descriptions and give the cross-ratio precedent. Use the corrected author version dated 28 April 2025. The Grassmannian dimension argument and the family at collisions are provided here. For nets, [Abdallah, Emsalem and Iarrobino, Theorems 1–2 and Table 1](https://arxiv.org/pdf/2110.04436v3) give context. The net upper bound now follows from the uniform proof. The earlier `Ternary.Net.Extension.short` remains available. Neither reference is introduced as a Lean assumption.

For subsequent changes, state the exact imported mathematical assertion and its hypotheses in the appendix whenever the exposition uses a shortcut. Retain a local proof of every input to a main theorem, or an independent Lean argument for that conclusion. Avoid treating agreement on a bounded enumeration as proof of an unbounded row.

## Agreement of the papers and the code

The report's first five rows and the first five entries in Appendix D list the five propositions in `FiveStatements`. The remaining entries include the stronger transport statement, the scalar tail, the terminal and quadratic formulas and the counts. The [comparison script](../formalisation-paper/checks/alignment.py) checks the two indexes and the seven upper-bound declarations. The [proof dependency check](../formalisation-paper/checks/metrics.py) distinguishes the standalone exact-two proof from its derivation inside the bundle.

The open-set test for parameters uses a countable base field. The formula for the dimension of the conjugate presentations holds over any subfield of $\mathbb C$. In F9 the new pencil calculation counts the eight classes at $s=0$ while the positive-tail proof uses a finite cover.

## Reproduction

Run `bash scripts/verify.sh --full` from the repository root. It includes the new modules in the library axiom audit and kernel replay, recomputes the [dependency report](../formalisation-paper/evidence/dependencies.txt) and checks the separate supplements. The [verification record](../formalisation-paper/evidence/verification.txt) identifies the runs and build inputs. See the [build instructions](../README.md#read-and-verify) for the pinned environment and PDF checks.

## Provenance

The reviewed file was `topics/finite-type/modality-one-revisions.md`, SHA-256 `0f00a254c3cf190a8987bb246c9aea877af0fb792c0b4b1bdaf2b3910d74c993`. The scalar proof adapts the author's unpublished working proofs in `lean/FiniteHilbert/`. The file names and SHA-256 prefixes were `Polarization.lean` (`2bdc10cb`), `ScalarTail.lean` (`fda8e960`), `ScalarProduct.lean` (`5901763f`), `ResidueTail.lean` (`d9d51c85`) and `ResidueProduct.lean` (`f8ea3afc`). The integrated proof uses the companion's own local algebra model and proves the needed facts here. All source paths in this paragraph identify historical inputs only.

The terminal modules adapt the author's 25 December 2026 working tree, including material developed after the public source snapshot recorded in the notices. The 457 source units used in whole or in part have aggregate SHA-256 `805a586840216e8341da02e88034ef3c0f334e6938d251b90bc631992b93be54`, using the SHA-256 of sorted lines of the form `hex-digest  basename.lean` with a final newline, ordered by stem. Top-level named sections in the consolidated modules preserve the stems. The local `TerminalFiniteOrders` section replaces the original dependency on finite diagrams, and `Threshold.lean` and `TerminalRows.lean` expose and apply the theorem. The proof of the formula is independent of the original classification, tables and calculator. The quartic illustration uses strict increase of orbit dimension along two covers and transfers the answer to the other profile by duality. The extrema and the stratum theorem now both use `uniform_saving` through the same argument. The build uses only the integrated sources and pinned packages.

The explicit calculations in items 47–55 adapt 206 further source units from the same working tree, with aggregate SHA-256 `d0754b24f7b5276df12113fd7ad71d29672dbf42104035f8f26f4c99821f30f5` by the same convention, checked on 26 December 2026. The integrated proofs use the local quotient model. In particular, the signed dimension argument starts from a single substitution and the four-root comparison uses projective equivalence directly. No external source tree is used in verification.
