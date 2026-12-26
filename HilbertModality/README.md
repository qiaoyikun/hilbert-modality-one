# Hilbert modality in Lean

For every admissible $H$, **modality is at most one exactly on the union of the finite list and rows A–G**. The [field case and F1–F12](#finite-list) have modality zero. [Rows A–G](#modality-one-list) have modality one. Every other admissible function has modality at least two. The theorem has no bound on length or embedding dimension.

[HigherClassification](HilbertModality/HigherClassification.lean) proves `higherModalityBounds`, `residualBounds`, `classificationStatement` and `fiveStatements` using the [original statements](HilbertModality/Statements.lean). The exact-two theorem concerns the [narrow family](#modality-one-list). The [enumeration theorems and corollary](#counting-by-length) count the classified functions by length. [Appendix D of the paper](../manuscript/sections/appendix-d-lean.tex) maps the statements to the library and identifies the separate checks.

| Manuscript | Target | Checked result |
|---|---|---|
| Proposition 2.11 | `AdmissibilityStatement` | [admissibilityStatement](HilbertModality/Admissibility.lean) proves all equivalences and constructs a lex quotient. |
| Proposition 2.7 | `FinitenessCriterion` | [finitenessCriterion](HilbertModality/Criterion.lean) identifies modality zero with finitely many isomorphism classes for every admissible function. |
| Theorem 2.3 | `PresentationStatement` and `TransportShift` | [presentationStatement](HilbertModality/FamilyComparison.lean) compares orbit strata and all thresholds, including empty loci. [transportShift](HilbertModality/TransportProof.lean) proves the dimension shift on arbitrary invariant subsets. |
| Lemma 3.6 | `ScalarTail.Chain` | [ScalarTail](HilbertModality/ScalarTail.lean) treats every surviving generator and constructs the covector on the tangent quotient. Purity requires $d<e$. |
| Theorem 3.8 | `MainResults.terminal_formula` | [Threshold](HilbertModality/Terminal/Threshold.lean) gives the exact answer, [Formula](HilbertModality/Terminal/Formula.lean) the strict drop and extrema and [Automorphisms](HilbertModality/Terminal/Automorphisms.lean) the group dimension. |
| Corollary 3.10 | `TerminalGeometry.Terminal.Shape.one_classification` | [Diagram](HilbertModality/Terminal/Diagram.lean) reduces the order to a finite marked diagram. |
| Proposition 4.2 | `MainResults.quadratic_threshold` | [Threshold](HilbertModality/Terminal/Threshold.lean) proves all three comparisons with $n^2$ and identifies the three equality cases. |
| §3 and Example 3.9 | `TerminalGeometry.Terminal.Flow.derivationCoordinates` | [Derivations](HilbertModality/Terminal/Derivations.lean) splits the generator images, counts forbidden substitutions and gives the polar coordinates. |
| §4, results 4.3–4.6 | `TerminalGeometry.Segre.Four.counts` | [Congruence](HilbertModality/Terminal/Congruence.lean) preserves the output map. [PencilCount](HilbertModality/Terminal/PencilCount.lean) gives eight ternary classes and 21 quaternary classes outside the four-distinct-root family. |
| §6.8 | `TerminalGeometry.BinaryPencil.dual_eq` | [SignedLifts](HilbertModality/Terminal/SignedLifts.lean) identifies the involution and proves the field criterion. [SignedRanks](HilbertModality/Terminal/SignedRanks.lean) gives the orbit and derivation dimensions. |
| Lemma 12.3 | `TerminalGeometry.TernaryCubic.definition_fields` | [PlaneModels](HilbertModality/Terminal/PlaneModels.lean) proves descent for both profiles. [PlaneTest](HilbertModality/Terminal/PlaneTest.lean) classifies rational cubics up to complex equivalence. |
| Theorem 14.1 | `ClassificationStatement` | [classificationStatement](HilbertModality/HigherClassification.lean) gives the two lists, the complement, the combined threshold, the narrow complement and the intrinsic finite criterion. |
| Theorem 11.4 | `ExactTwoStatement` | [exactTwoStatement](HilbertModality/NarrowClassification.lean) proves both implications for every $k\ge3$ and $s\ge0$. |

```lean
import HilbertModality
open HilbertModality

example : ModalityExactly [1,3,6,5] 17 :=
  MainResults.terminal_formula (n := 3) (d := 3) (q := 5)
    (by decide) (by decide) (by decide) (by decide)

example : HigherModalityBounds := higherModalityBounds
example : ClassificationStatement := classificationStatement
example : FiveStatements := fiveStatements
example (H : HF) (ha : Admissible H) :
    ModalityAtMost H 1 ↔ FiniteTemplate H ∨ OneTemplate H := thresholdClassification H ha
```

[MainResults](HilbertModality/MainResults.lean) gives a single statement `MainResults.threshold` using the quotient by unmarked isomorphism. The theorem `MainResults.one_parameter` compares polynomial law families and presentation strata, `MainResults.embedding_bound` gives $h_1\le4$ at modality one, and `MainResults.conditional_limits` proves both conditional limits with the same positive denominator.

## Finite list

[FiniteShape](HilbertModality/FiniteShape.lean) gives the following families with free indices. The theorem `finiteTemplate_iff_shape` proves both directions of their equivalence to the [numerical test](HilbertModality/Tables.lean), which uses the entire sequence, including $h_0=1$. Write $a^{[t]}$ for $t$ copies of $a$, with $a^{[0]}$ empty. Each block starts **after** the displayed prefix. Set $N_i(n)=\binom{n+i-1}{i}$ for $i\ge 1$.

| Row | Hilbert function | Range |
|---|---|---|
| Field | $(1)$ | |
| [F1](HilbertModality/Full.lean) | $(1,N_1(n),\ldots,N_e(n))$ | $n,e\ge1$ |
| [F2](HilbertModality/StretchedFinite.lean) | $(1,n,1^{[s]})$ | $n\ge2,\ s\ge1$ |
| [F3](HilbertModality/OneRelation.lean) | $(1,n,N_2(n)-1)$ | $n\ge3$ |
| [F4](HilbertModality/BinaryCases.lean) | $(1,2,2^{[t]},1^{[s]})$ | $t\ge1$ and either $s\in\{0,1\}$ or $s\ge2t$ |
| [F5](HilbertModality/CubicFinite.lean) | $(1,2,3,1^{[s]})$ | $s\ge1$ |
| [F6](HilbertModality/QuarticFinite.lean) | $(1,2,3,4,1^{[s]})$ | $s\ge2$ |
| [F7](HilbertModality/SevenFinite.lean) | $(1,2,3,2,1^{[s]})$ | $s=2$ or $s\ge4$ |
| [F8](HilbertModality/EightFinite.lean) | $(1,2,3,3^{[u]})$ | $1\le u\le3$ |
| [F9](HilbertModality/NineFinite.lean) | $(1,3,2,1^{[s]})$ | $s\ge0$ |
| [F10](HilbertModality/TenFinite.lean) | $(1,3,2^{[t]})$ | $t\ge2,\ t\not\equiv1\pmod3$ |
| [F11](HilbertModality/DefectFinite.lean) | $(1,3,4)$ or $(1,3,5,7)$ | |
| [F12](HilbertModality/TripleFinite.lean) | $(1,3,6,1^{[s]})$ | $s\ge2$ |

The [quotient](HilbertModality/IsomorphismClasses.lean) uses unmarked $\mathbb C$-algebra isomorphisms of [local models](HilbertModality/Algebras.lean) with the prescribed dimensions of $\mathfrak m^i/\mathfrak m^{i+1}$. For admissible inputs, `finite_isomorphism_classes` and `infinite_isomorphism_classes` test membership and nonmembership in the list. In the second case `pairwise_nonisomorphic` supplies a sequence indexed by $\mathbb N$. An unrealizable list has empty quotient.

[FiniteRows](HilbertModality/FiniteRows.lean) proves `FiniteTemplate.finite` and `FiniteTemplate.modality`. In [FiniteClassification](HilbertModality/FiniteClassification.lean), `remainingInfinitude` gives `intrinsicFiniteClassification` by `intrinsicFiniteClassification_iff_remainingInfinitude`, hence `finiteClassification`.

The proofs for [second coefficient at most two](HilbertModality/LowSecond.lean) and [cubics ending in one](HilbertModality/FiniteReduction.lean) enter the general argument. Both `length_eight_finite_iff` and `length_nine_finite_iff` follow from it. Import `HilbertModality` or [`HilbertModality.LengthNine`](HilbertModality/LengthNine.lean) for either.

### Evaluating a sequence

[FiniteDecision](HilbertModality/FiniteDecision.lean) provides an executable test for arbitrary lists. The results `finite_classes_iff_shape` and `finite_nonempty_classes_iff_shape` state the classification directly using the families above. The theorem `classCount_correct` proves that `.empty` means no model, `.finite` means a nonempty finite quotient and `.infinite` means an infinite quotient.

```lean
import HilbertModality
open HilbertModality

#eval classCount [1,2,4]             -- empty, since 4 exceeds the quadratic bound
#eval classCount [1,2,3,2,1,1]       -- finite by F7
#eval classCount [1,2,3,2,1,1,1]     -- infinite
#eval classCount [1,2,3,2,1,1,1,1]   -- finite by F7
```

### Infinitude results

* [Second coefficient two](HilbertModality/LowSecond.lean). Macaulay growth forces a block of twos followed by a possibly empty block of ones. The binary and pure plateau results combine with two constructions below and monotonicity in embedding dimension.
* [Positive ternary tails](HilbertModality/DropInvariant.lean). For $k\ge3$, $s\ge1$ and $e=k+s$, take the [two chains](HilbertModality/DropLaw.lean) $x,\ldots,x^e$ and $y,\ldots,x^{k-1}y$, together with $z$. Write $X=x^e$ and $R=x^{k-1}y$. Set $xz=0$, $yz=cX$. Use $(y^2,z^2)=(R+X,R)$ for $2k\le e+1$ and $(X,R+X)$ otherwise. The [radical powers](HilbertModality/DropGrid.lean) give the required dimensions. The [annihilators of the second and kth powers](HilbertModality/DropChange.lean) constrain arbitrary isomorphisms and comparison of products recovers $c^2$.
* [One two and a positive scalar tail](HilbertModality/FlagOrbit.lean). In embedding dimension four, attach three generators to a [single chain](HilbertModality/FlagLaw.lean). Their products fill a plane with a distinguished line given by the [last radical power](HilbertModality/FlagPowers.lean). A ternary pencil has twelve coefficients. The output matrix preserves the line, and simultaneous rescaling leaves at most eleven parameters per isomorphism class.
* [Cubic functions with final entry one](HilbertModality/CubicResult.lean). For $3\le n\le w\le\binom{n+1}{2}$, the [lift](HilbertModality/CubicLift.lean) adds $w-n$ independent degree-two directions to a symmetric trilinear form. The [triple product](HilbertModality/CubicSplit.lean) recovers the form up to a linear change of variables that absorbs scaling of the socle. This gives the lower bound $\binom{n+2}{3}-n^2$. For $3\le w<n$, adjoining annihilating generators to the case $(1,w,w,1)$ gives infinitude.
* [One additional generator](HilbertModality/SingleExtra.lean). For $e\ge3$ and minimal embedding dimension $n$ for the quadratic layer, the lower bound after adjoining one generator improves to $q-n^2$ where $q=h_e$. The scalar change on the new generator is absorbed by homogeneity in the tangent matrix. In particular every full ternary truncation of degree at least three acquires infinitely many classes upon raising the embedding dimension to four.

### Proof of the unrestricted converse

[FiniteFrontier](HilbertModality/FiniteFrontier.lean) and [FiniteReduction](HilbertModality/FiniteReduction.lean) reduce infinitude to the first admissible embedding dimension outside the finite list for each fixed tail from degree two onward. With $n=h_1$ and $e$ the last degree, the earlier bounds allow us to assume $h_2\ge3$, $e\ge3$ and a [first deficient layer](HilbertModality/Defect.lean) $d<e$, where $h_d<\binom{n+d-1}{d}$ and every earlier layer is full. [`Rows.Defect.reduce`](HilbertModality/DefectReduced.lean) combines the general estimates and the three remaining cases below.

**Construction and comparison.** A [finite inverse system](HilbertModality/RowTypes.lean) consists of functionals on nonconstant monomials. Its span is closed under contraction by each generator. In order $i$ the restrictions to degree $i$ have rank $h_i$. [RowProduct](HilbertModality/RowProduct.lean) constructs the commutative associative law and proves that the span of words of length at least $i$ is its $i$-th power for $i\ge1$. This computes the actual filtration even when the functionals have lower-order terms. [RowTangent](HilbertModality/RowTangent.lean) extracts the leading change of variables from an arbitrary isomorphism. [RowCount](HilbertModality/RowCount.lean) proves infinitude either by distinguishing infinitely many parameters or by bounding the dimension of the parameters in each single orbit strictly below that of the parameter space.

**Uniform bounds.** [HighDefect](HilbertModality/HighDefect.lean) handles $n,d\ge3$ and also $d=2$ with $h_2\ge6$. The arguments use [variation of a quotient layer](HilbertModality/VaryLower.lean), [configurations on a projective line](HilbertModality/LineLower.lean), [changes in lower-order terms](HilbertModality/GapResult.lean) and [ternary cubics inside a larger space](HilbertModality/WindowLower.lean). For configurations, [RowAction](HilbertModality/RowAction.lean) accounts for permutations before comparing parameters.

* **Four generators.** The only remaining case with $n\ge4$ is [$(1,4,5,7)$](HilbertModality/FourResult.lean). Twelve coefficients vary independently. Two $2\times2$ blocks from the tangent map and its inverse suffice to express all the coefficients for a fixed isomorphism class by polynomials in eight variables.
* **Three generators.** The small quadratic layers have $h_2\in\{3,4,5\}$ and $h_4\le3$. [StemMatrix](HilbertModality/StemMatrix.lean) treats $h_2=3,\ h_3\le2$. [TernaryInfinitude](HilbertModality/TernaryInfinitude.lean) combines [three cubic outputs](HilbertModality/TripleLower.lean), [projective frames](HilbertModality/FrameResult.lean), a [binary quartic detected by mixed products](HilbertModality/MixedResult.lean) and the [five-quadrics argument](HilbertModality/PairResult.lean). The [point construction](HilbertModality/FanRows.lean) allows each point to have its own final degree. [FanImage](HilbertModality/FanImage.lean) and [FanCompare](HilbertModality/FanCompare.lean) control how the corresponding corrections transform.
* **Two generators.** [BinaryInfinitude](HilbertModality/BinaryInfinitude.lean) uses [RepeatLower](HilbertModality/RepeatLower.lean) for the remaining plateaux with $d\ge4$. When $h_3=3$, a later drop uses [a projective frame](HilbertModality/FrameResult.lean). A constant run of threes through $e\ge6$ uses [the relation](HilbertModality/CubeResult.lean) $y^3=a x^4 y+x^6$, for which the comparison recovers $a^3$.

For $n=2$, $h_2=3$, $h_3=2$, let $t$ be the last degree with $h_t=2$. For $t\ge4$ the construction depends on where the final degree $e$ falls.

| Range | Relations used to distinguish the parameter $a$ |
|---|---|
| [$e\le2t-2$](HilbertModality/NearResult.lean) | $xy^2=x^t,\quad y^3=a x^{t-1}y$ |
| [$e\ge2t-1$](HilbertModality/FarResult.lean) | $xy^2=x^{t-1}y+x^{e-1},\quad y^3=a x^e$ |

[JetDegree](HilbertModality/JetDegree.lean) and [JetCoeff](HilbertModality/JetCoeff.lean) control nonlinear terms by ordinary and weighted degree. For $t=3$ and $e>3$, the exceptions to F7 are $e=4$, handled by [binary quartics](HilbertModality/BinQuartic.lean), and $e=6$, where the second construction uses $xy^2=x^{e-1}$ and $y^3=a x^e$.

## Modality-one list

[OneShape](HilbertModality/OneShape.lean) states these families with free indices and proves both directions of the equivalence `oneTemplate_iff_shape`. For admissible $H$ the result `modality_at_most_one_iff_shape` gives the threshold directly as `FiniteShape H ∨ OneShape H`.

Indices are nonnegative integers. As in the finite list, $a^{[j]}$ denotes a block of length $j$. The [tests](HilbertModality/Tables.lean) compare the whole sequence. For row E write $N(k,s)=(1,3,2^{[k-1]},1^{[s]})$ and put

$$
T=\{(3,1),(4,2)\}\ \cup\ \{(k,s):3\le s,\ s+7\le 2k\}.
$$

| Row | Hilbert function | Range |
|---|---|---|
| [A](HilbertModality/BinaryResult.lean) | $(1,2^{[k]},1^{[s]})$ | $k\ge3,\ 2\le s,\ s+3\le2k$ |
| [B](HilbertModality/TerminalRows.lean) | $(1,2,3,2^{[k-2]},1^{[s]})$ | $k\ge3$ with the ranges below |
| [C](HilbertModality/BinaryCubicBounds.lean) | $(1,2,3^{[m]},2^{[b]},1^{[s]})$ | The four cases below |
| [D](HilbertModality/TerminalRows.lean) | $(1,2,3,4,1)$, $(1,2,3,4,5,1^{[s]})$, or $(1,2,3,4,4^{[u]})$ | $s\ge2$ and $1\le u\le4$ for the respective families |
| [E](HilbertModality/NarrowClassification.lean) | $N(k,s)$ | $k\ge3$ and either $s=0,\ k\equiv2\pmod3$, or $s>0,\ (k,s)\notin T$ |
| [F](HilbertModality/TerminalRows.lean) | $(1,4,2^{[t]},1^{[s]})$ | $t\ge1$ and either $t=1$ or $s=0$ |
| [G](HilbertModality/TerminalRows.lean) | $(1,3,3,1^{[s]})$, $(1,3,4,5)$, $(1,3,5,7,9)$, $(1,3,6,1)$, $(1,3,6,9)$, $(1,4,8)$, or $(1,4,9,16)$ | $s\ge0$ |

**Row B** uses these ranges of $s$.

| $k$ | Allowed $s$ |
|---|---|
| 3 | $0,1,3$ |
| 4 | $s\ne2$ |
| 5 | $s=0$ or $s\ge5$ |
| $\ge6$ | $s\le2$ except $(k,s)=(7,2)$, or $s=2k-7$, or $s\ge2k-5$ |

**Row C** is the union of the following cases.

| $m$ | $b$ | $s$ |
|---|---|---|
| $m\ge5$ | 0 | 0 |
| 2 or 3 | 0 | $s\ge2$, excluding $(m,s)=(3,3)$ |
| 2 | 1 | $s\ge2$ |
| 2 | $b\ge2,\ b\ne3$ | 0 |

For $k\ge3$, [Theorem 11.4](HilbertModality/NarrowClassification.lean) gives modality exactly two for $N(k,s)$ if and only if $(k,s)\in T$. The [upper bound](HilbertModality/NarrowTables.lean) uses two-parameter polynomial tables. The [lower bound](HilbertModality/NarrowInterval.lean) treats the isolated pairs and the interval. Outside $T$, `Narrow.Drop.outside` proves the upper bound one.

```lean
example : ModalityExactly [1,2,3,3,2,2] 1 := OneTemplate.modality (by rfl)
example : ModalityAtLeast [1,2,3,3,2,2,2] 2 :=
  remainingCases _ (by rfl) (by unfold FiniteTemplate; decide) (by unfold OneTemplate; decide)
example : ModalityExactly [1,2,3,3,2,2,2,2] 1 := OneTemplate.modality (by rfl)
example : ModalityExactly (narrow 5 3) 2 := (exactTwoStatement 5 3 (by decide)).mpr (by decide)
```

## Higher modality bounds

[HigherClassification](HilbertModality/HigherClassification.lean) applies [`classification_of_bounds`](HilbertModality/Cases.lean) directly. The [finite classification](HilbertModality/FiniteClassification.lean), [admissibility](HilbertModality/TemplateAdmissible.lean) and [disjointness](HilbertModality/Disjoint.lean) give [`OneTemplate.lower`](HilbertModality/HigherModalityBounds.lean). Pairing it with the upper bound gives `OneTemplate.modality`. The finite proof already uses some direct lower bounds, so this uniform deduction must come later.

For the complement, `remainingCases` separates last degree two and applies [`lower_at_first`](HilbertModality/Residual.lean) with the union of the two lists. At the least admissible embedding dimension outside the union, use the [full penultimate layer](HilbertModality/Penultimate.lean) or `Rows.off_list`. Adjoining socle generators transfers the bound to all larger dimensions. The same minimum argument applies to the finite list alone in [FiniteFrontier](HilbertModality/FiniteFrontier.lean).

The following estimates also give the four conjuncts of [`HigherModalityBounds`](HilbertModality/HigherModalityBounds.lean).

| Clause | Proof | Scope |
|---|---|---|
| Four-generator plateau | [`Pencil4.plateau`](HilbertModality/PencilFourUpper.lean) | $t\ge1$. The pencil handles $t=1$. [QuartetUpper](HilbertModality/QuartetUpper.lean) covers longer plateaux by finitely many affine lines. |
| Upper bound one | [`LaterOneRows.upper`](HilbertModality/HigherClassification.lean) | All of B–G, including plateaux. Row A has [both bounds](HilbertModality/BinaryResult.lean) separately. |
| Lower bound two | [`Rows.off_list`](HilbertModality/OffListBounds.lean) | First admissible embedding dimension outside both lists with a non-full penultimate layer in degree at least three. [Residual](HilbertModality/Residual.lean) gives the minimum argument. |
| Upper bound two | [`Narrow.exactRange`](HilbertModality/NarrowTables.lean) | Follows from `Narrow.allPositive`, which holds for $k\ge2,\ s\ge1$. |

The estimates also prove `residualBounds`. The proved equivalences `residualBounds_iff_higher` and `classification_iff_higher` give an alternative route. The final bundle uses [`fiveStatements_iff_classification`](HilbertModality/FamilyComparison.lean).

### How the higher bounds are proved

* **Upper bounds.** A [finite collection of polynomial multiplication tables](HilbertModality/PolynomialTables.lean) gives an upper bound by the number of parameters. A second method uses [derivations of the complex field](HilbertModality/FieldVelocities.lean). For each algebra and every pair of field derivations, it suffices to [lift a nontrivial linear combination](HilbertModality/LiftingDerivations.lean) to the algebra. [InfinitesimalBounds](HilbertModality/InfinitesimalBounds.lean) applies this criterion to constructible sets meeting each orbit in finitely many points. It treats every orbit-dimension stratum.
* **Row C.** The proof separates [pure plateaux](HilbertModality/BinaryCubicPlateau.lean), [direct drops](HilbertModality/BinaryTripleDrop.lean), [one intervening two](HilbertModality/BinarySingleBounds.lean) and [terminal blocks of twos](HilbertModality/BinaryCubicBounds.lean). In the last case put $N=b+1$. After a [change of generators](HilbertModality/BinaryLastForm.lean), the three strings start with $1,y,w$, where $w=y^2-vx^n$ and $x^2w=0$. Their lengths are $N+3,N+2,2$. The [lifting proof](HilbertModality/BinaryLastLift.lean) reduces the bound to linear relations, which [BinaryLastEquations](HilbertModality/BinaryLastEquations.lean) derives from the multiplication table. The [rank computation](HilbertModality/BinaryLastRank.lean) includes the exceptional pair $(N,n)=(5,4)$. The excluded block length $b=3$ has modality at least two.
* **Lower bounds.** [Rows.off_list](HilbertModality/OffListBounds.lean) first separates [quadratic rank at most two](HilbertModality/LowSecondBounds.lean). At the first degree where the Hilbert function falls below full growth, the proof uses [binary](HilbertModality/BinaryThreeLower.lean), [ternary](HilbertModality/TernaryLowerBounds.lean), [small quadratic](HilbertModality/SmallQuadraticStart.lean) and [higher defect](HilbertModality/HigherDefectBounds.lean) estimates. [InfinitesimalFamilies](HilbertModality/InfinitesimalFamilies.lean) gives a finite-fibre criterion for families using the Leibniz rule and constructibility.

<details>
<summary>Alternative reductions of the classification</summary>

`FiveStatements` is equivalent to both [`ClassificationStatement`](HilbertModality/FamilyComparison.lean) and [`GeometricBounds`](HilbertModality/QuadraticBounds.lean). The theorem [`classification_iff_residual`](HilbertModality/Residual.lean) identifies `ClassificationStatement` with `ResidualBounds`.

The pairs of lemmas `classification_iff_…` and `residualBounds_iff_…` use the same suffixes.

| Suffix | Equivalent statement |
|---|---|
| `remaining` | [`RemainingBounds`](HilbertModality/Remaining.lean) |
| `reduced` | [`ReducedBounds`](HilbertModality/ReducedBounds.lean) |
| `positive` | [`PositiveBounds`](HilbertModality/FiniteRows.lean) |
| `plateau` | [`PlateauBounds`](HilbertModality/PlateauBounds.lean) |
| `higher` | [`HigherModalityBounds`](HilbertModality/HigherModalityBounds.lean) |

</details>

## Higher-degree results

The finite and modality-one lists are [admissible](HilbertModality/TemplateAdmissible.lean) and [disjoint](HilbertModality/Disjoint.lean). The [degree-two finite list](HilbertModality/QuadraticFinite.lean) is exact. For $(1,n,2^{[t]})$ with $t\ge1$, the [ternary dichotomy](HilbertModality/PlateauResult.lean) is complete and [the lower bound](HilbertModality/AxesLower.lean) is $n-3$ for every $n\ge3$. The [quadratic lower bounds](HilbertModality/QuadraticBounds.lean) include every off-list function of socle degree two. The [full penultimate layer](HilbertModality/Penultimate.lean) and [two cubic ranges](HilbertModality/CubicRange.lean) are also settled under the hypotheses below.

Write $e$ for the socle degree, $n=h_1$, $q=h_e$ and $M=h_{e-1}^{\langle e-1\rangle}$ for the maximum final entry allowed by Macaulay growth.

* [Last-layer quotients](HilbertModality/LayerBound.lean) give modality at least $\max(0,q(M-q)-n^2+1)$ for $e\ge2$. Start with an algebra having last entry $M$ and vary its full-rank quotients on the last power. [LayerOrbit](HilbertModality/LayerOrbit.lean) bounds each isomorphism class by $n^2+q^2-1$ parameters.
* [Adjoining annihilating generators](HilbertModality/SocleMonotone.lean) preserves any lower bound with the same tail from degree two onward. [Cancellation](HilbertModality/SocleCancellation.lean) uses a common hyperplane complement.
* [Extra generators](HilbertModality/ExtraBounds.lean) give a second estimate. Suppose $e\ge3$ and the original $h_2$ needs all $n$ generators. After adjoining $k$ generators the modality is at least $q\binom{k+1}{2}-n^2-k^2$. Their products with one another are arbitrary elements of the last power. [ExtraIsomorphism](HilbertModality/ExtraIsomorphism.lean) recovers these products under an arbitrary algebra isomorphism.
* [Full penultimate layer](HilbertModality/Penultimate.lean) handles $n\ge4$, $e\ge3$ and $h_{e-1}=\binom{n+e-2}{e-1}$. The full truncated algebra gives modality zero. Every smaller admissible final coefficient gives modality at least two. [SmallTop](HilbertModality/SmallTop.lean) proves both lower-bound implications for a full penultimate layer in all embedding dimensions when $e\ge3$. The proof checks the endpoints for $(n,e)=(2,3),(2,4),(3,3)$ against the templates.
* [Cubic functions](HilbertModality/CubicRange.lean) with $H=(1,n,w,q)$, $w\ge17$ and $q<w^{\langle 2\rangle}$ have modality at least two. When $w=\binom{a+1}{2}$ with $a\ge4$, the entire cubic range is settled. Modality is zero exactly for $n=a$ and $q=\binom{a+2}{3}$, and at least two otherwise.

## Counting by length

Section 15 counts distinct admissible Hilbert functions $H$ of length $\ell=\sum_{i=0}^e h_i=1+\sum_{i=1}^e h_i$. In the namespace `HilbertModality.Counts`, the [definitions](HilbertModality/CountFamilies.lean) of `f`, `g` and `a` use actual modality zero, one and at most one. Each function contributes once regardless of its number of isomorphism classes.

| Manuscript | Theorem | Content |
|---|---|---|
| Theorem 15.1 | [`count_one`](HilbertModality/CountOne.lean) | The seven formal power series in $\mathbb Z[[q]]$, the initial table, $g_{\ell+12}=g_\ell+9$ from length 31, the sharp cutoff and all eventual periods of $4g_\ell-3\ell$. |
| Theorem 15.2, finite count | [`f_eq`](HilbertModality/CountFinite.lean) and [`f_formula_17`, `f_sharp_17`](Checks/Counts.lean) | All finite contributions and the simplified formula from length 17, with failure at 16. |
| Theorem 15.2, combined count | [`count_at_most_one`](HilbertModality/CountAtMostOne.lean) | $a_\ell=f_\ell+g_\ell$, the initial table and the exact formula for $\ell\ge31$, with failure at length 30. |
| Corollary 15.3 | [`counts`](HilbertModality/CountCorollary.lean) | The exceptional-set bound, all three error estimates, the two equivalences with Singmaster's conjecture and the limiting proportions $3/8$ and $5/8$. |

For $\ell\ge17$ the finite count is
$$
f_\ell=\ell+5+\left\lfloor\frac{\ell-3}{4}\right\rfloor+
[2\mid\ell\ \text{and}\ 6\nmid\ell]+B(\ell)+Q(\ell).
$$
The [library calculation](HilbertModality/CountAtMostOne.lean) simplifies the finite part from length 31. The [additional proof](Checks/Counts.lean) checks the remaining 14 lengths using the exact count and gives $f_{16}=26$ where the expression gives $25$.

For $\ell\ge31$ the combined count is
$$
a_\ell=2\ell+8+[\ell\text{ odd}]+[3\mid\ell]+B(\ell)+Q(\ell).
$$
[`ordered`](HilbertModality/CountPascal.lean) counts the ordered pairs $(n,e)$ with $n,e\ge2$ and $\binom{n+e}{e}=\ell$. It is $B(\ell)$ in the paper. The term $Q(\ell)$ detects whether $8\ell+9$ is a square. At length 35 both $(3,4)$ and $(4,3)$ contribute. The checked result is $f_{35}=51$, $g_{35}=31$, $a_{35}=82$.

The [row counts](HilbertModality/CountOneRows.lean) and [finite counts](HilbertModality/CountFinite.lean) prove disjointness and recover each family's indices. The [support argument](HilbertModality/CountBounds.lean) gives an explicit bound of $33+3\lfloor\sqrt{8X+9}\rfloor$ on the number of exceptional lengths up to an integer $X$. The estimates and limits are unconditional. The equivalences leave Singmaster’s conjecture undecided.

## Proof guide

* [Augmentation](HilbertModality/Augmentation.lean) proves locality and identifies the residue field from scalar representatives modulo nilpotents. The same argument applies to graded quotients, truncations, unitisations and the filtered example.
* [ScalarLayer](HilbertModality/ScalarLayer.lean) propagates equality of a positive power of nested ideals to every higher power. [CommonWords](HilbertModality/CommonWords.lean) detects equality in a common quotient by evaluation on all marked models, transferring the tables for F7–F10.

* **Existence.** [Growth](HilbertModality/Growth.lean) and [Carry](HilbertModality/Carry.lean) establish the Macaulay arithmetic. [OrderIdeal](HilbertModality/OrderIdeal.lean) and [MonomialIdeal](HilbertModality/MonomialIdeal.lean) construct finite lex segments and their quotient. In the reverse direction [AssociatedGraded](HilbertModality/AssociatedGraded.lean) constructs the homogeneous ideal from actual maximal-ideal powers. [StandardMonomials](HilbertModality/StandardMonomials.lean) and [ShadowBound](HilbertModality/ShadowBound.lean) give the numerical growth bound.
* **Finiteness.** [Finiteness](HilbertModality/Finiteness.lean) proves `ModalityExactly H 0 ↔ Realizable H ∧ FinitelyManyClasses H` for every list, retaining the empty-locus convention. [Components](HilbertModality/Components.lean) finds a shared minimal prime for a full-dimensional orbit and its stratum. [PolynomialImage](HilbertModality/PolynomialImage.lean) and [OrbitPolynomial](HilbertModality/OrbitPolynomial.lean) prove that orbits sharing that component intersect.
* **Presentations.** [IncidenceChange](HilbertModality/IncidenceChange.lean) compares coordinate rings on marked charts. [IncidenceFibers](HilbertModality/IncidenceFibers.lean) computes the dimensions contributed by generators and frames. [TransportProof](HilbertModality/TransportProof.lean) proves the dimension shift for every invariant subset, using a finite cover by marks chosen from words.
* **Families.** [Chevalley](HilbertModality/Chevalley.lean) proves constructibility of polynomial images on complex points. [FiberInduction](HilbertModality/FiberInduction.lean) decomposes a constructible relation by projecting away one coordinate at a time. [Transversal](HilbertModality/Transversal.lean) produces a slice with finite intersections with entire orbits. [FamilyModel](HilbertModality/FamilyModel.lean) turns that slice into an irreducible closed affine parameter variety. [FamilyComparison](HilbertModality/FamilyComparison.lean) proves both threshold implications.
* **Upper bounds.** [NormalForms](HilbertModality/NormalForms.lean) proves that a subset of the law locus of dimension at most $r$ meeting every orbit gives modality at most $r$. In particular a finite list of polynomial normal forms in $r$ parameters suffices. Distinct parameters may give isomorphic laws.
* **Tools for F4–F6 and row A.** [WordBound](HilbertModality/WordBound.lean) applies when a finite list of words contains the unit in its span and the span is closed under multiplication by every generator. [BinaryQuotient](HilbertModality/BinaryQuotient.lean) specializes the test to two generators. Mathlib’s `finrank_le_of_span_eq_top` then bounds the dimension. [ScalarLayer](HilbertModality/ScalarLayer.lean) applies Nakayama’s lemma to lift a generator of a one-dimensional layer. [BinaryUnits](HilbertModality/BinaryUnits.lean) applies Hensel’s lemma to $T^n-u$ for $n>0$ and a unit $u$. Nilpotence makes the algebra complete, and the derivative at a nonzero residue root is a unit.
* **Binary chains.** Write $H=(1,2^{[k]},1^{[s]})$ with $k\ge 2$. The Lean abbreviation `Binary.H t s` uses $k=t+2$. The [two chains](HilbertModality/BinaryModel.lean) give a dimension bound for the quotient. A [square relation](HilbertModality/BinarySquare.lean) gives finitely many classes for $s=0$ and [normalization of the endpoint](HilbertModality/BinaryEndpoint.lean) handles $s=1$.
* **Longer tails.** For $s\ge 2$ choose $x,z$ with $x^{k+s}\ne 0$, $x^k z=0$ and $z^2=x^r u z+x^j v$ for units $u,v$. Multiplication by $x^k$ forces $j>s$. If $s\ge 2k-2$ and $r<k$, then $j>2r$. [Rescaling](HilbertModality/BinaryLong.lean) removes the two unit factors. This completes [F4](HilbertModality/BinaryCases.lean). For $j=2r$, [splitting off the scalar part](HilbertModality/BinarySeries.lean) of $v/u^2$ and [rescaling](HilbertModality/BinaryParameter.lean) leave a single scalar. The [multiplication tables](HilbertModality/BinaryTable.lean) depend affinely on this scalar. The [affine table criterion](HilbertModality/AffineTables.lean) gives the [upper bound on row A](HilbertModality/BinaryUpper.lean).
* **Distinct parameters in row A.** For $2\le s\le 2k-3$ take $r=\lfloor s/2\rfloor+1$. The family $x^{k+s+1}=x^k z=0$, $z^2=x^rz+c x^{2r}$ has [the required ordinary ranks](HilbertModality/WeightRanks.lean). With weights $1,r$, the [leading terms under any isomorphism](HilbertModality/WeightChange.lean) are $ax,bz$. Comparing $x^rz$ and $x^{2r}$ [recovers the scalar](HilbertModality/WeightInvariant.lean) when $c\ne0$. Using $c=1,2,\ldots$ suffices for [infinitely many classes](HilbertModality/BinaryLower.lean). Together with the upper bound this proves [the dichotomy for every $k\ge2$](HilbertModality/BinaryResult.lean). Adjoining socle generators gives the lower bound one for the same tails in larger embedding dimensions.
* **Cubic tails.** In F5, $H=(1,2,3,1^{[s]})$ with $s\ge1$. Choose $x$ whose [cube generates the third power](HilbertModality/CubeGenerator.lean) and choose $y$ so that $x^2 y=0$. The [other cubic products](HilbertModality/CubicSocle.lean) lie in the last power. When $s>1$ a [rescaling](HilbertModality/CubicScale.lean) reduces their coefficients to zero or one. When $s=1$ choose a [zero of the binary cubic](HilbertModality/CubicShort.lean) and normalize the two remaining coefficients. The [dimension estimate](HilbertModality/CubicModel.lean) on the resulting presentation proves [finiteness](HilbertModality/CubicFinite.lean).
* **Quartic tails.** In F6, $H=(1,2,3,4,1^{[s]})$ with $s\ge2$. A [fourth power](HilbertModality/QuarticGenerator.lean) generates the fourth power of the maximal ideal. The [scalar layer argument](HilbertModality/ScalarLayer.lean) used in F5 also gives $x^3y=0$. The other quartics containing $y$ are [multiples of $x^e$](HilbertModality/QuarticSocle.lean). An [affine change](HilbertModality/QuarticMove.lean) and a [dilation](HilbertModality/QuarticScale.lean) normalize those three coefficients to zero or one. The [quotient presentation](HilbertModality/QuarticModel.lean) then yields [finiteness](HilbertModality/QuarticFinite.lean).
* **Quadratic laws.** For $H=(1,n,q)$ with $n,q>0$ and $q$ at most $N=\binom{n+1}{2}$, [quadratic_lower](HilbertModality/QuadraticBounds.lean) proves modality at least $r$ whenever $r+n^2+q^2-1\le Nq$. The full-rank symmetric tensors have dimension $Nq$. A change of basis on the two graded pieces accounts for at most $n^2+q^2-1$ parameters. The scalar action removes one parameter. This proves the necessary finite-list condition and the necessary condition for modality at most one in every quadratic case. [Two outputs](HilbertModality/TernaryOutputs.lean) and [two relations](HilbertModality/TernaryRelations.lean) give finiteness for $(1,3,2)$ and $(1,3,4)$ respectively. Together these results prove [quadratic_finite_iff](HilbertModality/QuadraticFinite.lean) for every admissible function of socle degree two. In particular, [pencil_lower](HilbertModality/QuadraticBounds.lean) gives at least $n-3$ parameters for $(1,n,2)$ when $n\ge 3$.
* **Two surviving cubics (F7).** For $H=(1,2,3,2,1^{[s]})$ with $s=2$ or $s\ge4$, write $e=s+3$. An [adapted pair](HilbertModality/SevenOrient.lean) has $x^3y=0$ and either $xy^2\in\mathfrak m^4$ or $x^2y,y^3\in\mathfrak m^4$. The [filtered relations](HilbertModality/SevenForms.lean) retain terms in degrees $e-1$ and $e$. A [quadratic change](HilbertModality/SevenClean.lean) and [diagonal scalings](HilbertModality/SevenNormal.lean) reduce them to finitely many possibilities. The condition $e\ne6$ is used for the pair of weights with determinant $6-e$ up to sign. The [spanning set](HilbertModality/SevenModel.lean) consists of $1,x,\ldots,x^e$, three lower words $y,xy,y^2$ and one transverse cubic.
* **Three surviving cubics (F8).** The [leading cubic relation](HilbertModality/EightPivot.lean) has a simple factor or is a cube. In the first case [lifting the factor](HilbertModality/EightLift.lean) and [completing the square](HilbertModality/EightDouble.lean) give $xy^2=x^k$. In the second case the cutoff $\mathfrak m^6=0$ gives a [depressed cubic](HilbertModality/EightTriple.lean) $y^3=ax^3y+bx^4+cx^4y+dx^5$. [Changing generators](HilbertModality/EightNormal.lean) leaves at most two coefficients with independent weights. The proof covers degrees $3,4,5$.
* **A single two (F9).** For a positive scalar tail, choose a [complementary quadratic](HilbertModality/NineStem.lean) $w$ with $xw=0$ and $\mathfrak m^3=(x^3)$. When $w$ is in the socle, [two binary quadratic forms](HilbertModality/NinePassive.lean) control the transverse products. Otherwise choose $yw=x^e$ and $zw=0$. The [remaining two weights](HilbertModality/NineCases.lean) have determinant $3-e$. The [degree-three argument](HilbertModality/NineShort.lean) instead completes the square and, in the split case, rescales the two cubes independently. The empty tail is the previously proved case $(1,3,2)$.
* **A plateau of twos (F10).** Choose [three generators](HilbertModality/TwoDirection.lean) with $\mathfrak m^2=x\mathfrak m$ and $xz=0$. Then $yz,z^2$ belong to the [last plane](HilbertModality/TenTop.lean). For the split relation, [separate the two chains](HilbertModality/TenSplit.lean) and [rescale them](HilbertModality/TenSplitScale.lean). For a repeated factor, [shear the terminal products](HilbertModality/TenMove.lean) before [completing the square](HilbertModality/TwoSquare.lean) to $y^2=x^p$. This order gives the upper bound without lifting a prescribed binary automorphism. The [four-generator proof](HilbertModality/QuartetSquare.lean) uses the same square completion. The only potentially dependent [pair of weights](HilbertModality/TenScale.lean) has determinant $\pm(3p-2e-2)$. For $t=e-1\ge2$ with $t\not\equiv1\pmod3$ it is nonzero.
* **The resonant ternary plateaux (row E with $s=0$).** [PlateauResult](HilbertModality/PlateauResult.lean) proves that $(1,3,2^{[t]})$ has modality one exactly for $t\ge2$ with $t\equiv1\bmod 3$ and modality zero for the other $t\ge1$. The [upper bound](HilbertModality/PlateauUpper.lean) keeps one coefficient of $z^2$ free in the repeated-factor case. The [tables](HilbertModality/PlateauTables.lean) use the two chains and $z$, which [span the radical](HilbertModality/TernarySpan.lean). For the lower bound put $e=t+1=3r-1$. The [family](HilbertModality/ResonanceLaw.lean) has $x^{e+1}=x^ey=xz=0$, $y^2=x^{2r}$, $yz=x^e$ and $z^2=cx^{e-1}y$. Its ordinary powers give the claimed ranks. With weights $1,r,2r-1$, [comparison of leading terms](HilbertModality/ResonanceInvariant.lean) forces $c^2=(c')^2$ under every isomorphism. Natural-number values of $c$ suffice.
* **Larger plateaux.** For $t\ge2$ start with [two disjoint chains](HilbertModality/AxesLaw.lean) of length $t+1$. Adjoin $k=n-2$ generators whose products form an arbitrary pair of symmetric forms in the last plane. In the associated graded algebra $xy=0$ forces at most one nonzero coefficient per output direction in the induced linear change on the two chains. [Factoring out a common scalar](HilbertModality/AxesLower.lean) leaves one parameter in finitely many charts. Absorb its scale into the $k$ by $k$ change of generators using a square root. The parameter space has dimension $k(k+1)$ and the inverse image of any orbit has dimension at most $k^2+1$. Thus the modality is at least $n-3$ for $n\ge3$. The quadratic pencil bound supplies $t=1$.
* **Finite covers.** In F7–F10 the [common quotient](HilbertModality/CommonWords.lean) imposes all polynomial identities shared by realizations of a given label. Its spanning words bound its dimension by the prescribed length. Evaluation is surjective for every realization, hence bijective. The proof needs neither uniqueness of labels nor a realization for every label.
* **One ternary relation (F11).** The case $(1,3,4)$ follows from the pencil argument. For $(1,3,5,7)$ a [quadratic dependence](HilbertModality/DefectPivot.lean) gives a relation with a nonzero square term. After [diagonalization](HilbertModality/DefectDiagonal.lean), quadratic perturbations remove the cubic terms containing any active variable. The [remaining cubic](HilbertModality/DefectNormal.lean) has at most two variables. The [quotient](HilbertModality/DefectModel.lean) is spanned by the sixteen monomials of degree at most three in which the first generator has exponent at most one. This proves [finiteness](HilbertModality/DefectFinite.lean).
* **Ternary scalar tails (F12).** Let $H=(1,3,6,1^{[s]})$ with $s\ge2$ and $e=s+2$. Choose a generator $x$ acting nontrivially from degree three to four. Its [cube generates the third power](HilbertModality/TripleCube.lean). Choose $y,z$ so that $x^2y=x^2z=0$. The [seven remaining cubic products](HilbertModality/TripleStart.lean) involving $y,z$ are multiples of $x^e$. Translating $x$ requires [corrections in degree $e-2$](HilbertModality/TripleShift.lean), including when $e=4$. A [binary cubic reduction](HilbertModality/TripleReduce.lean) shared with F11 and [weighted rescaling](HilbertModality/TripleWeight.lean) give a [finite cover](HilbertModality/TripleFinite.lean) by quotient presentations. Distinct codes need not give distinct isomorphism classes.
* **Examples.** [TwoClasses](HilbertModality/TwoClasses.lean) distinguishes two nonisomorphic algebras with Hilbert function $(1,2,1)$. [PencilFamily](HilbertModality/PencilFamily.lean) constructs a polynomial family on the affine line with Hilbert function $(1,4,2)$ and finite fibres over whole orbits. Together with [PencilFourUpper](HilbertModality/PencilFourUpper.lean) it gives modality exactly one.
* **Equal initial ideals.** [FilteredExample](HilbertModality/FilteredExample.lean) proves the example from Section 6.1. The quotients $A_c$ by $((x,y)^5,xy^2,y^3-cx^4,x^3y)$ all have Hilbert function $(1,2,3,2,1)$ and share the same initial ideal. In $A_0$, the class of $y$ has cube zero and survives modulo $\mathfrak m^2$. For $c\ne 0$, every element with cube zero lies in $\mathfrak m^2$. This rules out any algebra isomorphism between $A_0$ and $A_1$.

The [translation review](TRANSLATION.md) records how the manuscript is encoded. Import `HilbertModality` to use the proofs, or `HilbertModality.Statements` for the specification alone.

## Build and verify

The project pins Lean and Mathlib to v4.21.0. From the project directory run

```sh
lake build
lake env lean -DautoImplicit=false Checks/Proofs.lean
lake env lean -DautoImplicit=false Checks/OrbitOpenness.lean
lake env lean -DautoImplicit=false Checks/Audit.lean
lake env lean -DautoImplicit=false --run Checks/Replay.lean
lake env lean -DautoImplicit=false Checks/Inspect.lean
lake env lean -DautoImplicit=false Checks/Examples.lean
lake env lean -DautoImplicit=false Checks/Counts.lean
lake env lean -DautoImplicit=false --run Checks/Arithmetic.lean
```

On a fresh checkout with Elan installed, `lake exe cache get` can populate the Mathlib cache before the first build. To fetch just the imported modules and their dependencies, use

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' HilbertModality/*.lean HilbertModality/Terminal/*.lean | sort -u)
```

[Proofs.lean](Checks/Proofs.lean) checks terms against the original types and prints the axiom dependencies of the named proofs. For Proposition 2.7, `Verification.stratum_finite_of_zero` in that file proves the finite union assertion. [OrbitOpenness.lean](Checks/OrbitOpenness.lean) proves `Verification.lawOrbit_open_in_closure` by showing that the boundary of any law orbit in its closure is algebraic. The report supplement [Continuum](../formalisation-paper/checks/Continuum.lean) proves the continuum clause for the unmarked quotient. These assertions are separate from `FinitenessCriterion`. For Proposition 2.13, `Verification.stratum_le_of_lifting` in [Proofs.lean](Checks/Proofs.lean) derives the inequality on every nonempty stratum from [`Infinitesimal.upper`](HilbertModality/InfinitesimalBounds.lean).

[Audit.lean](Checks/Audit.lean) traverses every theorem declaration in the imported project modules, including private lemmas and generated theorems. It fails on any dependency beyond `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Checks/Replay.lean) loads only the external dependencies into a fresh environment, then sends the project declarations back through Lean’s kernel. It checks all theorem proofs and coalesces identical copies of generated lemmas. As in `Lean.Environment.replay`, unsafe and partial compiler code is excluded. [Inspect.lean](Checks/Inspect.lean) prints the original definitions. [Examples.lean](Checks/Examples.lean) proves the sample modalities and the existence of two distinct classes for $(1,2,1)$. It also checks `Examples.filteredExample : Examples.FilteredExample` and prints its axiom dependencies. [Counts.lean](Checks/Counts.lean) checks the counted sets, the series, the tables, the sharp finite formula and the asymptotic claims against explicit statements. Replay requires the filtered example, scalar-tail results, quadratic comparison, classification theorems and enumeration results. It also rejects a dependency on `FiniteHilbert`. The commands above run the files in `Checks` separately from the library replay.

## Numerical checks

[Arithmetic.lean](Checks/Arithmetic.lean) tests the numerical transcription. The optional [comparison](Checks/compare.py) uses Python 3.10 or later and the [portable checks](../computations/README.md). From this directory run

```sh
python3 -B Checks/compare.py ../computations
```

[Input hashes](Checks/sources.sha256) are relative to the repository root. The build reads no manuscript files and uses no numerical cross-checks as hypotheses.
