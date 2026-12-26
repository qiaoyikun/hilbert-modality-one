# Mathematical translation review

26 December 2026 · [Appendix D](../manuscript/sections/appendix-d-lean.tex) · [Five targets](HilbertModality/Statements.lean) · [Build instructions](README.md) · [Manuscript fingerprints](Checks/sources.sha256)

This review compares the Lean specification with the manuscript. [Current proof status](README.md) and [the proof audit](Checks/Proofs.lean) cover the subsequent formalization. Lean proves [all five targets](HilbertModality/HigherClassification.lean), including Theorems 14.1 and 11.4. The review below describes how the original definitions correspond to the paper.

## 1. Existence and admissibility

[Proposition 2.11](HilbertModality/Statements.lean) quantifies over every well-formed list $H=(1,h_1,\dots,h_e)$, including $(1)$. Each $h_i$ after the unit must be positive. Outside the list the coefficient is zero. The empty list, a missing unit, and an explicit trailing zero are invalid. The hypothesis is syntactic and does not assume either growth or existence.

The numerical side in [Numerics.lean](HilbertModality/Numerics.lean) is exactly the range $1\le i<e$ of inequalities $h_{i+1}\le h_i^{\langle i\rangle}$. For $h>i>0$, the algorithm takes the greatest $b$ with $\binom bi\le h$, adds $\binom{b+1}{i+1}$ and continues with $h-\binom bi$ in index $i-1$. The bound $h+i$ for the search is sufficient since $\binom bi\ge b-i+1$ for $b\ge i$. Pascal's identity gives the strict decrease of the upper indices. For $0\le h\le i$, the expansion has $h$ diagonal terms of value one, so the answer is $h$.

[Algebras.lean](HilbertModality/Algebras.lean) supplies two independent meanings of existence.

- `Realizable H` quantifies over finite-dimensional commutative unital Artinian local complex algebras. The canonical map from $\mathbb C$ to the residue field must be bijective. The carrier is in Lean's `Type`. Every finite-dimensional complex algebra can be transported to a finite coordinate space in this universe.
- `HasGradedQuotient H` quantifies over homogeneous ideals in $\mathbb C[x_1,\ldots,x_n]$, $n=h_1$. It measures the image of the homogeneous degree-$i$ subspace in the quotient for **all** $i$, including $0$ and $i>e$. The lex witness uses the manuscript's weakly decreasing variable words. The first differing variable in word order corresponds to the **largest** differing exponent index. Standard monomials come first and ideal monomials last.

For the necessary inequality the paper now follows [`Lex.raise_split`](HilbertModality/Carry.lean) and the [one-letter deletion bound](HilbertModality/ShadowBound.lean). Taking the end of a block is legitimate by Pascal's identity. The target also compares the numerical condition with nonemptiness of each geometric model. The lex witness is stated for the polynomial ring. The vanishing of all pieces above $e$ lets this witness descend to the truncation.

## 2. What is finite?

For a local model $A$, let $U_i$ be the ordinary ideal power $\mathfrak m_A^i$ viewed as a complex subspace of $A$. The quotient in `layerRank` is

$$
 U_i/\operatorname{comap}(U_i\hookrightarrow A,U_{i+1})
 = U_i/(U_i\cap U_{i+1}).
$$

As $U_{i+1}\subseteq U_i$, this is the desired successive quotient. `HasHilbert` checks all dimensions and explicitly requires $\mathfrak m_A^e\ne0$ and $\mathfrak m_A^{e+1}=0$. At $e=0$ this says $A\ne0$ and $\mathfrak m_A=0$.

`FinitelyManyClasses H` asks for an integer $r$ and $r$ actual models with function $H$ such that every model with that function is isomorphic to one of them. Repetition is harmless. `Isomorphic` means existence of an unmarked unital $\mathbb C$-algebra equivalence. It specifies no images of generators, graded splitting or basis.

`FinitenessCriterion` states the equivalence in Proposition 2.7 for **admissible** $H$. Its finite side never refers to either list or to an orbit dimension. `IntrinsicFiniteClassification` separately asks whether this property is equivalent to membership in the field or F1–F12. In [Classes](HilbertModality/Terminal/Classes.lean), `TerminalGeometry.Presentation.continuum_iff_modality` identifies positive modality with a bijection of the quotient with $\mathbb C$. The [supplement](../formalisation-paper/checks/Continuum.lean) proves it again using a choice of representative tables. Two further orbit assertions are checked separately. [`Verification.lawOrbit_open_in_closure`](Checks/OrbitOpenness.lean) proves that the difference between the Zariski closure of a law orbit and the orbit is algebraic, even without the finiteness hypothesis. In [`Verification.stratum_finite_of_zero`](Checks/Proofs.lean), restricting a finite cover by orbits to an invariant stratum yields a finite set of representatives in the stratum whose orbits have union exactly $X_j$.

## 3. Modality and presentations

### Laws and dimension

In [Laws.lean](HilbertModality/Laws.lean), $D=\sum_{i>0}h_i$ and $V=\mathbb C^D$. The ambient law is a bilinear map on $V$. Symmetry and associativity are conditions on $X_H$. Its coordinates include both orders of each input pair. On symmetric laws the duplicated entries satisfy linear equations.

`powerFromOne β t` means $V^{t+1}$. Its recursion spans products of one vector with the preceding power. The rank condition uses the sum of the list after dropping $t+1$ entries. Thus at $t=0$ the dimension is $D$, and at $t=e$ it is zero. The unit stays outside $V$. The orbit test quantifies over all $g\in\mathrm{GL}(V)$ satisfying $g\beta(u,v)=\gamma(gu,gv)$.

[Geometry.lean](HilbertModality/Geometry.lean) uses $\dim S=\dim_{\rm Krull}(\mathbb C[z]/I(S))$, with $I(S)$ the ideal of polynomials vanishing on the complex points of $S$. This measures the dimension of the Zariski closure. In every application the coordinate type is finite. The dimension type retains a bottom value for the empty set.

`ModalityAtLeast H r` asserts

$$
 \exists j\ge0,\quad X_{H,j}\ne\varnothing\quad\text{and}\quad
 \dim X_{H,j}\ge j+r,\qquad
 X_{H,j}=\{\beta\in X_H:\dim(\mathrm{GL}(V)\beta)=j\}.
$$

The stratum index is existential, so exceptional strata participate. For example, a generic-orbit-only definition would miss the reason for the entry $(1,4,9,16)$ in row G. `ModalityExactly H r` includes the lower bound $r$ and failure of $r+1$. An empty locus therefore has no exact natural modality, including zero. The field has a single law on the zero vector space. Its expected modality zero is a separate check, independent of the tables.

### Filtered ideals and charts

[Presentations.lean](HilbertModality/Presentations.lean) uses $T=\mathbb C[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^{e+1}$. The ideal $J$ is required to lie in $T_+^2$. The image of $T_+^i$ under the quotient map has dimension $\sum_{r=i}^e h_r$. All ideals with these properties are allowed, including inhomogeneous ones. The group consists of all $\mathbb C$-algebra automorphisms of $T$.

`Presents H β J` requires an injective complex-linear map of $V$ onto the image of $T_+$ in $T/J$ preserving products. The comparison requires both projections to be onto and tests equivalence in **both** directions for every pair of correspondences. The original `UnionShift` clause compares constructible unions of fixed orbit dimension. [`transportShift`](HilbertModality/TransportProof.lean) gives the stronger statement of the revised Theorem 2.3 on all invariant subsets. It specialises to every individual orbit. [Classes](HilbertModality/Terminal/Classes.lean) also proves `TerminalGeometry.Presentation.correspondence` for relative closures and irreducibility. The sign is fixed by

$$
 j_X+nD=j_Y+D^2.
$$

Section 2 compares two descriptions of the same ideal. The quotient $T_+/J$ has dimension $D$. Adjoining $1$ to that basis gives a basis of the $(D+1)$-dimensional quotient $T/J$. The unit stays fixed, so identifying the radical with $V$ contributes $D^2$ parameters. Choosing the $n$ generators of a law contributes $nD$. Lean uses the full quotient. For fixed $D+1$ marks $u_i\in T$, a chart records $q:T\to\mathbb C^{D+1}$ with kernel $J$ and $q(u_i)=e_i$. These conditions force the induced quotient map to be an isomorphism and determine $q$ uniquely. The chart coordinates evaluate $q$ on all words of length $e$ padded with units. This finite spanning list includes every monomial of degree at most $e$. Its redundancies are linear. A basis can be selected from the words modulo each $J$, giving chart coverage. The supremum is taken **after** measuring the image in each fixed chart. Measuring pairs $(u,q)$ instead would count auxiliary choices.

### Families

Theorem 2.3 compares all natural thresholds, including zero, for positive $e$, without assuming admissibility. `LawFamily` uses a nonempty irreducible closed affine parameter variety and polynomial coordinate functions on it. For every law in $X_H$ the inverse image of its **entire orbit** must be finite. Injectivity on classes would be stronger than required.

The paper permits an arbitrary irreducible parameter variety. For the attainable dimensions one can restrict to a nonempty affine open, retaining its dimension and finiteness of all orbit fibres. On a closed affine model regular coordinate functions are restrictions of polynomials. The [formal proof](HilbertModality/FamilyComparison.lean) works directly with the specified affine families and the marked charts. It constructs an affine parameter variety by adjoining an inverse coordinate and taking an irreducible component. It does not require a separate formalization of arbitrary parameter varieties or the Grassmannian.

### Lifting field derivations

For Proposition 2.13, [`Infinitesimal.Velocity`](HilbertModality/InfinitesimalFamilies.lean) describes an additive lift on the radical with the scalar and product Leibniz rules. At each law, for every pair of field derivations $D,E$, [`Infinitesimal.Bound`](HilbertModality/InfinitesimalBounds.lean) requires a lift of $aD+bE$ with $(a,b)\ne(0,0)$. The combination itself can vanish. [`Verification.stratum_le_of_lifting`](Checks/Proofs.lean) spells out these quantifiers and derives $\dim X_j\le j+1$ on every nonempty stratum.

The paper picks two algebraically independent coordinate values on a transverse slice. Lean uses [extensions of field derivations](HilbertModality/FieldVelocities.lean), [finite labels along orbit curves](HilbertModality/FiniteLabels.lean) and the dimensions of fibres of coordinate projections. [LiftingDerivations](HilbertModality/LiftingDerivations.lean) constructs sections over twisted scalars. For lower bounds [InfinitesimalFamilies](HilbertModality/InfinitesimalFamilies.lean) treats whole orbit fibres. For upper bounds [PolynomialTables](HilbertModality/PolynomialTables.lean) only requires that the tables meet every orbit.

### Generator changes and marked points

In [Lemma 2.8 and Remark 2.9](../manuscript/sections/02-modality.tex) the differential sends a parameter velocity into the orbit tangent precisely when a single infinitesimal substitution induces the same variation on every generator modulo the ideal. The paper uses the Grassmannian tangent space here. The formal proof of the lifting criterion above works with field derivations on laws and does not require an equivalence of the two tests.

After [Lemma 3.4](../manuscript/sections/03-presentations.tex) the paper fixes the target labelling before comparing two substitutions with the same linear part. Transport of individual selector lines uses transport of the marked sets in each degree. In Lean, [`Rows.Arrow.transport`](HilbertModality/RowTangent.lean) gives membership in the source row span on words of the specified degree. For evaluations at coordinate axes in degree $k\ge2$, [`Rows.Arrow.sparse`](HilbertModality/RowSparse.lean) uses the point rows on both sides to restrict the marked columns, as applied in [`Rows.Gap.mark`](HilbertModality/GapFamily.lean).

### One-dimensional layers

For $1\le d\le e$ with $h_d=1$, [`ScalarTail.chain_of_power`](HilbertModality/ScalarTail.lean) starts from any $x\in\mathfrak m$ with $x^d\notin\mathfrak m^{d+1}$. Under these assumptions `Chain.graded` constructs the covector directly on $\mathfrak m/\mathfrak m^2$. Its kernel is the image of $K=\mathfrak m\cap\operatorname{Ann}(x^{d-1})$. At $d=e$ the mixed products still lie in $\mathbb C x^e$, but they can be nonzero in the associated graded algebra. The product formula assumes $d<e$.

## 4. The threshold

`ClassificationStatement` includes the zero and one equivalences, the lower bound on the complement, the combined threshold, the three-generator exact-two complement, and the intrinsic finite classification. All geometric definitions are independent of [Tables.lean](HilbertModality/Tables.lean).

The paper proves lower bounds within the rows and derives Appendix A from Theorem 14.1. In Lean the [finite classification](HilbertModality/FiniteClassification.lean) is independent of that threshold. [`OneTemplate.lower`](HilbertModality/HigherModalityBounds.lean) uses it with admissibility and disjointness. The [assembly](HilbertModality/HigherClassification.lean) uses `classification_of_bounds` with the two exact list bounds, `remainingCases` and `Narrow.exactRange`. The lemma [`lower_at_first`](HilbertModality/Residual.lean) reduces both complement arguments to the least admissible embedding dimension outside the relevant list for a fixed tail. The original `ResidualBounds` and `HigherModalityBounds` are also proved. Their equivalences with the classification remain alternative proofs.

[`MainResults.threshold`](HilbertModality/MainResults.lean) expresses these conclusions using `Finite (IsomorphismClasses H)` and the indexed shapes. `MainResults.one_parameter` compares dimensions of polynomial families of laws with thresholds on presentation strata. The general family argument for ideals is in the mathematical paper.

**Theorem 3.8 and Proposition 4.2.** [Threshold](HilbertModality/Terminal/Threshold.lean) exposes `MainResults.terminal_formula` and `MainResults.terminal_threshold` for $n>0$, $d\ge2$ and $0<q\le N_d(n)$. The list is `TerminalGeometry.Terminal.profile n d q`, the full prefix followed by $q$. Natural subtraction gives the positive part of $q(N_d(n)-q)+1-n^2$. The binary specialisation is `binary_terminal`. The complete list of eight equality profiles is `terminal_one_iff`. At degree two `quadratic_threshold` proves all three comparisons, including the equality profiles, and `quadratic_pencils` gives $n-3$ truncated at zero in both orientations.

All the following auxiliary names are relative to `TerminalGeometry`.

- [Formula](HilbertModality/Terminal/Formula.lean) proves `Terminal.Shape.uniform_saving` by the nonscalar stabilizer estimate. The proof uses [quadratic first and second drops](HilbertModality/Terminal/Kernels.lean) and [higher-degree tests](HilbertModality/Terminal/CubicTests.lean). The strict finite cases reduce by duality to the local covers. `Terminal.Shape.unique_stratum` uses law coordinates. `Terminal.Shape.direct_extrema` gives the presentation and law dimensions and the least derivation dimension. [Automorphisms](HilbertModality/Terminal/Automorphisms.lean) identifies that dimension with the dimension of the group in a full algebra basis.
- [Coordinates](HilbertModality/Terminal/Coordinates.lean) proves `Presentation.local_coordinates` in a prescribed word chart on any nonempty open part of the orbit. For arbitrary $k$ the rank must be available in $\mathbb C/k$. [OpenSets](HilbertModality/Terminal/OpenSets.lean) gives `Presentation.modality_by_open_ideals` and `Parameters.generic_unique`. [Dimension](HilbertModality/Terminal/Dimension.lean) gives `Parameters.classOrbit_presentation` for the union of conjugate classes.
- [Diagram](HilbertModality/Terminal/Diagram.lean) proves `Terminal.Paired.recognition` for either minimum label and `Terminal.Shape.one_classification` for the order. In [Consequences](HilbertModality/Terminal/Consequences.lean), `Terminal.Shape.irregular_field` gives one finite extension for all exceptional vertices. The same module proves `Terminal.Shape.integral_dense` and `Terminal.Shape.restriction_bound`.
- In [Quartic](HilbertModality/Terminal/Quartic.lean), `TerminalQuartic.diagram` is an order isomorphism for $(1,2,3,4,1)$. The test `TerminalQuartic.arrow_iff` gives every cover. The special value of the parameter $b^3/a^2$ on $(a,b,0,1,0)$ is $-27/64$. [QuarticLabels](HilbertModality/Terminal/QuarticLabels.lean) proves `TerminalQuartic.dimensions` and transports the order and dimensions to $(1,2,3,4,4)$ in `TerminalQuartic.Relation`.

- For the splitting of derivations, [Derivations](HilbertModality/Terminal/Derivations.lean) proves `Terminal.Flow.generator_range` and constructs `derivationCoordinates`. It includes `Terminal.Paired.dual_coordinate` and `powers_coordinate` for one relation. The coefficients of the output products are divided by the multinomial coefficients.
- For binary cubic pencils [SignedDiagram](HilbertModality/Terminal/SignedDiagram.lean) gives `BinaryPencil.project_le` and `project_arrow`. [SignedLifts](HilbertModality/Terminal/SignedLifts.lean) identifies the second lift with the annihilator dual. For the parameter $s$ on the locus with at least three distinct roots, `square_criterion` assumes $s\ne0,\infty$. [SignedRanks](HilbertModality/Terminal/SignedRanks.lean) gets all labels from a single nonzero infinitesimal substitution and two strict steps.
- [PlaneOrder](HilbertModality/Terminal/PlaneOrder.lean) gives `TernaryCubic.eight_singular`. In [PlaneTest](HilbertModality/Terminal/PlaneTest.lean) use `TernaryCubic.Input.classify` on the ordinary coefficients of $x^3,x^2y,x^2z,xy^2,xyz,xz^2,y^3,y^2z,yz^2,z^3$. A result of `none` means the zero form. For a nonzero form `classify_iff` and `dual_classify_iff` identify its two classes. The node is `.regular (some (-27/4))`. The [examples](Checks/Examples.lean) check zero, all eight singular forms and three smooth forms.
- [PencilCount](HilbertModality/Terminal/PencilCount.lean) gives `Segre.Four.generic_eq` for four distinct roots, `score_complete` for the other **regular** classes and `counts` for the complement on both sides of duality. [SingularOrbits](HilbertModality/Terminal/SingularOrbits.lean) proves `SingularPencil.FourVariables.counts`. The complement of the four-root locus is larger than the set of classes of smaller orbit dimension.

The [dependency report](../formalisation-paper/evidence/dependencies.txt) follows the compiled proof terms from rows B, D, F and G to the terminal formula and checks that the formula does not refer back to the classification or to the earlier separate upper bounds.

Each row reconstructs the whole sequence. Counts of individual entries alone would lose their order. The following conventions are particularly sensitive to indexing.

| Row | Interpretation checked |
|---|---|
| F1–F3 | F1 includes $n=1$ and $e=1$. The field is separate. F2 starts at $n=2$ and F3 at $n=3$. |
| F4 and A | F4 counts twos **after** $h_1$, whereas A includes it. Thus $k=t+1$. |
| F7 and B | $k=3$ allows $s=0,1,3$ in B. The remaining $s$ give F7. At $k=7$, B excludes $s=2$ and $8$ but includes $7$ and $9$. |
| F8 and C | The number $m$ includes $h_2=3$. F8 uses $u=m-1$. Both length-fifteen exceptions $(m,b,s)=(3,0,3),(2,3,0)$ are outside C. |
| D | The last family counts the additional fours after $h_3=4$, so its upper endpoint is $u=4$. |
| F9, F10 and E | $k-1$ counts twos after $h_1=3$. For $s=0$, the condition $k\equiv2\pmod3$ in E complements $k-1\not\equiv1\pmod3$ in F10. |
| F and G | F uses $t=1$ or $s=0$ for $t$ twos after the four. G includes $(1,3,3)$ at $s=0$ and all six isolated functions, including $(1,4,9,16)$. |

## 5. Exact modality two

`ExactTwoStatement` quantifies over $k\ge3$ and $s\ge0$, with no extra hypothesis on $H$. It writes out the sequence and the right hand side directly. In particular $3\le s$ and $s+7\le2k$ express the whole interval without truncated subtraction. At $k=3,4$ the interval is empty. The exceptional pairs $(3,1),(4,2)$ are separate. At $k=5$ it first contributes $s=3$. The geometric conclusion includes failure of modality at least three.

## 6. Counting admissible Hilbert functions

The source [14-counts.tex](../manuscript/sections/14-counts.tex) is Section 15 in the compiled paper. The [three results](README.md#counting-by-length) use the same modality predicates as the classification. The weight is `List.sum` on the complete list. The cardinality is `Set.ncard` on a set of lists. Each cardinality calculation includes a separate proof of finiteness. The two Lean lists put zero at index zero. The paper prints lengths 1 through 30 together in Table 5.

**Theorem 15.1.** The [sets A–G](HilbertModality/CountOneRows.lean) agree individually with the seven Boolean tests. Membership in the union is equivalent to `OneShape`. A prefix distinguishes the rows and isolated cases. Counting the blocks after their fixed prefix recovers the indices. The [generating functions](HilbertModality/CountOne.lean) use `PowerSeries ℤ`, with `den j = 1 - q^j` and `den_mul_inv` proving the inverse identity for $j>0$. The theorem `g_period` says that a shift is an eventual period exactly when twelve divides it. The theorem `numerator` also verifies the degree, leading coefficient and support of the polynomial obtained by clearing the recurrence denominator.

**Theorem 15.2.** The [finite part](HilbertModality/CountFinite.lean) counts the field and F1–F12 before adding modality one. The two parts are disjoint by their modality predicates. The [Pascal calculation](HilbertModality/CountPascal.lean) separates the positive pairs with one coordinate equal to one. These give one occurrence at length two and two from length three on. The missing-quadric term starts at length nine, when $n=3$. The [initial table](HilbertModality/CountAtMostOne.lean) uses the proved fact that both indices of a nontrivial pair are at most six below length 36.

For (15.1), `f_eq` counts all lengths. From length 31, `plain_large` gives the contribution $\ell+5+\lfloor(\ell-3)/4\rfloor+[2\mid\ell\ \mathrm{and}\ 6\nmid\ell]$ before adding the ordered pairs and the missing-quadric term. The identity `square_large` holds from length 9. In [Counts.lean](Checks/Counts.lean), `f_formula_17` checks the further cases $17\le\ell\le30$ and proves the result for every $\ell\ge17$. The proof `f_sharp_17` verifies $26$ versus $25$ at length 16. The combined formula in `count_at_most_one` still starts at 31. The paper compares twelve consecutive lengths after subtracting $B(\ell)+Q(\ell)$.

**Corollary 15.3.** For the [exceptional set](HilbertModality/CountBounds.lean) write $2\le j\le k$ for the two coordinates. As $j$ increases up to $k$, the binomial coefficient at least doubles at each step. The parity of $j-2$ together with $(2k+1)2^{\lfloor(j-2)/2\rfloor}$ determines the pair. When $\binom{k+j}{j}\le X$, the latter integer is at most $\sqrt{8X+9}$. This gives the square-root bound directly. For one fixed length, the smaller coordinate and the orientation give $B(\ell)\le2\lfloor\log_2\ell\rfloor$.

The [asymptotic statements](HilbertModality/CountCorollary.lean) use real differences and Mathlib's big O relation at infinity. The exceptional-set estimate covers both integer and real cutoffs. `M` counts the positions $(r,i)$ with $i\le r$ and $\binom ri=\ell$. Each equivalence uses the uniform bound for **all** $\ell\ge2$. Neither the asymptotics nor the limits assume this conjecture. The finite-class proportion is also stated directly with `FinitelyManyClasses`. The denominator in both limits in `MainResults.conditional_limits` is the number $a_\ell=f_\ell+g_\ell$ of functions of modality at most one.

## Verification record

- Lean 4.21.0 and Mathlib at `308445d7985027f538e281e18df29ca16ede2ba3` built the library. [Inspection](Checks/Inspect.lean) showed only `propext`, `Classical.choice` and `Quot.sound` in the dependencies of each target. The definitions and the proofs were checked separately.
- The [library audit](Checks/Audit.lean) covered 19,051 theorem entries in 629 modules. [Kernel replay](Checks/Replay.lean) checked 24,520 distinct declarations. The [companion verification](../formalisation-paper/evidence/verification.txt) reports separate replays of the three project proof checks and seven report supplements.
- [Examples](Checks/Examples.lean) checks the [proof of the filtered example](HilbertModality/FilteredExample.lean) from Section 6.1. The initial ideal uses **all** elements of the ideal. Comparing the cubic parts of arbitrary relations handles cancellations that could affect their leading forms. The proof computes the Hilbert function from actual maximal-ideal powers and uses the cube-zero elements to distinguish the two quotients.
- [Counting checks](Checks/Counts.lean) expand the three counted sets and check the seven series, the initial tables, the sharp finite count and the corollary.
- [Arithmetic](Checks/Arithmetic.lean) passed 28 targeted examples and enumerated all 16,384 positive lists with unit and total length at most 15. Exactly 762 passed growth. The tables predicted 178 finite and 72 modality-one functions. Among the other 512, three have the exact-two label from Theorem 11.4. The remaining 509 carry only the lower-bound label in this test.
- [Comparison](Checks/compare.py) matched the separate lexicographic extension counts at 2,048 pairs, every key and classification label in the through-15 table, 6,512 boundary inputs with $3\le k\le120$, and 68,005 listed functions up to length 256. The last check ranges over listed functions only. The manuscript bundle is an arithmetic comparison source and has no place in the definitions of the moduli problem.

These numerical checks address transcription. The [classification proof](README.md#higher-modality-bounds) derives the geometric conclusions for arbitrary admissible Hilbert functions from the original definitions. The proof audit and kernel replay are separate from the numerical comparison.
