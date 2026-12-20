# What the sample calculations establish

## What the rank calculation measures

Work over $\mathbb Q(u,v)$, let $n=h_1$, put $T=\mathbb Q(u,v)[x_1,\ldots,x_n]/(x_1,\ldots,x_n)^{e+1}$, and write $I=(f_1,\ldots,f_a)$ for the relation subspace generated as an ideal. Let $B=T/I$. The tested map is
$$
 \mathfrak m_B^n\longrightarrow B^a,\qquad
 (g_i)\longmapsto\left(\sum_i g_i\,\partial_{x_i} f_j\right)_j .
$$
Call its rank $r$. Appending the two columns $(\partial_u f_j)_j,(\partial_v f_j)_j$ gives rank $r_+$. A parameter variation belongs to the substitution tangent exactly when its column lies in the image. Every first-order generator change with positive images preserves the full cutoff. Checking on $f_j$ suffices by the product rule, including for redundant generators. Thus the jump $r_+-r$ measures the generic number of parameter directions transverse to the orbit. Characteristic zero and generic rank justify the interpretation on a dense open of the family as in [the differential test in Section 2](../manuscript/sections/02-modality.tex). Extending scalars to $\mathbb C(u,v)$ leaves these ranks unchanged.

### Independent implementations and replay

In [the Macaulay2 program](<witnesses.m2>) the active variables alone are truncated. The ordered monomial columns use every degree from zero through $e$. The relation matrix uses all multipliers of degrees zero through $e-2$ since every relation has order at least two. Restricting to words below degree $j$ gives the dimension modulo the $j$th power by subtracting the rank from the number of those words. Successive differences therefore compute actual powers even with nonhomogeneous relations. The projection uses the full annihilator of the relation columns, with annihilation and complementary rank asserted. Stacking the derivative blocks vertically forces the same substitution in all equations. The last two columns are distinct field-parameter derivatives, computed before passing to the fraction field.

The signed monomial encodings in [the word calculation](<word_check.py>) agree with the generators in the Macaulay2 input, including the expanded products and the different iteration orders at the end. The largest combined degree of a relation term and a multiplier in the replay was $22<32$, so there is no carry between variable exponents. Elimination uses unbounded exponent pairs for the two field parameters. Each pivot step multiplies by a nonzero polynomial and subtracts a multiple of the existing row. Removing common integer and monomial factors is valid in the fraction field. The insertion order of the variable words is by increasing degree, and elimination takes the earliest remaining slot. Hence nonpivot counts by degree agree with the successive prefix quotients. Using just the nonpivot positive words for substitutions is sufficient because an ideal element times any derivative vanishes in $B$. The calculation first includes a separate copy of $I$ in every equation, then measures the two rank increments over their direct sum.

A read-only replay gave all forty named tuples with the saved Hilbert functions and the same $r,r_+$. The two size fields are $\binom{n+e}n$ and $a\binom{n+e-2}n$ on each row. There are three jumps of zero, seven of one and thirty of two. Comparing to the threshold program, the jumps of one all occur on modality-one functions. The thirty jumps of two consist of twenty-seven rows labeled at least two and three labeled exactly two. The zero jumps are B1 finite, B5-6 and N5a-$(4,1)$. The latter two Hilbert functions have modality one on other families.

## Hand checks of ranks and specializations

### Endpoint controls N5a

For the first obstruction in [Section 11.1](../manuscript/sections/11-narrow-two.tex) the sampled pair on $y,z$ is
$$
 C=\begin{pmatrix}u&0\\0&1\end{pmatrix},\qquad
 T=\begin{pmatrix}v&1\\1&m\end{pmatrix}.
$$
For $(k,s)=(4,1)$ we have $\rho=3,t=2$. A change has pure scale $a$ on $x$ and triangular matrix $\left(\begin{smallmatrix}b&0\\h&f\end{smallmatrix}\right)$ on $y,z$. The pure correction to $y$ starts in order three, with coefficient $D_3$. Comparing the off-diagonal of $C$, the lower diagonals, and the off-diagonal of $T$ gives
$$
 h=0,\qquad f^2=a^3 b,\qquad bf=a^5,\qquad f^2m=a^5m.
$$
The two varying coefficients satisfy
$$
 u'=(b^2u+2b D_3)/(a^3 b),\qquad v'=b^2v/a^5 .
$$
For $m=0$ the connected scalings are $a=q^3,b=q^7,f=q^8$. They give $v'=q^{-1}v$ while $D_3$ independently moves $u$. Diagonal scaling and the correction $y\mapsto by+D_3x^3$ realize these changes. The generic jump must be zero. For $m=1$ one has $q^{16}=q^{15}$, so the scaling disappears and only the correction remains. The generic jump becomes one.

To check the raw ranks, count the independent infinitesimal constraints on a substitution fixing the two parameters. Three tangent coefficients vanish by the intrinsic radical and repeated line. In $xz$ the higher correction in $z$ has five constrained coefficients since multiplication by $x$ from degree two on has rank five. In $y$ the pure quadratic coefficient vanishes. There is one constraint on $h$, two on the scales from $C_{22},T_{12}$, one further scale constraint from a fixed generic $v$, and one determining $D_3$. These sum to $14$. For $m=1$ the extra scale constraint from $T_{22}$ already follows when $v$ is fixed. This gives $14\to14$ and $14\to15$ as recorded.

For $(3,1),(4,2)$ write $r_0=\rho=t=2,3$, respectively. Now $m=0$ and the lower diagonal comparison in $T$ forces $D_{r_0}=0$ via the term $a^{r_0}D_{r_0}C'$. The two scale equations leave $b=f=a^{r_0}$ at the identity. Both $u,v$ are fixed to first order. Counting the restrictions gives
$$
 3+(3r_0-3)+(r_0-2)+1+2+1=4r_0+2.
$$
The terms correspond to the tangent shape, $xz$ beyond its quadratic terms, the pure correction below $r_0$, $h$, the scales, and the correction at $r_0$. Thus the two ranks are $10\to12$ and $14\to16$. The interior N5b is $(k,s)=(5,3)$ in the second obstruction with $r=3$. Its fixed next pure coefficient forces the remaining continuous scale to be one, and the two tested parameters are $\lambda,d$.

### Binary controls B1 and B5

For B1 put $y^2=u x^2y+v x^q$ and $x^3y=0$, with $(e,q)=(7,5),(5,4)$. Write generator changes as $F+Gy,D+Ly$ with $F,D$ of positive order. The first equation tested, $x^3y=0$, has variation $x^3D+3v x^{q+2}G$. For the square equation the mixed coefficient modulo $x^3$ is $2D+u x^2 L-2u xF$ and the pure part is
$$
 -u x^2D+2v x^qL-qv x^{q-1}F-2uv x^{q+1}G .
$$
At $(7,5)$ the first relation gives four conditions. The mixed part adds $L_0=2F_1$, and the pure orders five through seven add three independent conditions. Independent diagonal weights on $u,v$ give $8\to8$. At $(5,4)$ the first relation gives two conditions. The mixed part again adds $L_0=2F_1$ and only the pure order five adds a new condition. The pure order four for moving parameters gives the proportionality of the weight changes on $u,v$, giving $4\to5$.

For B5 use weights $1,2$ on $x,y$ and write
$$
 f=y^4-Ax^2y^3+Bx^4y^2-Cx^6y,\quad
 A=1+u+v,\quad B=u+v+uv,\quad C=uv .
$$
The relation has weight eight. Monic reduction leaves words with at most three $y$ factors. At weight seven the substitution image has dimension one from $xf_y$. At weight eight, in the ordered words $x^2y^3,x^4y^2,x^6y,x^8$ through cutoff, the image is spanned by
$$
 (A,-2B,3C,0),\qquad (4,-3A,2B,-C).
$$
These are $yf_y,x^2f_y$ and the Euler relation accounts for $xf_x$. The first two entries give generic rank two. The two parameter derivatives together with the first vector span the first three coordinates generically by the determinant up to sign $(u-v)(1-u)(1-v)$. The last coordinate in the second vector is nonzero. Hence the jumps at $e=6,7,8$ are $0,1,2$.

At weight nine one has the two preceding vectors times $x$ together with $yf_x$, whose first three entries after reduction are $(-2A^2+4B,2AB-6C,-2AC)$. At $u=2,v=3$ the determinant on three entries has absolute value $160$. Thus the image fills the available one, two or three slots. At weights ten and eleven the previous columns multiplied by powers of $x$ already fill the available slots. This gives the raw ranks $4,6,9$ and the augmented ranks $4,7,11$.

### Examples from the other branches

* In H45 the positive multiples of the $w$ derivative supply $x_iw$ and $x_ix_jw$ for nine mixed directions. The remaining pure ternary cubics are the nine linear multiples of the partials of $F=x^3+y^3+z^3-u xyz$. At $u=0$ they are independent and miss $xyz$. Euler's formula already includes $F$, so the amplitude contributes no new direction while $u$ contributes one. This gives $18\to19$.
* For T23 the same split with a binary quartic supplies nine mixed directions and four independent binary quartic directions. Projective changes fixing three distinct roots cannot move the fourth infinitesimally, giving $13\to14$. In T44 the associated binary quartic up to sign is $v(x^4+xy^3+u x^2y^2)$. The coefficient $x^2y^2$ is outside the linear substitution span for generic $u$, as comparison at $x^4,y^4,x^3y,xy^3$ forces the four linear coefficients to vanish. In T61 the two terminal corrections on $yz,y^2-z^2$ give a projective parameter, with common scaling accounting for the amplitude.
* For T70 the two binary cubics are $x^3+u xy^2,y^3+x^2y$. A linear change with infinitesimal off-diagonals $b,c$ gives the conditions $(3-u)b+2u c=2b+(3-u)c=0$ in the two opposite slots. The determinant is generically nonzero. The diagonal entries must agree, fixing $u$, and the marked projective cubic class then fixes $v$. In T73a, fixing $A=1,C=0$ in [the ternary comparison in Section 9.8](../manuscript/sections/09-ternary-tail.tex) forces $b-2a=p=0$. T73b uses its full two-parameter table. In T72 the scalar plane action has zero residual weight at $k=3,e=5$. In T74 insert $B=I$, $A_{11}=0,A_{12}=u,A_{22}=v$ into the table of Section 9.9. The off-diagonal change is $pu$, and the $11$ condition gives $2p(1+u^2)=0$. Generically only the null scaling remains. T71 fixes $\lambda=0,\delta=1$, forcing $P_5=F_0=0$ in Section 9.6. These give two directions in each case.
* In [Section 9.5](../manuscript/sections/09-ternary-tail.tex) P4 fixes $\delta=d=1$ and consequently the two effective scales. P5–P7 fix $\delta=\nu=1$. For $k>5$ only discrete scalings remain. For $k=5$ the surviving connected scaling has $b=a^2,f=a^3$, trivial on $d,l$. Each jump is two.
* In [Section 6](../manuscript/sections/06-binary-two-cubic.tex) the interior I5 slice fixes the first positive coefficient of the ratio to one, forcing $F_0=0$. The remaining I5 rows use the resonances and exceptional orders of Section 6.6, including the $A=0$ choice at $(6,3)$. In [Section 7](../manuscript/sections/07-binary-three-cubic.tex) both II2 controls fix the indicated quadratic coefficient of $h$. At the tested indices in II4A–E the surviving weights are proportional and one corresponding nonzero entry is fixed. The same is true in II5 at $(b,s)=(3,0)$ with $d=x^4$. Thus both free directions survive in these samples.

The generic checks agree with the proof distinctions. In particular the two zero jumps on positive-modality functions provide explicit examples of why a selected family need not attain the maximum over all strata.
