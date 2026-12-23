# Finite disk covers of translated polytopes

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

## Persistence below a transcendental radius

Let $P_1,\ldots,P_k\subset\mathbb R^m$ be nonempty convex hulls of finite sets of points with real algebraic coordinates. Each $P_i$ may have any dimension, including zero. For each $i$ fix a finite family $\mathcal F_i$ of nonempty finite sets of centers with real algebraic coordinates. Write

$$
C_i(r)=\bigcup_{F\in\mathcal F_i}\ \bigcap_{c\in F}\overline B(c,r).
$$

**Theorem.** Suppose $R>0$ is transcendental and $p+P_i\subseteq C_i(R)$ for every $i$, with one common translate $p$. There is a $\mathbb Q$-derivation $D$ of $\mathbb R$ with $D(R)=1$. For any such $D$ and all sufficiently small $t>0$,

$$
  p-tD(p)+P_i\subseteq C_i(R-t/2) \qquad\text{for every }i,
$$

where $D$ acts on vectors coordinatewise. The same center families therefore cover all the polytopes at a smaller radius after moving their common translate.

**Derivation.** Extend $\{R\}$ to a transcendence basis $B$ of $\mathbb R$ over $\mathbb Q$. On $K=\mathbb Q(B)$, take the formal partial derivative with respect to $R$. Algebraic independence makes this well-defined on polynomials in finitely many members of $B$, and the quotient rule extends it to their rational functions. To extend a derivation $D_E$ from an intermediate field $E$ to $E(\alpha)$ for an algebraic element $\alpha$, let $f\in E[X]$ be its minimal polynomial. Write $D_E^{\mathrm{coeff}}g$ for the result of applying $D_E$ to the coefficients of a polynomial $g$. The required value of $D(\alpha)$ is

$$
 h=-\frac{(D_E^{\mathrm{coeff}}f)(\alpha)}{f'(\alpha)}.
$$

The denominator is nonzero by separability in characteristic zero. The map $g\mapsto (D_E^{\mathrm{coeff}}g)(\alpha)+g'(\alpha)h$ obeys the product rule with respect to evaluation at $\alpha$. It sends $f$ and its multiples to zero, so it descends to a derivation on $E[X]/(f)\cong E(\alpha)$. This proves existence and uniqueness for a simple algebraic extension. Successive extensions to finitely generated subextensions agree on overlaps, since differentiating the minimal polynomial over $K$ forces the value on each element. Their union gives $D$ on $\mathbb R$. The same formula over $\mathbb Q$ shows that $D$ vanishes on every real algebraic number.

**Cover proof.** Suppose the stated cover fails for arbitrarily small $t>0$. Because there are finitely many polytopes, there is a fixed one, say $P_i=\operatorname{conv}\{a_1,\ldots,a_N\}$, and a sequence $t_j\to0$ with $0<t_j<2R$ and missing points

$$
  q_j=p-t_jD(p)+\sum_{\ell=1}^N y_{j\ell}a_\ell,
  \qquad q_j\notin C_i(R-t_j/2),
$$

where each $y_j$ lies in the standard simplex $\Delta=\{y\in[0,1]^N\mid \sum_\ell y_\ell=1\}$. After a subsequence, $y_j\to y\in\Delta$. Put $x=p+\sum_\ell y_\ell a_\ell$. The corrected parameters $y_j+t_jD(y)$ still lie in the simplex for large $j$. Their coefficients sum to one because $\sum_\ell D(y_\ell)=D(1)=0$. At a zero coordinate of $y$, the correction is zero. At every positive coordinate of $y$, convergence keeps the coordinate positive after the correction.

By the cover at $R$, each corrected point

$$
  x_j=p+\sum_{\ell=1}^N\bigl(y_{j\ell}+t_jD(y_\ell)\bigr)a_\ell
$$

lies in the intersection for some $F\in\mathcal F_i$. Choose a further subsequence with the same $F$ for every $j$. Algebraicity of the vertices gives the exact identity $x_j=q_j+t_jD(x)$. Since both point sequences converge to $x$, every $c\in F$ satisfies $\|x-c\|\le R$. If this inequality is strict, $\|q_j-c\|<R-t_j/2$ eventually. At a center with $\|x-c\|=R$, apply $D$ to the identity $\|x-c\|^2=R^2$. The center is algebraic, so

$$
  2(x-c)\cdot D(x)=2R.
$$

Consequently

$$
\begin{aligned}
 \|q_j-c\|^2
 &=\|x_j-c\|^2-2t_j(x_j-c)\cdot D(x)+t_j^2\|D(x)\|^2\\
 &\le R^2-(2R+o(1))t_j
 < (R-t_j/2)^2
\end{aligned}
$$

for all sufficiently large $j$. The last inequality uses $R>0$ and $(R-t_j/2)^2=R^2-Rt_j+t_j^2/4$. There are finitely many centers in $F$, so eventually $q_j$ lies in their common intersection at radius $R-t_j/2$, contradicting the choice of $q_j$.

## Application to translation words on three faces

Fix a positive order $n$. Suppose that at $R=\operatorname{criticalRadius}(n)$ the following data exist. Take a base point $p$ and vectors $v,w,d\in\mathbb C$, with $d=av+bw$ for $a,b\in[0,1]$, such that $kd\notin\mathbb Zv+\mathbb Zw$ for every positive integer $k$. For the starting face spanned by each pair of vectors from $p$, assume that a finite family of words covers the face. Each word in that family acts globally as translation by the third vector, and each point of the face has a word in the family valid there at radius $R$. These are the three starting faces in the definition of `WordCube`, with the individual word for each face replaced by a finite cover. [WordCube definition](../../TDCSG/Family/WordCube.lean)

Every global letter is a rotation with a root of unity for its linear coefficient and an algebraic center. Every global prefix thus has the form $z\mapsto\lambda z+b$ with algebraic coefficients and $|\lambda|=1$. Validity of a word at a seed requires that each prefix take the seed into the disk for the next letter. The inverse images of those disks are disks of radius $r$ with algebraic centers, since the inverse image of the center $c$ is $(c-b)/\lambda$. A nonempty word therefore gives exactly one intersection of the kind used in the theorem. If a cover contains the empty word, its translation is zero and the empty word serves that entire face at every radius. Such a face can be omitted from the persistence argument. Each displacement is algebraic because it is the value at zero of a global word translating by that displacement. The three faces are translates by $p$ of convex hulls with algebraic vertices, and all word families have fixed supports. [Finite supports in Lean](../../TDCSG/CriticalRadius/IntervalOrbit.lean)

Pointwise choice of words gives the same orbit argument as a `WordCube`. At each point of a starting face, a valid word maps it to its translate on the opposite face. Membership in a given orbit is equivalent at these two points because the word is a permutation. The equivalence holds pointwise even when the chosen word varies over the face.

For completeness, write $H=\mathbb Zv+\mathbb Zw$ and $T(x,y,z)=p+xv+yw+zd$ on $[0,1]^3$. If the orbit of $p$ were finite, the parameters whose points belong to that orbit and to a fixed coset $p+kd+H$ would form a compact set. Indeed, the intersection of the orbit and the coset is finite, and $T$ is continuous. Whenever this parameter set is nonempty, choose a triple minimizing $z$. If $z>0$, first replace any horizontal coefficient of $1$ by $0$ using the appropriate opposite-face orbit equivalence. The point stays in the same coset since it changes by $-v$ or $-w$. After both horizontal coefficients are below $1$, a sufficiently small $u>0$ gives parameters $(x+ua,y+ub,z-u)$ in the cube for the same point, using $d=av+bw$. This contradicts minimality. Thus each coset reached within the cube has an orbit point on the base face $z=0$. The orbit starts at $T(0,0,0)$ in $p+H$. The covered translation by $d$ sends a base-face point of the orbit in $p+kd+H$ to a point of the orbit in the cube in $p+(k+1)d+H$. These cosets are all distinct by the condition on positive multiples of $d$. The orbit is therefore infinite. This argument includes collinear and zero side vectors. [Single-word orbit proof in Lean](../../TDCSG/Family/WordCubeOrbit.lean)

The hypothesized cover thus gives an infinite group at $R$, so $R\ge1$ by finiteness below radius $1$. If $R$ were transcendental, the persistence theorem would move the common seed and retain the same face covers at $R-t/2<R$. The three displacements and the relation between them are fixed. The orbit argument would give an infinite group below the critical radius, a contradiction. Hence an attained three-face cover of this form forces $\operatorname{criticalRadius}(n)$ to be algebraic. [Critical-radius bounds](../../TDCSG/CriticalRadius/Basic.lean)

## Results formalized in Lean

The parallelogram case of the persistence theorem is formalized as
`eventually_cubeFace_cover`. It covers degenerate faces as well. The
formal proof constructs the derivation using dual numbers and applies the
contact calculation to the finite disk tests of each word.
`SplitCube.eventually_descent` moves all three faces by the same vector
with the same word bound. `SplitCube.isAlgebraic_criticalRadius` concludes
algebraicity from a split cube at the critical radius.
[Derivation](../../TDCSG/Family/RealDerivation.lean) ·
[Face descent and algebraicity](../../TDCSG/Family/FaceDescent.lean)

`SplitCube.infinite_orbit_at` gives an infinite orbit for every point
parametrized by the coefficient cube. The singleton covers of a
`WordCube` give a `SplitCube`. Split chords also give split cubes of at
least half their width, with the word bound increased to one when
necessary. Conversely, a split cube with collinear sides gives a split
chord of at least half its width with the same word bound. Orders $5$,
$8$, $10$, and $12$ have positive-width split cubes at their critical
radii with at most four words on each face.
[Definitions and singleton covers](../../TDCSG/Family/SplitCube.lean) ·
[Orbit argument](../../TDCSG/Family/SplitCubeOrbit.lean) ·
[Chord comparison and examples](../../TDCSG/Family/SplitCubeChord.lean)

When some radius gives an infinite group, every supercritical radius has a
positive-width split cube with one word per face. If for every radius
above the critical radius there is a split cube with one common word
bound $M$ and width at least one common $\varepsilon>0$, then
`hasSplitCube_criticalRadius_of_forall_gt` preserves both bounds at the
critical radius. The algebraicity criterion follows. At a transcendental
critical radius, for every fixed $M>0$ and $\varepsilon>0$ there is an
$s>R$ such that all radii $r\le s$ exclude split cubes of width at
least $\varepsilon$ with at most $M$ words per face.
[Bounded-cover limit](../../TDCSG/Family/SplitCubeLimit.lean) ·
[Supercritical criterion](../../TDCSG/Family/SplitCubeThreshold.lean)

If the positive width bound $\varepsilon$ is uniform and the word count
may depend on the radius, a segment of infinite orbits of length at least
$\varepsilon/2$ still exists at the critical radius. The longer base edge
has that length bound, and a limit of those edges retains infinite orbits
at all its points.
[Split cube segment](../../TDCSG/Family/SplitCubeSegment.lean) ·
[Segment compactness](../../TDCSG/CriticalRadius/SegmentAttainment.lean)

A grid gives an explicit word bound when the word count may vary with the
radius. Subdividing each face's parameter square into $k\times k$ cells
and choosing a word at each cell center at radius $s$ gives a cover at
radius $r$ whenever $s+1\le k(r-s)$. If cubes of width at least
$\varepsilon$ exist with finite covers at all radii above $R$, then for
every $r>R$ there is such a cube with at most
$\bigl(\lfloor(R+1)/(r-R)\rfloor_{+}+1\bigr)^2$ words per face.
Here $\lfloor\cdot\rfloor_{+}$ is the natural-number floor.
[Mesh bound](../../TDCSG/Family/SplitCubeMesh.lean)

An orbit closure with nonempty interior at a radius $R$ gives a common
positive width for split cubes at every $r>R$, with a word count that can
depend on $r$. A fixed rotation factor gives reachable frames dense in a
ball. Conjugating short shifts by these frames and taking a finite cover
of the ball supplies the moves. Repetition gives a cube with width at
least one tenth the radius of the ball. At a transcendental critical
radius with such an orbit closure, every fixed word bound fails
sufficiently close to the threshold for cubes of that width. The
interior criterion applies to dense-coset walks, including the close-pair
certificate giving positive-width split cubes at every radius above
$1.623576492$ for order seven.
[Scaling in a common ball](../../TDCSG/Family/SplitCubeScale.lean) ·
[Orbit closure with interior](../../TDCSG/Family/OrbitBall.lean) ·
[Dense-coset and order-seven applications](../../TDCSG/Family/OrbitBallExamples.lean)

## Derivation by formal smoothness

The Lean construction of $D$ starts with
`Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable` over
$\mathbb Q(R)$. It composes with formal smoothness of the localization
$\mathbb Q[X]\to\mathbb Q(R)$, where $X$ maps to $R$. Sending $X$ to
$R+\epsilon$ gives the dual numbers $\mathbb R[\epsilon]/(\epsilon^2)$
their $\mathbb Q[X]$-algebra structure. Formal smoothness lifts the identity
on $\mathbb R$ through reduction modulo $\epsilon$. The $\epsilon$
coefficient of the lift is a derivation and sends $R$ to $1$.
[Lean construction](../../TDCSG/Family/RealDerivation.lean)

## Positive returns on compact polytopes (paper proof)

Let $P$ be a nonempty finite union of compact planar polytopes given by
inequalities $a\cdot x\le b$ with real algebraic normals $a$ and arbitrary
real intercepts $b$. At the critical radius $R$, suppose every point of
$P$ has a valid word from a finite family of global translations taking it
back into $P$, and one real-valued additive height is strictly increased
by every displacement. This implies algebraicity of $R$ even when
returns land on the boundary. The maximum-height argument already gives an
infinite orbit at $R$, so $R>0$.
[Positive return criterion](positive-returns.md)

If $R$ is transcendental, choose $D$ as above and replace each intercept
$b$ by $b-tD(b)$ to obtain $P(t)$, starting with the nonempty pieces of
$P$. A point $x$ of an original piece gives $x-tD(x)$ in its moved piece
for all sufficiently small $t>0$. Tight inequalities remain equalities
since $D(a)=0$, and slack inequalities remain strict. The moved pieces
are uniformly bounded as $t\to0$. An
unbounded sequence in one moved piece would, after passing to a
subsequence and normalizing, give a unit direction $e$ with
$a\cdot e\le 0$ for each normal of that piece. It would give an unbounded
ray in the original nonempty piece.

Suppose returns fail at radius $R-t_j/2$ at points $q_j\in P(t_j)$ with
$t_j\to0^+$. Pass to a subsequence in one moved piece with $q_j\to x$.
The point $x$ lies in the original piece. Then
$q_j+t_jD(x)$ is in the original piece for large $j$. At every tight
inequality at $x$, membership transfers exactly because
$a\cdot D(x)=D(b)$, and slack inequalities hold by convergence. Choose
a further subsequence using one return word, of algebraic displacement
$d$, and one target piece for the corrected returns. The disk calculation
above transfers the validity of that word to $q_j$ at radius $R-t_j/2$.
The corrected returns converge to $x+d$ in the target piece, and
$D(x+d)=D(x)$. Thus the same exact transfer at tight inequalities and
convergence at slack inequalities put $q_j+d$ in the moved target piece.
This contradicts failure of the return.

The positive returns therefore persist on the nonempty $P(t)$ at
$R-t/2$ for all sufficiently small $t>0$. Maximizing height in the
intersection of a hypothetical finite orbit with $P(t)$ contradicts the
existence of another positive return. The resulting infinite orbit
contradicts criticality.
