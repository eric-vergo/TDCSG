# Scalar substitutions for disk switches

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For centers $-1,1$ and common order $n$, write $F_n$ for the first
infinite-orbit radius. The [lower](../../TDCSG/CriticalRadius/SevenFrontier.lean)
and [upper](../../TDCSG/Physics/Seven.lean) certificates give
$1.621<F_7\le1.623576155885$. The exact value and its algebraicity
remain open. We give a complete arithmetic test for a scalar replacement
at prime powers, a legal sevenfold example, and two geometric obstructions
to using it at the threshold.

## Displacements and labels

Put $\zeta=\exp(2\pi i/n)$. An [actual switch](../../TDCSG/CriticalRadius/SwitchWalk.lean)
has pulled-back centers $a_i$ in one disk $\overline B(p,r)$ and disk
labels $c_i=2s_i-1$, $s_i\in\{0,1\}$, satisfying
$$
 \zeta^{-j_i}(a_{i+1}-a_i)=c_{i+1}-c_i.
$$
Thus the displacement divided by two is $(s_{i+1}-s_i)\zeta^{j_i}$.
A repeated label gives a stationary step. Odd and even below count only
changes of label. Conversely, for an infinite-range sequence satisfying
these equations the physical orbit from $c_0+p-a_0$ is infinite. This
is the reverse direction of `infinite_GG_iff_exists_infinite_switch_walk`.

**Exact endpoint test (Lean).** Let $n=p_0^{k+1}$ for a prime $p_0$.
A block from $s$ to $t$ with normalized displacement $z$ has a replacement
from $u$ to $v$ with displacement $P(\zeta)z$, $P\in\mathbb Z[X]$, iff
$$
 P(1)(t-s)\equiv v-u\pmod {p_0}.
$$
This asserts existence with unrestricted intermediate positions.
[Block.of_walk, block_iff and Block.replace_iff](../../TDCSG/CriticalRadius/SwitchSubstitution.lean)
prove it. Lift each step to its signed monomial. Coefficient sums telescope.
All lifts of one value differ by multiples of $\Phi_n$, and
$\Phi_n(1)=p_0$. Given the congruence, subtract an integer multiple of
$\Phi_n$ so the lift $Q$ has sum $v-u$. Realize $Q(X)-Q(1)$ by concatenating
pairs for $\pm(X^j-1)$ at label $u$, then take the index-zero step to $v$.
Every pair and the final step satisfy the switch equation. A particular
radius requires additional checks.

For a nonzero residue and one odd source the residue is a sign. For a
fixed initial label it must be $+1$. A zero residue can send an odd
block to an even one. Rotation and complex conjugation preserve evaluation
at one, using $X^{n-1}$ for the inverse. Extra finite control states do
not help if even one odd displacement must scale exactly without an offset.

## A paired replacement at seven

Write $\theta=\zeta+\zeta^{-1}$. The reciprocal of the unit suggested by
the [origin observations](../computations/rank-conjecture.md) satisfies
$$
 c=\theta/(1+\theta)^3=2\theta^2-3=1+2\zeta^2+2\zeta^5,
 \qquad 0.109<c<0.11.
$$
The cubic $\theta^3+\theta^2-2\theta-1=0$ gives the second expression.
The powers of five modulo seven cycle through $1,5,4,6,2,3$.
[The sevenfold theorems](../../TDCSG/CriticalRadius/SwitchSubstitutionSeven.lean)
therefore allow $c^m$ on an odd block precisely for $m=0\bmod 6$
with the same endpoints, or $m=3\bmod 6$ with reversed endpoints.
Every power works arithmetically on an even block.

For a legal example take pair $A_i=(i,i+1)$ modulo seven, starting on
the left. Replace $A_i$ in chronological order by
$$
 A_i A_{i+5} A_{i+2} A_{i+5} A_{i+2}.
$$
The first pair is unchanged, so iterating from $A_0$ gives nested prefixes.
In the switch coordinates its normalized increment is $\zeta^i(1-\zeta)$.
In [folded coordinates](../../TDCSG/CriticalRadius/FoldedWalk.lean) a step
is $y\mapsto\zeta^j-y$, so the same pair translates by $\zeta^i d$
with $d=\zeta-1$. Both conventions scale by $c$.

**Finite radius test (Lean).** For any list of rotations with multiplier
$C=\sum_j\zeta^{i_j}$, $0<|C|<1$, let $H$ be the largest modulus of a
proper prefix sum of those rotations, including the empty prefix. Suppose
every rotation of a nonzero displacement $d$ can be replayed from any
$y$ in the folded disk of radius $R+|y|$, $R\ge0$. The base pair works
with $R=\max(1,|d|)$. At level $m+1$ a copy of level $m$ starts at
additional offset at most $H|C|^m|d|$. Summing proves a physical budget
$$
 r_*=2\left(R+\frac{H|d|}{1-|C|}\right).
$$
[Copies.expand and Copies.infinite_orbit](../../TDCSG/CriticalRadius/SwitchSubstitutionCopies.lean)
check all visits, listing rotations in **reverse** order to append the
last copy inductively. From zero the folded endpoints $C^m d$ have
strictly decreasing norms. Their physical images belong to a finite
symmetrization of the orbit from $-1$, forcing that orbit infinite.
For our five copies `witness_seven` proves $F_7\le r_*$ and algebraicity
of $r_*$. The numerical budget is about $4.43143$. It is deliberately
loose. Even the best recentering of this rule fails near $F_7$.

## Which directions can survive at block boundaries?

**Local restriction (Lean).** Fix label $d_0=\pm1$, point $q$ in the
pulled-back plane and tolerance $\varepsilon$. If
$r+\varepsilon<|1-\zeta^3|$, at most three indices occur on switches
incident to label $d_0$ within $\varepsilon$ of $q$. In either orientation
the opposite endpoint is within $\varepsilon$ of $q-2d_0\zeta^j$.
Indices differing by three would put the corresponding two model points
at distance $2|1-\zeta^3|>2(r+\varepsilon)$. The index set and its
translate by three are disjoint in seven elements.
At $r\le1.6236$ take $\varepsilon=1/4$. Every infinite-range alternating
walk uses [all seven directions](../../TDCSG/CriticalRadius/SevenDirectionSearch.lean).
Thus at least four occur but never meet that label near $q$.
See [near_boundary and remote_seven](../../TDCSG/CriticalRadius/SwitchSubstitutionBoundary.lean).

**Application (written).** Take a finite alphabet of even blocks that
start and end at the same label $d_0$ and each contain at least one
genuine switch. Delete stationary steps inside the blocks. Suppose the
fixed word gives an infinite-range walk in the disk, and the growing
substitution multiplies each block displacement by the same scalar
$C$ with $0<|C|<1$. Since the word is fixed, the positions immediately
before and after each level-$m$ block are the images of the original
block boundaries under $a\mapsto a_0+C^m(a-a_0)$. All these offsets
lie within $2r|C|^m$ of $q=a_0$. At sufficiently large $m$ the first
and last switches of **all** level-$m$ blocks therefore lie in the
same set of at most three directions from `near_boundary`.

For a letter occurring in the fixed word, the first and last letters
of its level-$m$ block are the $m$th iterates of the first-letter and
last-letter maps, respectively. Each cycle member recurs at arbitrarily
large $m$. Thus the first switches of letters on first-letter cycles
and the last switches of letters on last-letter cycles occupy at most
three indices **in total**. If this union covers all used directions,
`remote_seven` precludes an infinite-range example at $r\le1.6236$.
For the five-copy rule the first-letter map is the identity, its first
switch in $A_i$ has index $i$, and all seven letters occur by level
three. Primitivity alone does not give first- or last-letter coverage.
For the primitive rule $A\mapsto ABA$ and $B\mapsto AAA$, both boundary
maps send every letter to $A$ and $B$ can occur only in interiors.

At $r\le1.6236$ the at least four directions from `remote_seven` must
occur strictly inside these sufficiently high blocks. Each 45-switch
segment that is injective in the pair (pulled-back center, disk label)
must contain all seven directions by
[`exists_direction_in_first_fortyFive_switches`](../../TDCSG/CriticalRadius/SevenDirectionSearch.lean).
The 45-switch test uses injectivity for that length bound.

## Why the same endpoints escape finitely many tubes

**Finite strip bound (Lean).** For $4\le a$, $4a\le b$, $B\ge0$ and
$8B<a^N$, color $(a^i,b^i)$ for $N\le i\le N+2M$ with $M$ colors.
For each color choose a normal $(u,v)$ with $|u|=1$ or $|v|=1$.
Some same-color difference has absolute projection greater than $B$.
Indeed one color has three indices $i<j<k$. The determinant of the two
differences from $i$ is at least
$(9/16-1/4)a^j b^k$, since $4a^k b^j\le a^j b^k$.
If both projections are at most $B$ in absolute value, eliminating one
coordinate bounds the determinant by $2B b^k$. This gives
$a^j\le8B$, a contradiction. See
[triple_width and escape_strips](../../TDCSG/CriticalRadius/SwitchSubstitutionTubes.lean).

**Transfer (written).** For any nonzero initial switch block displacement
$D\in\mathbb Q(\zeta)$ the nested endpoints relative to their common
origin are $c^m D$. Apply the two embeddings $\sigma_j(\zeta)=\zeta^j$,
$j=2,3$, divide each image by $\sigma_j(D)$ and take real parts.
Their values on $c$ are $3-2\theta-2\theta^2$ and $1+2\theta$, respectively.
The [cosine bounds](../../TDCSG/CriticalRadius/SevenUpper.lean) give
$2.60<|\sigma_2(c)|<2.61$ and $3.49<\sigma_3(c)<3.50$.
Taking every sixth endpoint gives $a=\sigma_2(c)^6$ and $b=\sigma_3(c)^6$
with $a\ge4$ and $b\ge4a$. In the six doubled coefficient coordinates
of [PlanarRankSeven](../../TDCSG/CriticalRadius/PlanarRankSeven.lean),
define $L_j(b)=\operatorname{Re}(2\sum_{k=0}^5 b_k\zeta^{jk}/\sigma_j(D))$.
Here $D$ is the physical pulled-back displacement, so
$L=(L_2,L_3)$ sends the sampled vertices exactly to $(a^i,b^i)$.
Take a same-color difference $z$ in these coordinates and a chart
$(k,u)$, where the residual is $w=z-z_k u$. Choose a normal $\nu$
to $Lu$ with $\|\nu\|_\infty=1$, even when $Lu=0$. Then
$$
 |\nu\cdot Lz|=|\nu\cdot Lw|
 \le 2\|L\|_{\infty\to\infty}\|w\|_\infty .
$$
Thus the same uniform projected diameter bound applies even as the
colors and chart directions change. The finite strip bound excludes
such covers on all long prefixes containing these endpoints. It applies
to exact codings that retain them. Other witnesses, including paths
obtained by erasing loops, remain eligible for the
[finite tube criterion](critical-planar-rank.md).

## Algebraicity of the exact witness radius (written)

Let a substitution grow from its initial letter and multiply
displacements by a positive scalar $0<C<1$. For each occurrence
$\tau(A)=uBv$, give the reversed edge $B\to A$ the digit equal to the
displacement of $u$. A finite path of length $m$ ending at the initial
letter encodes the prefix position of an occurrence in its level-$m$
block. The digits of the path have weights $1,C,\ldots,C^{m-1}$.
Include each internal visit as an offset at the starting vertex.
Restrict to letters occurring in the fixed word. Each of these
letters occurs in a finite iterate of the initial letter, so a path
can always continue to that letter. There it can repeat the edge for
its first occurrence, with digit zero. Conversely truncating an
infinite address at depth $m$ and completing it to the initial
letter changes the discounted sum by $O(C^m)$. This proves equality
of the prefix closure and the infinite-address set.

For each linear support functional choose a maximizing edge at
each vertex in the discounted value equation. Iteration and the
vanishing tail show that this stationary policy, which chooses the
same edge on every visit to a vertex, attains the optimum. There
are finitely many policies, starting vertices and offsets. Their
eventually periodic discounted sums lie in the input field.
Their convex hull equals the prefix convex hull by support functions.

The minimum disk depends only on that hull. Use an input field closed
under complex conjugation. The positive-radius disk has antipodal
or three noncollinear contacts by the
[minimum-disk theorem](../../TDCSG/CriticalRadius/AlgebraicContacts.lean).
For a diameter with contacts $a,b$, its squared radius is $(a-b)(\bar a-\bar b)/4$.
For three noncollinear contacts $a,b,c$, their center $p$ satisfies
two linear equations in $p,\bar p$ with coefficients in the same
field. For example,
$(b-a)\bar p+(\bar b-\bar a)p=b\bar b-a\bar a$.
The determinant is nonzero by noncollinearity. Hence $(a-p)(\bar a-\bar p)$
belongs to the real subfield. At seven take the input field
$\mathbb Q(\zeta)$ and $C$ in its real cubic subfield. If the
infinite-range coding is legal at $F_7$, the minimum disk has
radius $F_7$ since a smaller disk would replay the same walk from
a possibly different seed. Then $[\mathbb Q(F_7):\mathbb Q]\le6$.
A legal coding at another radius gives an upper bound.

The argument extends to time-$k$ digits given by finite sums of
$P(k)\lambda^k$ with $0<\lambda<1$ and algebraic coefficients and
rates. A stationary policy's tail values have this form by geometric
summation along its eventually periodic path. At a fixed support
functional the gain of each one-edge change has a constant sign
eventually, by ordering rate and polynomial degree. There is a
common cutoff for every policy and every edge, since both sets
are finite. If the gain is strictly positive, change the edge at
that vertex. Telescoping the old values along the new policy shows
weak improvement from every vertex and strict improvement from
the changed vertex at every starting time past the cutoff. A
policy can never recur, so this process terminates. The final
policy attains the optimum for every starting vertex past the
cutoff by telescoping the inequalities against arbitrary paths.
The finite earlier prefix is optimized over finitely many
choices. The direction-dependent cutoff need not be uniform.

Each contact of a positive-radius minimum enclosing disk is the
unique support point in the radial direction of its tangent.
Thus it equals one of these algebraic optimizing addresses even
when the entire hull has infinitely many vertices. The same
contact calculation places the squared radius in the real
coordinate field containing the rates, digits and offsets.

For a primitive substitution with bounded prefixes, let $M$ be
the count matrix and $L$ the row of block displacements.
The level-$k$ displacement rows $LM^k$ are bounded because the
substituted letters occur as subwords of the fixed word. In the
reversed graph the time-$k$ digit is $LM^k$ applied to the
preceding count vector. Every finite path follows a prefix
inside an iterate of its final letter, and the digit sum is
bounded even after a fixed forward shift of the exponents,
by substituting that prefix. Jordan decomposition leaves
decaying modes, constant-amplitude unit-modulus modes and
finite transients. A polynomial in the shift selects each
unit-modulus mode $\lambda$, so its sums on finite paths are
bounded as well.

For one such mode, take the minimum enclosing ball of the
closure of its finite-path sums at each vertex. Across an edge
$e:s\to t$, the set at $s$ contains the isometric image of the
set at $t$ by $z\mapsto d_e+\lambda z$. Strong connectivity
makes the minimum radii equal. Uniqueness of the center then
gives $z_s=d_e+\lambda z_t$. Normalize the root center to zero
using its zero loop when $\lambda\ne1$ or a common translation
when $\lambda=1$. The mode telescopes to a starting offset on
every path ending at the root. After blocking so all active
decaying rates are positive real, the aggregate unit-mode
offset lies in the field generated by the blocked rates and
input coordinates. To see this, use a fixed finite path to the
root and subtract the decaying and finite transient components
from its total sum. Those components are obtained over the
specified field by polynomial projection onto the active
decaying modes and the zero eigenspace. Thus the time-dependent
policy argument applies after adding the offsets and allowing
a finite initial transient. Active contractions without positive
real powers still present a gap.

Related work includes [Feinberg and Shwartz on weighted discounting](https://doi.org/10.1287/moor.19.1.152),
[Vass on convex hulls of iterated function systems](https://arxiv.org/abs/1502.03788)
and [Paquette and Son on substitution sums and coboundaries](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/birkhoff-sum-fluctuations-in-substitution-dynamical-systems/5E7CC70C997F440612FEE79E0A2A5BE1).
The disk application and the proofs above use no external theorem from these papers.

## Reproduction and next test

```sh
lake build TDCSG.CriticalRadius.SwitchSubstitutionSeven TDCSG.CriticalRadius.SwitchSubstitutionBoundary TDCSG.CriticalRadius.SwitchSubstitutionTubes
lake env lean scripts/critical-radius/SwitchSubstitution.lean
```

The [script](../../scripts/critical-radius/SwitchSubstitution.lean) counts signed root
coefficients at levels one and four, checks coverage and a corrupted
rotation, exercises the obstruction and the reversed cube, and rejects a
scalar at order 25. All fifteen axiom checks return only `propext`,
`Classical.choice` and `Quot.sound`. The next search should constrain
both boundary maps before testing legal interiors and require nonzero
nested displacements. For the observed scale, fitting a line to its
nested endpoints would reject a genuine scalar coding.
