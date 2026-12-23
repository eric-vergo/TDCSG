# One deletion and a hidden origin on the logistic rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A missing observation and an arbitrary cyclic shift of the survivors
still allow exponentially many messages. For an open window of $N$ readings,
the largest code has order $d^N/N$ when $N+1$ is prime. The
[Lean bounds](../../TDCSG/Smoothing/RimShift.lean) give an extra factor
$N+1-\varphi(N+1)$ in the denominator for general lengths. A separate
[written argument](#all-open-lengths-written-argument) below gives order
$d^N/N$ for all lengths. The distinction between open and closed records
matters. Requiring the intact record to close legally gives the smaller
[upper order](rim-shift-upper.md) $d^N/N^2$.

## Physical channel and finite bounds in Lean

Use the same [two-sided logistic layer](rim-resolution.md) $K_h$ and
word $W$ as for [one ordered deletion](rim-deletion.md). Unit disks at
zero and one act by $2n$ positive turns each, left then right, $n>0$.
Read each seed at word times $0,\ldots,N-1$. Each candidate can lose a
different reading, including either endpoint. For $m=N-1$ put
$u_i(k)=k+\mathbf 1_{k\ge i}$. Require for all distinct seeds $x,y$,
loss positions $i,j<N$ and offsets $t\ge0$ some $k<m$ with

$$
 |W^{u_i((k+t)\bmod m)}x-W^{u_j(k)}y|>\varepsilon.
$$

One relative offset allows independent choices of origin. The direction
of order is retained. For $N=1$ there is no surviving index and a
singleton is optimal. For $N\ge2$ the additional condition `Closed`
asks that every rotation of the intact record satisfy the transition
rule, equivalently that the last letter can precede the first.
This condition alone says nothing about exact return of the seed.

| Resolution | Width | Tolerance | $q$ | $d$ | $b$ |
|---|---|---|---:|---:|---:|
| Intermediate | $0<h\le1/10000$ | $0.73h\le\varepsilon\le0.76h$ | 8 | 7 | 11 |
| Fine | $0<h\le1/100$ | $134h^2<\varepsilon<h/4$ | 18 | 9 | 17 |

Let $M_N$ denote the open maximum and $C_N$ the closed maximum. In
`RimShift.intermediate_bounds` and `RimShift.fine_bounds` each lower
bound supplies a physical family, and each upper bound holds for every
family. With $P=N+1$ and Euler's totient $\varphi$ these give

$$
 (4(N-1)+b) M_N \le q d^N,\qquad
 P(P-\varphi(P))M_N \ge d^{N-7}\quad(N\ge7),\qquad
 N^3 C_N \ge d^{N-2}\quad(N\ge2).
$$

The last bound is an elementary baseline for closed records. One
bridge closes any length-$N-1$ chain. Given an intact word, listing
a loss, offset, insertion site and symbol covers at most $qN^3$
competitors including itself. A maximal separated subfamily therefore
retains at least a $1/(qN^3)$ fraction. These finite inequalities
already imply rate $\log d$ per word time at each stated tolerance for
both channels. This is distinct from [topological entropy](rim-trace.md).

The key [physical equivalence](../../TDCSG/Smoothing/RimShiftBasic.lean)
is `clash_iff`. Calibration compares any two original times, even across
the hidden cut. Hence a collision is precisely a common rotated survivor
list. The intact maximum is $qd^{N-1}$. By the legal chain bound, adding
even one unrealized chain to the maximum's records would exceed that
count. Thus [all_records and realize](../../TDCSG/Smoothing/RimShiftRealize.lean)
transfer all the symbolic constructions to the layer.

## Why an open window can mark its own origin

Choose repeatable letters $A,B$ with the edge $B\to A$ forbidden.
Every pair of letters admits a two-edge path at each resolution, as
checked by `guards_intermediate` and `guards_fine`. Put $AA$ before
an arbitrary nonempty payload and $BB$ after it, with one bridging
letter at each join. This adds six letters and the payload remains
recoverable by position. The last and first surviving letters are
always $B,A$. Consequently, if two cuts of a common cyclic survivor
are possible, each candidate had to lose the letter bridging the
other cut. [Theorem cuts](../../TDCSG/Smoothing/RimShiftSeam.lean)
makes this precise, including losses near the ends.

Number the $q$ letters and call $a\le b$ a rise. Write $T(x)$ for
the sum of rise positions weighted from the right, so the last edge
has weight one. Apply the [single-deletion checksum](rim-deletion.md)
to $xB$, appending a fixed virtual copy of the final guard. Use the
symbol sum modulo $q$ and $T(xB)$ modulo $P$. The virtual letter is
never physically observed. This uses the signature of
[Tenengolts](https://doi.org/10.1109/TIT.1984.1056962) with reversed
weights. Compare [Sun and Ge, Definition 1 and Lemma 5](https://arxiv.org/pdf/2506.07607#page=4).
[The Lean correction proof](../../TDCSG/Smoothing/RimDeletionChecksum.lean)
is independent of those sources.

Equal tags exclude different words at the same cut. For two cuts,
the symbol sum forces the lost letter $z$ to agree, since the survivors
are permutations. The competing words have the form $x=UzV$ and
$y=VzU$, where both $U,V$ start at $A$ and end at $B$.
Let $r=|U|$, $s=|V|$ and $c(U)$ count rises in $zUz$, similarly
for $c(V)$. The [identity swap_weight](../../TDCSG/Smoothing/RimShiftChecksum.lean) is

$$
 T(xB)-T(yB)=(s+1)c(U)-(r+1)c(V).
$$

Indeed the rise bits of $zxz$ are two consecutive blocks belonging to
$zUz$ and $zVz$. Passing from $xB$ to $zxz$ has the same weight
correction for both candidates. Each block returns to its starting
letter and contains distinct letters, so has both a rise and a descent.
Thus equal tags require

$$
 P\mid(r+1)(c(U)+c(V)),\qquad 0<c(U)+c(V)<P.
$$

Consequently $r+1$ is a nonunit modulo $P$. Each such position
specifies at most one rival to a given word, by the exchange formula.
Counting zero for the word itself, the
[packing argument](../../TDCSG/Smoothing/RimShiftPacking.lean)
retains at least a $1/(P-\varphi(P))$ fraction of the largest of
$qP$ tag classes. For prime $P$, zero is the only nonunit and
`Bounds.prime` removes the extra factor.

## A composite obstruction on real orbits

At intermediate resolution take $A=(0,1,1)$, $B=(1,1,1)$ and
$z=(1,0,0)$, writing the side and two large-stay flags as bits. Put

$$
 U=AAzzBB,\qquad V=AAAzBB,\qquad x=UzV,\qquad y=VzU.
$$

The lengths and rise counts of the two blocks agree for every numbering.
Thus even the integer weights agree. Deleting the central $z$ and rotating
by six identifies these distinct length-13 words. They have no common
ordered deletion. The [public checks](../../scripts/smoothing/RimShift.lean)
`equal_weight`, `same_tag`, `rival_seams` and `physical` prove these
claims, including the existence of actual seeds throughout the
intermediate interval. A change of modulus by itself cannot fix this pair.

At $h=1/10000$, $n=7$ and $N=18$, the prime result certifies at least
104,069,829 messages at $0.73h$ and 1,651,634,717 at $h/8$. For
$N=15$ the totient bound gives at least 45,038 at $0.76h$. For
$N=6$ the closed baseline gives at least 31 at $h/8$.
Run `lake build TDCSG` and `lake env lean -DwarningAsError=true scripts/smoothing/RimShift.lean`.
All 23 axiom checks use only `propext`, `Classical.choice` and `Quot.sound`.

## All open lengths, written argument

The following counting argument goes beyond the Lean declarations.
We show $M_N=\Theta(d^N/N)$ uniformly in the length at either fixed
resolution. Constants may depend on the finite alphabet. Let $G$ be
the set of guarded legal words. For $N\ge7$ the construction above
gives $|G|\ge qd^{N-7}$.

**A finite choice of moduli.** Colour by symbol sum modulo $q$ and
$\lfloor T(x)\bmod H\rfloor$, using the unpadded word. Here
$T\bmod H=T-H\lfloor T/H\rfloor$. Choose $H$ uniformly from the grid
$2N,2N+1/N,\ldots,4N$ of $2N^2+1$ moduli. There are at most
$4qN$ colours.
For distinct words sharing the symbol residue and an ordered deletion,
the absolute weight difference $D$ satisfies $1\le D\le N-1$.
The survivors’ signature comes from deleting one rise bit in each
original signature. Reinsertion adds between zero and $N-1$ to the weight
by `rise_loss` and `weight_bounds`. Equality of weights would contradict
`checksum_unique`. Such words therefore always get different colours.

For any other pair with $D>0$, a colour match requires
$|D-jH|<1$ for some integer $j\ge1$. If possible, $D\ge2N$,
and $(D-1)/(4N)<j<(D+1)/(2N)$. Each candidate $j$ allows at most
$1+2N/j$ grid points. As $D\le N(N-1)/2$, the total is at most

$$
 \frac{D+1}{2N}\left(1+\frac{8N^2}{D-1}\right)=O(N).
$$

Each match therefore has probability $O(1/N)$. For each $x$, there
are at most $N$ possible rival words sharing the symbol residue at a
different cut. One choice of the missing position fixes $U,z,V$
and hence the rival. The expected number of same-colour collision
pairs with $D>0$ is $O(|G|)$.

**Rise counts in a legal path.** For a uniform length-$l$ legal word
let $J$ be its number of internal rises. We need, uniformly over
integers $a$ and $k\ge1$,

$$
 \Pr(J\equiv a\pmod k)=O(1/k+1/\sqrt l).
$$

Split the $l-1$ edges into $L=\lfloor(l-1)/6\rfloor$ consecutive
six-edge blocks and a remainder. Condition on the boundary letters
and the remainder. Each compatible choice of the block interiors
then has the same probability and choices in distinct blocks are
independent. Between any prescribed endpoints, use two edges to reach
a fixed letter $c$, then $c,c,c$ or $c,e,c$ as the middle two edges,
then two edges to the final endpoint. The two outer paths are held
fixed. The [detours check](../../scripts/smoothing/RimShift.lean) provides
$c\ne e$ with the necessary edges at each scale. The alternatives
differ by exactly one rise.

There are at most $q^5$ interiors per block. In each block independently,
with probability $p=2/q^5$ choose uniformly from these two alternatives.
Otherwise use the distribution remaining after subtracting mass
$p/2$ from each alternative and renormalizing. This samples the desired
uniform interior. Conditional on which blocks used the pair and the
other interiors, $J$ is an integer translate of the sum of $K$ fair
bits, where the number $K$ of selected blocks has distribution
$\operatorname{Bin}(L,p)$ before conditioning.

For $K$ fair bits the masses increase to a mode and then decrease,
by the ratio of consecutive binomial coefficients. Their maximum is
at most $1/\sqrt{K+1}$. For $K=2j$ this follows by induction from
the successive central-mass ratio $(2j+1)/(2j+2)$ and
$(2j+1)(2j+3)\le(2j+2)^2$. The same ratio from $2j$ to $2j+1$
gives the odd bound. Partition at a mode, assigning it to the left.
On each side omit the closest member of the chosen residue class.
Each remaining mass is bounded by the average over the $k$
consecutive sites starting there toward the mode.
These intervals are disjoint, so the class has mass at most
$1/k+2/\sqrt{K+1}$. Averaging and using Cauchy–Schwarz gives the
claimed estimate, since the binomial expansion yields

$$
 \mathbb E\frac1{K+1}
 =\frac{1-(1-p)^{L+1}}{(L+1)p},\qquad L+1\ge l/6.
$$

Taking $k=l+1$ also bounds any single value by $O(1/\sqrt l)$.

**Zero differences.** For rival cuts $X=UzV$ and $Y=VzU$ the unpadded
and padded weight differences agree. Appending $B$ adds one plus
the rise count, the same for both words. Fix $z$ and lengths
$r+s=N-1$, arranging $r\le s$ by symmetry. Put $g=\gcd(r+1,N+1)$.
For zero weight difference the identity above forces
$(r+1)/g\mid c(U)$ and then specifies $c(V)$ exactly.
For these endpoints $c(U)=J(U)+[z\le A]+[B\le z]$, and the
same formula holds for $V$. Here brackets denote indicators.

Substitute these expressions into both tests. Then count $U,V$
independently among all legal words of their lengths, retaining the
two fixed indicators even for words with other endpoints. This only
enlarges the count.
There are $q^2d^{N-3}$ such pairs. The fraction passing the two
tests is at most

$$
 O\left(\left(\frac{1}{\sqrt r}+\frac{g}{r+1}\right)
          \frac1{\sqrt s}\right).
$$

Summing the first term over $r\le s$ costs a constant since
$s\ge(N-1)/2$ and $\sum_{r\le N}r^{-1/2}\le2\sqrt N$.
For the other term, writing $\tau(P)$ for the divisor count, use

$$
 \sum_{i\le N}\frac{\gcd(i,P)}i
 \le \sum_{a\mid P}\sum_{j\le N/a}\frac1j
 \le \tau(P)(1+\log N).
$$

Here $\tau(P)=O(P^{1/3})$. For prime powers $p^j$ with $p\ge8$,
$j+1\le 2^j\le p^{j/3}$. For each of the finitely many smaller primes
the ratio $(j+1)/p^{j/3}$ is bounded. Multiplication proves the bound,
so division by $\sqrt s$ again gives a bounded sum. The $q$ possible
letters $z$ cost a constant. Thus all zero differences together
account for $O(d^N)=O(|G|)$ pairs.

**Selection.** Some grid modulus has at most $C|G|$ same-colour
collision edges for a constant $C$. Removing vertices of degree
greater than $4C$ leaves at least half the words. Greedily retaining
one vertex and discarding its neighbours now gives at least
$|G|/(2(4C+1))$ words without same-colour collisions. A largest
colour class among them is a valid code of size $\Omega(d^N/N)$.
The physical transfer and the ordered upper bound finish the argument.
Formalizing the averaging and the modular rise count, and finding
sharp leading constants, remain open.
