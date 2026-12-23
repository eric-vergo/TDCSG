# Lag displacements of switch walks

Authors Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

For a matching order $n>0$, take a normalized switch walk at radius $r$.
Its phase is $p\in\mathbb C$, its pulled-back centres are $a_i$, and its disk
labels $c_i$ are either $-1$ or $1$. Each $a_i$ lies within $r$ of $p$.
With $q=\exp(-2\pi\mathrm i/n)$, the switch equation is
$$
q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
$$
for some $k_i\in\mathbb N$. This equation allows repeated states
$(a_i,c_i)=(a_{i+1},c_{i+1})$. We ask for the range of the centres to be
infinite.

The displacement set at lag $j\ge 0$ is
$$
D_j=\{a_{i+j}-a_i:i\ge 0\}.
$$
For any one switch walk, the following conditions are equivalent.

1. One constant bounds $|D_j|$ for every $j$.
2. For some $C$, the lags with $|D_j|\le C$ have positive upper density.
3. Either bound holds for the physical evaluation points $c_i+p-a_i$.

The predicate `HasBoundedLagWalk n r` asserts existence of a walk with
infinite range satisfying these conditions. Such a walk exists exactly when
`r ∈ boundedCosetRadii n`, equivalently when `r ∈ smallDifferenceRadii n`.
Both radius sets and the lag criterion are empty at order zero. In that case
the switch equation makes $a_i-c_i$ constant, leaving at most two centres.
[Lean switch-walk criterion](../../TDCSG/CriticalRadius/LagWalk.lean) ·
[Lean threshold equivalence](../../TDCSG/CriticalRadius/LagThreshold.lean)

## From positive upper density to all lags

The switch equation gives only finitely many successive displacements. In fact,
$q^{k_i}$ is an $n$-th root of unity and $c_{i+1}-c_i$ has finitely many
values. Consequently, every $D_j$ is finite, since a displacement at lag
$j$ is a sum of $j$ successive displacements.

For $u,v\ge 0$, splitting a displacement at an intermediate term gives
$D_{u+v}\subseteq D_u+D_v$. For $u\ge v$, subtracting two displacements with
the same ending term gives $D_{u-v}\subseteq D_u-D_v$. In particular,
$$
|D_{u+v}|\le |D_u||D_v|,
\qquad |D_{u-v}|\le |D_u||D_v|\quad (u\ge v).
$$
Suppose the counts are unbounded. For any bound $B$ and any number of
shifts, build a set $S\subseteq\mathbb N$ of that size such that
$|D_{s-u}|>B$ for every $s>u$ in $S$. Start with $S=\{0\}$. If
$S$ is nonempty and $m=\max S$, put $M=\max_{0\le j\le m}|D_j|$.
Choose $s$ with $|D_s|>\max(M,BM)$. Then $s>m$, and for each
$u\in S$ the sum bound gives $|D_s|\le |D_{s-u}||D_u|$. Thus
$|D_{s-u}|>B$, so $s$ can be added.

Positive upper density means there are $C$ and an integer $K\ge 1$ such
that, for arbitrarily large $N$, some set $J\subseteq\{0,\ldots,N\}$
satisfies $|D_j|\le C$ for $j\in J$ and $N+1\le K|J|$. Choose $S$
as above with $B=C^2$ and $|S|=2K+1$, and take one such $N\ge\max S$.
The sets $s+J$, for $s\in S$, are pairwise disjoint. If
$s+j=u+k$ for $s>u$, then $s-u=k-j$ and the difference bound forces
$|D_{s-u}|\le C^2$. All these translates lie in $\{0,\ldots,2N\}$,
so
$$
2(N+1)\le 2K|J|\le (2K+1)|J|\le 2N+1,
$$
a contradiction. Hence the counts are uniformly bounded. For the reverse
implication, a bound at every lag gives $J=\{0,\ldots,N\}$ for each $N$.
[Lean lag displacement theorem](../../TDCSG/ForMathlib/LagDisplacements.lean)

To compare physical evaluations with pulled-back centres, put
$F=\{-1,1\}$. The displacement of the evaluations at indices $i,i+j$ is
$$
(c_{i+j}-c_i)-(a_{i+j}-a_i).
$$
Its displacement set is contained in $(F-F)-D_j$, which has size at most
$|F-F||D_j|$. Applying the same formula with the evaluations in place of
the centres recovers the centres, giving the reverse bound. In particular
the same good lags can be used, with their constant multiplied by at most
$|F-F|$. The physical evaluation criterion can also be expressed using
matrices of monomial evaluations on sampled pairs.
[Monomial rank tests](lag-rank.md)

## From uniform lag counts to bounded coset radii

Give the walk the integer height $b_i=i$. Each step changes the height by
one. For $T_m=\{(i,a_i):0\le i\le m\}$, a difference vector with first
coordinate $j>0$ has second coordinate in $D_j$. For first coordinate
$-j$ its second coordinate lies in $-D_j$. At first coordinate zero the
only difference is $(0,0)$. Thus if all lag counts are at most $C$, then
$$
|T_m-T_m|\le 1+2mC\le (2C+1)(m+1).
$$
Any finite subset of the time-indexed walk extends to such a prefix and
$m+1$ is the number of its distinct heights.

The height projection theorem applies to these extensions. It supplies an
additive subgroup $H\subseteq\mathbb C$, additive maps $h:H\to\mathbb Z$
and $w:H\to\mathbb R^d$, and a uniform bound $B$ such that $a_i=a_0+z_i$
with $z_i\in H$ and $\|w(z_i)\|\le B$. Every set of elements of $H$
with bounded $|h|$ and bounded $\|w\|$ is finite. This implies the joint
properness needed for transverse compression, where one bounds the planar
norm as well. Apply compression with the single representative $a_0$. It
gives an injective switch walk at the same radius $r$ in a finite cover by
cosets of one subgroup with a proper planar height. Its prefixes witness
`r ∈ boundedCosetRadii n`.
[Lean height projection](../../TDCSG/CriticalRadius/SmallDifferenceWalk.lean) ·
[Transverse compression](transverse-compression.md)

If $r=r_c(n)$, this implies that $r_c(n)$ is algebraic over
$\mathbb Q$. For $n>2$, its degree over $\mathbb Q$ is at most
$2[\mathbb Q(q):\mathbb Q]$. In particular, if a critical radius is
transcendental, then on every infinite-range walk at that radius and for
every fixed $C$, the lags whose displacement counts are at most $C$
have upper density zero. This applies to physical evaluations as well.
[Lean degree bound from bounded cosets](../../TDCSG/CriticalRadius/PrefixThresholdEquivalence.lean)

## From bounded coset radii to uniform lag counts

Start with `r ∈ boundedCosetRadii n`. The exact-radius coset
witness gives the input to the common-source shift theorem by taking the
transverse dimension to be zero. Use the resulting phase $x$, finite
source set $S$, finite vertex pool $P$ containing $S$, and vectors
$V,W,d$. The tile gives $d=\alpha V+\beta W$ with
$0\le\alpha,\beta\le 1$, and no positive integer multiple of $d$ lies
in the integer span of $V,W$. The second side $W$ may be zero. From
each source $u\in S$ and at each shift $z=sV+tW$ with $s,t\in[0,2]$,
the common-source paths can realize any one of $d,-V,-W$. A path for
shift $g$ starts at $z+\operatorname{center}(u)$ and ends at
$z+g+\operatorname{center}(u')$ for a source $u'\in S$. Its vertices
are active at phase $x$ and radius $r$, with pulled-back centres in
$z+\operatorname{center}(P)$.
There are finitely many possible active subsets of $P$ and finitely many
pairs of endpoints. Choose a path for each reachable pair in each active
subset. Taking the maximum of their lengths and $1$ gives a common length $L$.
Extend each chosen path to length $L$ by repeating its terminal state.
Such repetitions satisfy the switch equation because both differences vanish.
[Lean common-source shifts](../../TDCSG/CriticalRadius/CommonSourceShifts.lean) ·
[Lean tile data](../../TDCSG/CriticalRadius/ShortHeightTile.lean) ·
[Lean equal-length bridges](../../TDCSG/CriticalRadius/LagBridges.lean)

Define the successive tile displacements by
$$
z_i=i d-\lfloor i\alpha\rfloor V-\lfloor i\beta\rfloor W .
$$
They have tile coordinates $(\{i\alpha\},\{i\beta\})$ in $[0,1)^2$.
From $z_i$, add $d$ first, giving both coordinates in $[0,2]$.
For each coordinate that has reached one, subtract its side. The required
integer correction is zero or one for each side because
$\alpha,\beta\in[0,1]$. The intermediate coordinates remain in
$[0,2]^2$, and the resulting shift is $z_{i+1}$. Starting with any
$u_0\in S$, use the terminal source of each path as the source of the next.
A correction of zero uses a constant path of length $L$ at the current
source. Together the three length-$L$ paths connect markers at
$z_i+\operatorname{center}(u_i)$ and
$z_{i+1}+\operatorname{center}(u_{i+1})$, with their respective labels.
The bridges agree at their shared endpoints.

Concatenating these length-$K$ blocks, with $K=3L$, gives one switch walk
at the original radius $r$. For $0\le s<K$, its pulled-back centre at
time $iK+s$ is $z_i+f_{i,s}$ with all $f_{i,s}$ in the finite set
$E=\{0,d,d-V\}+\operatorname{center}(P)$. The three translations are
the possible starts of bridges relative to $z_i$.

Fix a lag $j=q_0 K+\rho$, $0\le\rho<K$. Along a pair of times at this
lag, the block index rises by $k=q_0$ or $k=q_0+1$. For fixed $k$,
$$
z_{i+k}-z_i=k d
  -(\lfloor(i+k)\alpha\rfloor-\lfloor i\alpha\rfloor)V
  -(\lfloor(i+k)\beta\rfloor-\lfloor i\beta\rfloor)W.
$$
Each floor difference takes at most two values. For instance, the first one
equals $\lfloor k\alpha\rfloor$ or $\lfloor k\alpha\rfloor+1$ depending
on whether $\{i\alpha\}+\{k\alpha\}$ reaches one. Hence there are at most
four tile displacements for each $k$, and $|D_j|\le 8|E-E|$ for all
$j$. The $z_i$ are pairwise distinct, since an equality would put a
positive integer multiple of $d$ in the integer span of $V,W$.
The finitely many values of $\operatorname{center}(u_i)$ then ensure
that the markers have infinite range.
[Lean tile sequence and lag bounds](../../TDCSG/CriticalRadius/LagTile.lean) ·
[Lean concatenation and converse](../../TDCSG/CriticalRadius/LagThreshold.lean)

## Critical and supercritical radii

For every order with an infinite group at some radius, all $r>r_c(n)$
admit a bounded lag walk. At $r=r_c(n)$ the existence of such a walk is
equivalent to attainment of the bounded coset and small difference thresholds.
At orders $5,8,10,12$, the quartic chord returns attain these thresholds.
At each of these orders a bounded lag walk exists exactly at the radii with an
infinite group, namely $[r_c(n),\infty)$.
[Bounded coset threshold](coset-threshold.md) ·
[Lean quartic chord returns](../../TDCSG/CriticalRadius/QuarticReturns.lean) ·
[Lean lag threshold consequences](../../TDCSG/CriticalRadius/LagThreshold.lean)
