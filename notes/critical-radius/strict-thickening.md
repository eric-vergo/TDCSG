# Segments and open classes of strict orbit closures

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix an order $n>0$. Write $O_r(p)$ for the full orbit from $p$ at
radius $r$ and $S_r(p)=\bigcup_{t<r}O_t(p)$ for its strict orbit.
The full moves use closed disks and the strict moves use open disks.
Write
$$
 C_s(p)=\overline{S_s(p)},\qquad
 U_s(p)=\{x:C_s(x)=C_s(p)\}.
$$
For $d>0$, write $N_d(A)$ and $N_d^{\le}(A)$ for the points at distance
less than $d$ and at most $d$ from $A$, respectively.

## The two cases for a minimal strict set

Let $K$ be a [minimal strict set](strict-regions.md#existence-and-minimality)
at radius $r$. It is compact, every full orbit from it is infinite,
all strict orbits from it stay in it, and at least one strict orbit
is infinite. Every infinite strict orbit in $K$ is dense there.

1. If finitely many real affine lines cover $K$, then $K$ is a finite
   union of closed segments and contains a segment of positive length.
2. Otherwise, for every $p\in K$ and every $s>r$,
   $$
    N_{s-r}(K)\subseteq U_s(p),\qquad
    N_{s-r}^{\le}(K)\subseteq C_s(p).
   $$
   Thus every point in the open neighbourhood has the same strict
   orbit closure at $s$, and that closure contains the entire closed
   neighbourhood. This holds even if $K$ has empty interior.

The [dichotomy in Lean](../../TDCSG/CriticalRadius/MinimalDichotomy.lean)
combines the [segment theorem](../../TDCSG/CriticalRadius/MinimalSegments.lean)
and the [neighbourhood theorem](../../TDCSG/CriticalRadius/StrictThickening.lean)
at any radius. In particular, when the group is infinite at some
radius, [attainment](../../TDCSG/CriticalRadius/Attainment.lean) and
[existence of minimal strict sets](../../TDCSG/CriticalRadius/MinimalStrict.lean)
give such a $K$ at the critical radius $R$.

## How to detect the two cases

A [reachable frame](../../TDCSG/CriticalRadius/FrameThreshold.lean) at $p$
is an affine map $z\mapsto\alpha z+b$ given by a word valid at $p$.
The multiplier satisfies $\alpha^n=1$. Two frames with the same
multiplier and translation terms $b,c$ give the
[frame shift](../../TDCSG/CriticalRadius/FrameTile.lean) $(c-b)/\alpha$.
We say that $p$ has [independent small shifts](../../TDCSG/Family/FrameEndpoints.lean)
if for every $\varepsilon>0$ there are two nonparallel shifts whose
lengths sum to less than $\varepsilon$.

At an infinite seed lacking independent small shifts, all sufficiently
short shifts are parallel to one direction. Group the frame endpoints
by multiplier and by a finite cover of the bounded orbit by sets of
diameter smaller than this cutoff. In each group, all endpoint differences lie along
one direction. This gives a [finite line cover of the full orbit
closure](../../TDCSG/Family/FrameReturnTube.lean).
For each $p\in K$ the
[part of its full orbit in $K$](../../TDCSG/CriticalRadius/MinimalInteriorIsolation.lean)
is dense in $K$. Thus in case 2 every seed in $K$ has independent small
shifts at $r$.

Conversely, suppose finitely many lines cover $K$. The
[incidence argument](../../TDCSG/CriticalRadius/ShiftLines.lean) gives a
seed $p\in K$ whose full orbit misses both disk boundaries and whose
sufficiently short shifts are parallel. To choose it, consider each
pair of covering lines $L,M$ and each affine map with algebraic
coefficients. Exclude the points of $L$ sent into $M$ whenever there
is just one such point. The excluded set is countable. The
[boundary avoidance theorem](../../TDCSG/CriticalRadius/MinimalStrict.lean)
lets us choose $p$ outside it.

The full orbit of this seed equals its strict orbit, hence stays in
$K$. Fix a covering line through $p$ with direction $V$. Whenever a
reachable frame sends $p$ to a covering line, it sends the entire seed
line to that line, since there is a second incidence and the frame is
invertible. Thus $\operatorname{Im}((\alpha p+b)/(\alpha V))$ takes
only finitely many values. Differences of these values for equal
multipliers are the transverse coordinates of shifts. A sufficiently
short shift must have transverse coordinate zero.

## From one segment to a finite union

The [parallel shift theorem](../../TDCSG/Family/SegmentLine.lean) gives a
nontrivial segment with frame endpoints dense on it, at the original
radius $r$. The seed chosen above has orbit closure $K$, so the
segment lies in $K$. Pick a point between its endpoints away from
the finitely many crossings with other covering lines. For a small open
neighbourhood $W$ there, $K\cap W$ is a nonempty patch of this segment.

The [uniform visit bound](../../TDCSG/CriticalRadius/MinimalAvoidance.lean)
gives a common length bound $j$ for strict paths to $W$ from points of
infinite strict orbit in $K$. Start with the segment. At each step
keep the current set $A$ and adjoin, for each disk centre $c$ and its
rotation $g_c$, the set
$$
 \overline{B(c,r)\cap g_c^{-1}(A)}.
$$
Reversibility of strict moves and closedness keep the result inside
$K$. This operation [clips each segment](../../TDCSG/CriticalRadius/SegmentClip.lean)
to the empty set or a closed segment, possibly a singleton. Indeed the
closed result is convex and contained in the rotated segment. Its
nonempty parameter set in $[0,1]$ has a first and a last point.

After $j$ steps this finite union of closed segments contains a dense
strict orbit. It therefore equals $K$. At least one segment has positive
length since $K$ contains an infinite strict orbit. Conversely, every finite
union of segments admits a finite line cover.

## Counting minimal strict sets

At the critical radius $R$, only countably many minimal strict sets
admit a finite line cover or have nonempty interior. The
[countability theorem](../../TDCSG/CriticalRadius/CountMinimal.lean)
leaves open the number of sets with empty interior and no finite line
cover.

Write $X$ for the seeds with infinite **strict** orbit at $R$. It
suffices to find a countable subset of $X$ meeting every set $K$ in
these two cases. Indeed, $K=C_R(x)$ for any $x\in K\cap X$.

For the sets with interior, take a countable dense subset of $X$.
Every such $K$ has a point of $X$ in its interior, since some infinite
strict orbit is dense in $K$. Thus the sample meets $K$. This argument
works at [any fixed radius](../../TDCSG/CriticalRadius/MinimalInterior.lean).

For the sets with finite line covers there is a single countable
family of lines covering all of them. Indeed, from each $x\in K$ the
[orbit restricted to $K$ is infinite](../../TDCSG/CriticalRadius/MinimalStrict.lean).
It gives a [switch walk on finitely many lines](../../TDCSG/CriticalRadius/RestrictedLines.lean),
so the [common line cover](../../TDCSG/CriticalRadius/LineDichotomy.lean)
applies to $x$.

On each line $L$ choose a countable dense subset of $X\cap L$.
Suppose $K$ misses all these samples. For each segment $J$ in the
finite decomposition of $K$, any point of $X\cap J\cap L$ must be an
endpoint of $J\cap L$. Otherwise an open interval on $L$ around it
would lie in $J$ and meet the sample. Thus $X\cap K$ would be
countable. But [boundary avoidance](../../TDCSG/CriticalRadius/MinimalStrict.lean)
gives a point of $K$ outside any prescribed countable set whose full
orbit misses both boundary circles. Its full orbit is infinite and
equals its strict orbit, a contradiction.

## Algebraicity in the segment case

Suppose $r=R$ is the critical radius and finitely many lines cover $K$.
Then [the critical radius is algebraic exactly when $K$ contains an
algebraic point](../../TDCSG/CriticalRadius/MinimalDichotomy.lean).

For one direction, a weaker condition on a single point $y\in K$
suffices. Let $A$ denote the field of real algebraic numbers. If both
coordinates of $y$ lie in a common real extension of finite odd degree
over $A(R)$, then $R$ is algebraic. This includes $y=Ra+b$ with
complex algebraic $a,b$, and in particular any algebraic point of $K$.

Indeed the seed $p$ chosen by the incidence argument lacks independent
small shifts and $y\in\overline{O_R(p)}$. The
[single orbit closure theorem](../../TDCSG/Family/OddFrameHeight.lean)
applies. To see why, choose a unit direction $V$ for the short shifts.
It is algebraic, and the frame line cover gives
$y=\alpha(p+tV)+b$ with $\alpha,b$ algebraic and $t$ real. Then
$$
 \operatorname{Im}\frac{p}{V}
 =\operatorname{Im}\frac{y-b}{\alpha V}
$$
belongs to the same extension. The
[odd-degree height argument](affine-height.md#a-single-orbit-closure)
forces algebraicity.

Conversely, suppose $R$ is algebraic. The
[frame height criterion](../../TDCSG/Family/FrameReturnTube.lean) makes
$h=\operatorname{Im}(p/V)$ algebraic too. Every line of the frame cover
has a parametrization
$$
 u\longmapsto\alpha V(u+ih)+b,\qquad u\in\mathbb R,
$$
with algebraic coefficients. A nontrivial segment of $K$ meets at
least one of these finitely many lines in two distinct points. Choose
a rational parameter between theirs to obtain an algebraic point of
the segment.

Finding a point with the stated field bound in every such $K$ remains
open.

## Growth at larger radii

For a general seed $p$, suppose there are independent small shifts at
every $u>r$. This follows in particular if they exist at $r$, since
words stay valid when the disks grow. For $r\le t<s$,
$$
 N_{s-t}\bigl(\overline{O_t(p)}\bigr)\subseteq U_s(p),\qquad
 N_{s-t}^{\le}\bigl(\overline{O_t(p)}\bigr)\subseteq C_s(p).
$$
Both inclusions also hold with $C_t(p)$ in place of
$\overline{O_t(p)}$. The case $t=r$ gives the asserted neighbourhood
of $K$ in case 2.

Here is the [strict closure argument](../../TDCSG/CriticalRadius/FrameBall.lean).
If $y\in\overline{O_t(p)}$, then $p\in\overline{O_v(y)}$ for each
$v>t$. Choose an orbit point $z$ arbitrarily close to $y$ with
$|z-y|<v-t$. The path from $z$ back to $p$ also works from $y$ at $v$,
and the error in its endpoint is exactly $|z-y|$. Taking $t<v<s$
and using strict invariance of strict orbit closures gives
$C_s(y)=C_s(p)$. This step uses no assumption on shifts.

More generally, let $y$ belong to $\overline{O_u(p)}$ for every
$u>t$. The [lines and tubes theorem](segment-chains.md#lines-and-tubes)
puts the closed ball of radius $v-t$ about $y$ in $\overline{O_v(p)}$
for every $v>t$ under the shift hypothesis. For $|x-y|<s-t$ choose
$t+|x-y|<v<s$ and apply the preceding equality to $x$ at $v$. This
gives the open neighbourhood inclusion. Taking closures gives the
closed neighbourhood inclusion since $U_s(p)\subseteq C_s(p)$.

## Exactly which seeds share the closure

Under the same shift hypothesis, for every $s>r$ the
[class in Lean](../../TDCSG/CriticalRadius/StrictThickening.lean) satisfies
$$
 U_s(p)=\bigcup_{r<t<s}C_t(p),\qquad
 \overline{U_s(p)}=C_s(p)=\overline{\operatorname{int} C_s(p)}.
$$
The union lies in $U_s(p)$ by the growth bound. Conversely, if
$x\in U_s(p)$ then $p\in C_s(x)$. Choose $z\in O_u(x)$ with $u<s$
and $|z-p|<s-r$. Take $t$ strictly between
$\max(u,r+|z-p|)$ and $s$. The point $z$ shares the strict orbit of
$x$ at $t$ and the strict orbit closure of $p$ at $t$. Thus
$x\in C_t(p)$. The growth bound now gives each such $x$ an open ball
in $U_s(p)$. Since $S_s(p)\subseteq U_s(p)\subseteq C_s(p)$, the
closure equalities follow.

## Boundary seeds and thresholds

Assume in addition that $O_r(p)$ is infinite. Write $f(x)$ for the
[seed threshold](strict-regions.md#the-threshold-of-an-individual-seed).
On $C_s(p)$ one has $f\le s$ by closedness of the infinite-orbit locus.
On $U_s(p)$ one has $f<s$. Indeed, if $f(x)=s$, then $C_s(x)$ lies
entirely at level $s$, whereas $f(p)\le r<s$. The points in $C_s(p)$
at level $s$ therefore form a nowhere dense set.

The [boundary theorem](../../TDCSG/CriticalRadius/StrictClassBoundary.lean)
concerns
$$
 F=\partial U_s(p)=C_s(p)\setminus U_s(p).
$$
For each $x\in F$ either $f(x)=s$ or $f(x)<s$ and $F$ contains a
segment centred at $x$ of half-length $s-f(x)$. In the latter case
$\overline{O_t(x)}$ lies in $F$, admits a finite line cover and
contains a nontrivial segment for each $f(x)\le t<s$. In particular,
if $F$ contains no nontrivial segment, then $f=s$ throughout $F$.

Indeed, $F$ is closed, has empty interior and is invariant under
strict moves at $s$. Invariance follows because strict moves preserve
both closure and interior of an invariant set. In any
[such closed set](../../TDCSG/CriticalRadius/FrameFrontier.lean),
independent small shifts at $x$ at any $t<s$ would force a ball
in the set. At $t=f(x)<s$ the full orbit is infinite, so there are
arbitrarily short nonzero shifts along a common direction. Repeating
a shift in either direction approximates any displacement along this
line of length less than $s-t$. Choose the shift shorter than the
remaining margin and the desired error. The
[bounded steps argument](../../TDCSG/ForMathlib/BoundedSteps.lean)
keeps all intermediate steps within the margin. Closedness adds the
two endpoints.

If $x\in F$ is algebraic and $f(x)=s$ is transcendental, its strict
orbit at $s$ must be infinite. A finite strict orbit would give a
[distance to an algebraic centre](../../TDCSG/CriticalRadius/SeedThreshold.lean)
equal to $s$. Now $C_s(x)$ is a compact strict-invariant subset of
$F$ at level $s$. It contains a minimal strict set at that same level.
