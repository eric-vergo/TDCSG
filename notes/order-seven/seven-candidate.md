# The order-seven candidate radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $\zeta=e^{2\pi i/7}$ and $\theta_j=\zeta^j+\zeta^{-j}$. The three large jumps
of the origin's orbit at steps 6, 24 and 102 in the
[threshold sweep](../computations/rank-conjecture.md#n--7-the-origins-orbit) fit an exact affine
scaling of the displacements at the first two jumps. Extrapolating the fitted
scaling gives the limiting squared displacement
$$
A=\frac{115-57\theta_1+75\theta_2}{4},\qquad \sqrt A=1.62357803128285\ldots.
$$
Lean proves $r_c(7)\le 1.623576492<\sqrt A$ by transferring an algebraic
chord through two close folded walks. The four-word construction at
$\sqrt A$ supplies the infinite model orbit for the separately checked
bound $r_c(7)\le 1.6235766$. The candidate itself is algebraic.
The conditional split theorem with premise $r_c(7)=\sqrt A$ is vacuous.
[Close-pair proof](seven-close-pair.md) · [Four-word certificate](seven-upper.md) ·
[Lean candidate and split condition](../../TDCSG/CriticalRadius/SplitExamples.lean)

## The three thresholds

Write `pow:c0,c1,...,c5` for $\sum_{j=0}^5c_j\zeta^j$ and `re:a,b,c` for
$a+b\theta_1+c\theta_2$. Let $t_k$ be the squared radius at step $k$ of the
origin sweep. At each of $t_6$ and $t_{24}$ there are exactly four entering
point–disk pairs. In each case they come from a single pair by conjugation
and by swapping disks and negating the point. The table gives the displacement
$v=z+1$ for one representative entering the left disk.

| Step | Squared radius | Prior orbit size | Displacement $v$ |
| --- | --- | ---: | --- |
| 6 | `re:299,-172,184` | 8,843 | `pow:10,4,6,10,-3,16` |
| 24 | `re:4389,-2514,2812` | 287,969 | `pow:50,26,10,54,2,55` |
| 102 | `re:56697,-31934,37914` | | `pow:122,82,50,166,-39,208` |

Put $e=1+2\theta_2$ and let $p$ and $d$ have the following power-basis
coordinates.
$$
2p=(3,-5,3,-6,3,-3),\qquad 2d=(17,13,9,26,-9,35).
$$
The identities $v_6=p+d$ and $v_{24}=p+ed$ follow by reducing products modulo
$\Phi_7(X)=1+X+\cdots+X^6$. Equivalently, recover $p$ by
$(v_{24}-ev_6)/(1-e)$ and take $d=v_6-p$. The factor $e$ is the reciprocal of
the Pisot unit $\theta_1^{-1}(1+\theta_1)^3$ identified in the
[earlier sweep analysis](../computations/rank-conjecture.md).
The same power-basis calculation gives
$$
|p+e^j d|^2=A+B e^j+C e^{2j},\quad
B=\frac{-249+144\theta_1-156\theta_2}{2},\quad
C=\frac{1579-919\theta_1+973\theta_2}{4}.
$$
The squared norm of $p+e^2 d$ is the entry at step 102 in the table. Its
physical value is $2.63595484699822401\ldots$ and its difference from $t_{24}$ has
field norm $131768$, both agreeing with the
[independently reproduced sweep](../computations/referee-report-engine-campaign.md#the-unit-for-n--7-claim-r).

The reproduced sweep determines the exact value of $t_{102}$ even from the
rounded physical value. The orbit at that step has conjugate modulus maxima
below $270$ and $1500$ in the embeddings $\zeta\mapsto\zeta^2,\zeta^3$.
Every entering displacement $z\pm1$ therefore has squared moduli below
$271^2$ and $1501^2$ there. The predicted value at step 102 has conjugates
between $0$ and those same bounds. Its difference from the actual threshold
is a real cyclotomic integer with physical value of magnitude below
$10^{-13}$, so its norm has magnitude below $10^{-13}\cdot271^2\cdot1501^2<1$.
The difference is zero. The walk below checks that the displacement listed
for step 102 belongs to an entering pair.

The first two entering points on the left circle approach
$x=-1+p\simeq 0.2927288-0.9822718i$ along the line $x+\mathbb R d$ under the
affine scaling $z\mapsto x+e(z-x)$. Rotating the line about $-1$ through
$-2\pi/7$ makes it vertical. Indeed,
$$
2\zeta^{-1}d=(-4,-8,9,-26,18,-17),\qquad
\operatorname{Re}(\zeta^{-1}d)=0,\qquad
\operatorname{Re}(\zeta^{-1}p)=\frac{-5+3\theta_1-3\theta_2}{2}.
$$
A construction that generates further jumps of the origin’s orbit at all
scales remains open.

## Four scaled returns of the boundary seed

Use the [normalized walk](../coordinate-barriers.md#normalized-walk) at
$R=\sqrt A/2$. Write $B_1=\sin(2\pi/7)$, $B_2=\sin(4\pi/7)$,
$B_3=\sin(6\pi/7)$, and $u_*=\zeta^{-1}p/2$. The seed is on the left
layer at $u_*$ with orientation $\zeta$. Even switches add a root
of unity and odd switches subtract one, starting with switch 1. Put
$\delta=2(B_1-B_2+B_3)$. The following returns to the left layer
were checked in exact arithmetic outside Lean.

| $j$ | Coefficients of $e^j\delta$ in $(2B_1,2B_2,2B_3)$ | Switches from $u_*$ to $u_*+ie^j\delta$ |
| ---: | --- | ---: |
| 0 | $(1,-1,1)$ | 6 |
| 1 | $(1,-3,5)$ | 48 |
| 2 | $(9,-13,13)$ | 266 |
| 3 | $(17,-39,57)$ | 1452 |

To reproduce the walks, search breadth-first from the zero vector in
$\mathbb Z^7$ with $c$ representing $u_*+\sum_k c_k\zeta^k$.
From each vertex try $c\pm\mathbf e_k$ in order $k=0,\dots,6$,
using the minus sign when $\sum_k c_k=0$ and the plus sign when
$\sum_k c_k=-1$. Enqueue a vertex on its first visit if its squared
norm is at most $A/4$, recording its parent and switch index. The targets
are $(0,a,b,c,-c,-b,-a)$ for the triples in the table. Reversing the
parent list gives the walk. The triples also follow from multiplying by
$e$, which sends $(a,b,c)$ to $(-a+2c,b-2c,2a-2b+c)$.

For the exact checks, write each normalized point with denominator 4 in
the power basis, using $4u_*=(-5,3,-6,3,-3,0,3)$ in seven coordinates.
Multiply the numerator by its conjugate using cyclic convolution and
reduce the result to the basis $(1,\theta_1,\theta_2)$ using
$\theta_3=-1-\theta_1-\theta_2$. The sign of each squared norm gap can
be checked on the rational isolating interval
$[1.246979603717467061050009,1.246979603717467061050010]$
for the root $\theta_1$ of $X^3+X^2-2X-1$, with
$\theta_2=\theta_1^2-2$. On these four walks, the gap is zero at
the seed and strictly positive at all later vertices.

The last walk also identifies the step-102 entrant. Put
$\tau=\operatorname{Im}(\zeta^{-1}d)/2$. Exact multiplication gives
$(1-e^2)\tau=e^3\delta$, so translating the entire 1452-switch walk
by $ie^2\tau$ gives endpoints $\zeta^{-1}(p+e^2d)/2$ and
$\zeta^{-1}(p+d)/2$. For the squared norm checks, write
$ie^2\tau=e^2(h-\bar h)/8$ with $h=2\zeta^{-1}d$ as above. The
normalized squared norm has a strict maximum at the initial vertex, where it is
$t_{102}/4$. Reverse the walk and omit its last switch. Since the
forward walk begins with index 6, orienting the last right-layer point
by $\zeta$ gives the physical point $-1+p+e^2d$. Thus the
step-6 representative connects to this point at a radius strictly below
$\sqrt{t_{102}}$. The left disk admits it exactly at
$\sqrt{t_{102}}$, so the point and the left disk form an entering pair.

A numerical search for a family of partial translations closed under
rescaling by $e$, as in the [order-eight proof](../proofs/critical-radius-n8.md#23-the-renormalization-lemma),
used words of at most 384 switches and allowed the physical chord in
either disk. Interval pruning with compositions of at most 65 maps
left no family. The 1452-switch witness itself includes a section of
1126 switches without a visit to either chart of that chord. The
[upper-bound certificate](seven-upper.md) uses the repeated visits to
other boundary charts.

## A self-similar interval walk

Put $W=B_2-B_3$ and define three positive lengths
$$
a=B_2-2B_3,qquad b=2(B_1-B_2+B_3),qquad c=-2B_1+3B_2-2B_3.
$$
Their approximate values are $0.107160$, $0.481575$ and $0.493353$.
Consider the abstract walk on $[0,w]$ whose edges are moves by
$\pm a,\pm b,\pm c$ inside the interval. Its critical width is
$W=(a+b+c)/2=0.541044\ldots$.

To see this, consider any three positive lengths with shortest length $m$.
If $w<m$, all vertices are isolated. Otherwise, restrict to $[0,w-m]$,
keep the moves by $\pm m$, and replace each other length $d$ by $d-m$.
A move by $d-m$ from $s$ lifts to the two moves
$s\mapsto s+d\mapsto s+d-m$. Both are valid in $[0,w]$ because
$s\le w-d$. Every original $d$-edge starts at a lower endpoint in
$[0,w-d]$ and has this lift, followed by an $m$-edge to the upper
endpoint. Each nonisolated vertex above $w-m$ has an $m$-edge down to
$[0,w-m]$. These observations give the same component relation on
$[0,w-m]$ and at most two original vertices per reduced vertex, apart
from the isolated vertices. In particular, finiteness of all components
is equivalent before and after reduction.

For $(a,b,c)$ the shortest length is $a$ in the first four reductions
and $b-4a$ in the fifth. The exact identities
$$
eb=b-4a,qquad ea=c-b,qquad ec=a-eb,qquad eW=W-b
$$
show that the five reductions leave lengths $(ea,eb,ec)$ and width
$w-b$. They follow from the action of $e$ on sine coefficients given
above. At $w=W$, every reduction is valid and a full cycle leaves the
original problem scaled by $e$. In particular, the orbit of $0$
contains $e^j a$ for every $j\ge0$, by lifting its single-edge move
in the $j$th reduced interval. At $w<W$ the deficit $W-w$ stays
constant under the comparison with the critical-width walk after
each reduction. After $j$ full cycles the width would be
$e^j W-(W-w)$, so some reduction must reach a width smaller than
the shortest remaining move. That gives finiteness at every $w<W$.

A second triple with the same width and scaling factor is
$(a',B_3,b)$, where $a'=-2B_1+4B_2-5B_3$. Its shortest lengths in
the first four reductions are $a',a',B_3-2a',b-B_3$. The total
subtracted is $b$, and the remaining lengths are
$(3a'-b,b-B_3,2B_3-2a'-b)=e(a',B_3,b)$. The same proof applies.

### Comparison with the normalized walk

At $R=\sqrt A/2$ write $u_*=x_0-3iW/2$, where
$x_0=(-5+3\theta_1-3\theta_2)/4=0.019016\ldots$.
The two charts are the chord at real coordinate $x_0$ on the left
layer and the chord at $-x_0$ on the right layer. Write their heights
as $t-3W/2$ for $0\le t\le3W$. Complex conjugation
preserves the layer and sends $t$ to $3W-t$. The map
$z\mapsto-\bar z$ swaps layers and preserves $t$. These generate a
finite group of symmetries of the normalized graph. Infinitude of
an orbit generated with these symmetries would imply an infinite
normalized walk component, since the enlarged orbit is a finite
union of images of that component.

Here are exact checks outside Lean for words starting on the left
chart. A word found from $t=0$ was tested at both endpoints of the
given start interval. Each intermediate point depends affinely on
$t$, so the disk's convexity verifies the whole interval for that word.
The entries in the last column are switch counts in increasing order of $j$.

| Height displacement | Destination layer | Start interval | Scales $j$ | Switches |
| --- | --- | --- | --- | --- |
| $2W$ | left | $[0,W]$ | | 4 |
| $e^j b$ | left | $[0,e^j(W-b)]$ | $0,1,2,3$ | 6, 48, 266, 1452 |
| $W-e^j a$ | right | $[0,e^j a]$ | $1,2,3$ | 13, 95, 545 |
| $W-e^j c$ | right | $[0,e^{j+1}a]$ | $0,1,2,3$ | 9, 51, 279, 1547 |
| $e^j B_3$ | right | $[0,e^j a]$ | $1,2,3,4$ | 9, 49, 295, 1645 |

In particular, the first row and conjugation realize $t\mapsto W-t$
on either chart modulo the finite symmetries. On the right chart use
coordinate $s=W-t$ in $[0,W]$. In these coordinates the third row is a
reflection $s\mapsto e^j a-s$ with full domain $[0,e^j a]$, starting
on the left chart. The fourth row gives a partial reflection
$s\mapsto e^j c-s$. For $j=1,2$ the full proposed domain
$[0,e^j c]$ fails at its midpoint. The search exhausts the normalized
component there after 190 and 9,188 vertices respectively, without
the prescribed right-layer endpoint. The finite components are
checked exactly.

For a different comparison, take $s\in[0,e^jW]$ with $t=s$ on the
left and $t=K+s$ on the right, where $K=W-e^j(a+c)$. The third row
now realizes $s\mapsto s+e^j c$ from the left to the right on the
full proposed domain for $j=1,2,3$. The fourth row realizes
$s\mapsto s+e^j a$ near $s=0$. The latter move fails at
$s=e^j(W-a)/2$ for $j=1,2$. The exact component sizes there are
206 and 9,033. Searches from the opposite layer and searches for
same-layer $e^j b$ starting near $K$ also found gaps in the proposed
domains.

The table below records further exact midpoint obstructions. For a
triple with shortest length $d$ and scale factor $\lambda$, the start
height is $mW+\lambda(W-d)/2$ and the prescribed terminal height is
$nW+\lambda(W+d)/2$. On each chart the simulated coordinate ranges
over $[0,\lambda W]$. We took both layer choices for the start up to
the symmetry $z\mapsto-\bar z$. The entries are sizes of complete
components omitting the prescribed endpoint.

| Triple | $\lambda$ | Chart offsets checked | $m$ even | $m$ odd |
| --- | --- | --- | ---: | ---: |
| $(a,b,c)$ | $1$ | $m,n\in\{0,1,2\}$ of opposite parity | 14 | 1 |
| $(a',B_3,b)$ | $1$ | $m,n\in\{0,1,2\}$ of the same parity | 14 | 1 |
| $(a,b,c)$ | $e$ | $m,n\in\{0,1,2\}$ of opposite parity | 206 | 98 |
| $(a',B_3,b)$ | $e$ | $m,n\in\{0,1,2\}$ of the same parity | 192 | 104 |
| either | $2$ | $m=n\in\{0,1\}$ | 14 | 1 |
| either | $1-e$ | $m=n\in\{0,1,2\}$ | 14 | 1 |

To reproduce these tests, use the breadth-first search in $\mathbb Z^7$
described above, replacing $u_*$ by the specified start point.
A search from the left starts with a minus sign and one from the
right starts with a plus sign. Within each depth use switch indices
$0,\ldots,6$ in order. If the target height displacement has sine
coefficients $(v_1,v_2,v_3)$, the target lattice vector satisfies
$c_j-c_{7-j}=v_j$ for $j=1,2,3$. The remaining coordinates are
determined by the real displacement and layer. For a same-chart
return, $c_0=0$ and $(c_1+c_6,c_2+c_5,c_3+c_4)=(0,0,0)$.
For left to right they are $c_0=2$ and $(-4,2,-1)$, with all signs
reversed for right to left. Thus the displacement parity is
$(0,0,0)$ on the same chart and $(0,0,1)$ across charts. All the
midpoint tests above use opposite layers except at $\lambda=2,1-e$.
For the folded $c$ test, use start height $e^j c/2$ and displacement
$W-e^j c$ across layers. For the $K$ test, use start height
$e^j(W-a)/2$ and displacement $K+e^j a$ across layers. Starting
heights with rational sine coefficients can be added to the
power basis as linear combinations of
$i B_j=(\zeta^j-\zeta^{-j})/2$. Clear denominators and apply the
same squared norm sign check as for the boundary seed. For the
positive words, a cap of 1,100,000 vertices sufficed to find all
targets in the table from $t=0$.

A wider numerical closure search retained returns to $[0,W]$ or
$[2W,3W]$ on either chart. It projected them to the left chart
on $[0,W]$ using the layer-swapping symmetry and the $2W$
translation. It started on the left chart at the heights
$t=f e^jW$ for $j=0,1,2$ and
$f\in\{0,1/16,1/8,1/4,1/2,3/4,7/8,1\}$, and at
$b,eB_3,ea,ec$ and their halves. It kept one shortest word per
visited vertex, with a cap of 320,000 vertices per start and
2,048 switches per word. The resulting partial maps, their
inverses and the reflection $t\mapsto W-t$ gave 523 map/domain
pairs after merging overlapping intervals. For each pair the
search tested five equally spaced points of the scaled domain,
including endpoints, for the scaled action and its inverse. Each
test allowed up to 96 compositions and 4,400 distinct affine
transforms. Repeated removal of pairs that failed a test left no
family. This search used the full intervals found for the maps.
Restrictions to smaller intervals or returns through additional
charts remain possible.

The successful words realize parts of the abstract interval walk, and
the midpoint obstructions rule out the indicated full-interval
realizations. The [upper-bound proof](seven-upper.md) uses substitutions
between boundary charts. The close-pair proof gives an infinite normalized
component already below the candidate radius. Any comparison that proves
finiteness of all components must use a smaller cutoff.
[Close-pair proof](seven-close-pair.md)

## Projected corrections below the candidate radius

At each reduction for either triple, both longer moves exceed the
reduced width. This follows at critical width from the first cycle
and holds at smaller widths since the width deficit stays constant
throughout the reductions. Each high vertex either is isolated or
has a downward edge of the shortest length. Contracting these
shortest edges takes the component to its reduced component without
creating parallel edges. Since the subcritical reductions eventually
remove all edges, the subcritical components are finite trees.

At the critical width, the contraction and rescaling of a height
$y$ takes the form $(y-s)/e$ with $s$ one of finitely many sums of
subtracted lengths. Use $y/B_1$ in the integral basis
$(1,\theta_1,\theta_1^2-1)$. At each of the two other real embeddings,
$|e_i|>1$, and iteration contracts to a bounded interval. The
physical height remains bounded by $W$. Every integral height
therefore eventually reaches a periodic height. Two heights share a
component exactly when their iterates at a common depth lie in the
same component of the graph on periodic heights. In one direction a
finite path eventually projects entirely to periodic heights. In
the other direction the reduced path lifts through the contractions.

The periodic graph can be enumerated by bounding its conjugate heights
by $\max_s |s_i|/(|e_i|-1)$, where $s$ ranges over subset sums of the
lengths subtracted in a cycle, and using $0\le y\le W$ at the
physical embedding. Interpolating in the three embeddings gives
absolute sine-coefficient bounds $(4,4,5)$ and $(4,5,6)$ respectively.
For either triple the closed interval has seven
periodic heights. The zero height and the three move lengths form
one component, and the three other periodic heights are isolated.
The four components correspond to the four cosets of the move
lattice, determined by the first and third sine-coefficient parities
for the first triple and the first and second for the second.
Using $(0,W)$ instead sends the height $w-m$ down at a reduction
from width $w$ by shortest length $m$. This yields eight periodic
heights for either triple, each isolated in the periodic graph.
The four cosets split into $3,3,1,1$ open-interval components.

For the physical computations, project a normalized vertex $v$ to
$3W/2+\operatorname{Im}(\zeta^k v)$. A correction adds
$\sum_i \delta_i B_i$ with integer $\delta_i$. Its size is
$\sum_i|\delta_i|$. The test requires a single interval component
containing a corrected height for every vertex of the physical walk
or component. At $k=0$, all vertices of the four return paths
through $j=3$, including the seed, pass for both triples with size
at most four at width $W-e^j(W-b)/8$. They also
pass with the seed shifted upward by each of
$f e^j(W-b)/8$ for $f\in\{1,2,3,4,6\}$. To make the finite-width
test, reduce each corrected height until it becomes isolated, and
compare its stopping depth and reduced height. These determine its
component.

The next tests use the shifted seed $u_*+3i e^j(W-b)/8$ at normalized
radius squared $A/4-2^{-p}$. The breadth-first search uses numerical
disk tests with exact comparisons near the cutoff. It exhausts the
physical component in each row. For the first triple a correction
size of four suffices at both widths and all seven rotations in
every row. The last columns describe the second triple.

| $j$ | $p$ | Physical vertices | Second triple at $W-B_1 2^{-p}$ | Second triple at $W-B_1 2^{-(p+4)}$ |
| ---: | ---: | ---: | --- | --- |
| 0 | 8 | 190 | Size four suffices | Size four suffices |
| 1 | 11 | 8,936 | Size eight fails at $k=2,6$ | Size four suffices |
| 2 | 15 | 287,541 | Size eight fails at $k=0$ | Size four suffices |

A stronger test imposes a distance bound $D$ in the interval tree.
For each physical edge, every surviving correction at either endpoint
must have some surviving correction at the other endpoint at distance
at most $D$. To test this, start with all allowed corrections into
one interval component and repeatedly remove corrections that fail an
edge condition. At $k=0$ for the first triple and width
$W-B_1 2^{-p}$, the best component for size-four corrections passes
at $D=1$ for $j=0$ and $D=26$ for $j=1$. For $j=2$ it fails at
$D=90$ and passes at $D=95$. With size-eight corrections the best
component for $j=1$ passes at $D=6$. For $j=2$ every component fails
at $D=64$ with size-eight corrections, even at the wider width
$W-B_1 2^{-19}$.

The two failures at $j=2$, $D=64$ can be checked on connected physical
subgraphs of 827 and 905 vertices respectively. To extract such a
subgraph, record the neighbor and previously removed corrections
responsible for each removal. Follow these dependencies back from
an empty vertex in each tested interval component. Include vertices
that exclude the remaining interval components and connect all the
witnesses by physical search paths. A separate replay checked that
every witness vertex lies strictly inside the smaller disk using
rational enclosures of $\theta_1$. It checked the edges and reran
pruning with direct distance-64 breadth-first searches in the
interval. These are finite checks outside Lean. They leave open a
bound with larger corrections or distances, and the all-scales
statement without the distance restriction.

A universal edge rule that picks from a finite set of corrections
using only height and layer is impossible near the candidate radius.
Put $L=B_1+B_3$. For any two heights $y,y+d\in[-L/2,L/2]$ with
$d=B_1$ or $B_3$, the sum of the horizontal half-widths of their
disk sections is at least $2\sqrt{R^2-L^2/4}$. Near $R=\sqrt A/2$
this is greater than both $|\cos(2\pi/7)|$ and $|\cos(6\pi/7)|$.
Thus each step of the two-length interval walk is the projection
of some disk edge in either layer. Rotation by $B_1$ modulo $L$
gives infinitely many heights by these steps because $B_1/L$ is
irrational. A rule that preserves the target component along
every realizable edge would send this walk to infinitely many
corrected heights in a single subcritical interval component.
An edge rule must use the transverse coordinate or additional
state.

## Bounds and a test of the boundary seed

Lean proves that the origin orbit at $g(7)=|2-\zeta|$ is finite by enclosing it in
rotation cycles from a regular polygon and its central reflection in the intersection
of the disks. The branching-bound equality criterion then gives $g(7)<\mathrm{criticalRadius}(7)$.
[Finite orbit and strict bound](../../TDCSG/CriticalRadius/LensCycles.lean) · [Equality criterion](../../TDCSG/CriticalRadius/LensBranch.lean)

The exact orbit engine counts 155 points and 28 disk tests on the boundary.
It gives $27-16\theta_1+10\theta_2$ as the next squared radius where the origin
orbit grows.

A cut-set certificate gives an all-seed lower bound at
$r=1.615$. The generator found 79,876 circles and 113,412 maximal arcs and
the separate, float-free checker accepted the certificate. The
[certificate theorem](../certificates.md#1-the-statement-being-certified)
implies finiteness at this radius and below. Together with
[attainment](../../TDCSG/CriticalRadius/Attainment.lean), this gives
$1.615<\mathrm{criticalRadius}(7)$. The certificate was checked outside the
Lean kernel.

An exact integer-interval cover gives the stronger all-seed bound
$1.62<\mathrm{criticalRadius}(7)$. The cover checks were run outside Lean.
Lean proves the finite-set and ball-cover criteria that give finiteness
and the strict lower bound. The exact critical radius remains open.
[Cover computation](seven-induction.md#finite-covers-for-the-cutoff) · [Lean criteria](../../TDCSG/CriticalRadius/BallCover.lean)

For the boundary seed $x$ above, the exact search exhausts the orbit at
$r=1.623$ after 97,982 points. The same seed reaches the cap of 600,000 at
$r=1.623574$ (the published estimate), $r=1.623577$, and $r=\sqrt A$. These caps
give lower bounds on orbit size. The close-pair proof gives the group-wide
upper bound $1.623576492$. The sharp all-seed lower bound remains open.
[Close-pair proof](seven-close-pair.md)

## Reproduction

Use the local `tdcsg-orbit` executable. The first command reproduces the
155-point orbit and the sweep reproduces the first two jumps and confirms the
number of entering pairs. The two filtered orbit listings give a
representative entering point at each jump, without its displacement. Add
$1$ to each point and calculate its norm by $v\overline v$ modulo $\Phi_7$.

```sh
B=.lake/build/bin/tdcsg-orbit
$B orbit -n 7 --r2 touch --cap 100000 --no-conj
$B thresholds -n 7 --cap 1800000 --max-steps 25 --format lines
$B orbit -n 7 --r2 re:187,-150,-6 --cap 10000 --no-conj --format lines --conj-points |
  awk -F '\t' '$1 == "point" && $4 == "9,4,6,10,-3,16"'
$B orbit -n 7 --r2 re:5357,-3276,2852 --cap 350000 --no-conj --format lines --conj-points |
  awk -F '\t' '$1 == "point" && $4 == "49,26,10,54,2,55"'
$B certify -n 7 --r 1.615 --max-pieces 500000 --max-circles 150000 --out .lake/seven-1615.cert
$B check-certificate .lake/seven-1615.cert
$B orbit -n 7 --r2 re:115/4,-57/4,75/4 --start pow:1,-5,3,-6,3,-3 --scale 2 --cap 600000 --no-conj
```

## Boundary contacts at the candidate radius

Let $R=\sqrt A$ be the physical candidate radius, $\zeta=\exp(-2\pi i/7)$, and
$\theta=\zeta+\bar\zeta$. Put $K=\mathbb Q(\zeta)$ and
$O=\mathbb Z[\zeta]$. If $p\in K$ and $a\in O$ satisfy
$|p|=|p-2a|=R$, then $a=0$. In particular a circle of radius $R$
contains at most two points of any translate of $2O$. To obtain this
consequence, translate one of three proposed points to zero. All three
translated points now belong to $K$, so their circumcenter lies in $K$
by the circumcenter formula and closure under complex conjugation.
[Lean proof](../../TDCSG/CriticalRadius/SevenContacts.lean)

For the double-contact proof, write $m=|a|^2$ and
$f=4R^2=75\theta^2-57\theta-35$. Over both $\mathbb Z$ and
$\mathbb Q$, powers of $\zeta$ reduce to $u+v\zeta$ with coefficients
in the real subalgebra, using $\zeta^2=\theta\zeta-1$. The cubic
$X^3+X^2-2X-1$ then reduces every real coefficient to a quadratic.
In particular $m=u^2+\theta uv+v^2$ is an integer quadratic in
$\theta$. Equal distances give
$\overline{(p-a)\bar a}=-(p-a)\bar a$, so
$y=2(\zeta-\bar\zeta)(p-a)\bar a$ is real and satisfies
$$
y^2=(f-4m)m(4-\theta^2).
$$
Averaging an expression $u+v\zeta$ with its conjugate expresses
$y$ as a rational quadratic in $\theta$.

The cubic is irreducible over $\mathbb Q$ by the rational root theorem.
The squared identity therefore holds at all three real roots, and
$m$ is nonzero at each if $a\ne 0$. The roots lie in $(-2,2)$ and
$f$ is positive at each. The identity implies $0<m\le f/4$ there.
Each conjugate of $y$ is integral since its square is integral.
Their sum and product are rational by symmetry and hence integers.
The arithmetic obstruction checks a finite box of integer coefficients
of $m$ using exact interval bounds at the three roots. A square norm
leaves a single triple of symmetric coefficients for the radicand, for
which the trace equation has no solution modulo thirteen.
[Arithmetic obstruction](../../TDCSG/CriticalRadius/SevenBox.lean)

The candidate has $R^2\in K$ by the formula for $f$. If $R=r_c(7)$, a finite
coset cover by any subgroup with a proper integer height would give
two distinct contacts at radius $R$ with a center in $K$ after translating one contact
to zero. This contradicts the double-contact obstruction. The result allows arbitrary
complex coset representatives and subgroup elements.
[Field-valued contacts](../critical-radius/strip-persistence.md#two-critical-contacts-with-a-center-in-the-rotation-field)

An infinite-range normalized switch walk exists at $r_c(7)$ by attainment
and the switch-walk equivalence. The conditional coset exclusions above are
vacuous because $r_c(7)<R$. At $R$ an injective normalized switch walk exists
with its centers in finitely many cosets of a subgroup with a proper integer
height. Its existence follows from the general theorem for radii above the
critical radius, with subgroup density unspecified.
[Lean contact obstruction](../../TDCSG/CriticalRadius/SevenContacts.lean) ·
[Lean consequences at the candidate](../../TDCSG/CriticalRadius/SevenConsequences.lean)

The first-return tests reduce the full folded walk to three partial
involutions on an intersection of disks and give exact failures of proposed
lifts near the candidate contacts. [First-return tests](seven-induction.md)
