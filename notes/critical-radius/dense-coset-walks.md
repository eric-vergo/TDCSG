# Dense coset walks for matching disk orders

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Lean proves that a dense coset walk exists at some radius exactly for matching
orders $n=7,9,11$ and $n\ge13$. At all these orders, two distinct cosets suffice
at physical radius $13$. At order seven, the exact threshold for at most two
cosets is $2\sqrt 2$. The close-pair construction gives a finite dense coset
cover at radius $1.623576492$, where every such cover requires at least four
distinct cosets. At any radius admitting such a walk, one physical orbit
closure contains an open ball, and every point in that closure has an
infinite orbit. At the critical radius, a dense coset walk would make
that radius the minimum admitting a finitely isolated point in an
infinite orbit, and hence algebraic. Existence at that endpoint remains
open at the orders admitting dense coset walks.
[Lean classification](../../TDCSG/CriticalRadius/DenseCosetOrders.lean) ·
[Order-seven transfer](../../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Exact order-seven two-coset threshold](../order-seven/seven-two-cosets.md) ·
[Orbit closure theorem](../../TDCSG/CriticalRadius/DenseCosetInterior.lean) ·
[Critical finite isolation](../../TDCSG/Family/DenseIsolation.lean)

## The cover and its order classification

For $n>0$, write $q=\exp(-2\pi i/n)$. A normalized switch walk at radius $r$
has a phase $p$, pulled-back centres $a_i$ of infinite range and physical
centres $c_i\in\{-1,1\}$. For some $k_i\ge0$ at each step it satisfies
$$
|p-a_i|\le r,\qquad q^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i.
$$
The walk is a dense coset walk if the $a_i$ lie in finitely many translates
of one dense additive subgroup $H\le\mathbb C$ with a proper integer height.
This means that there is a homomorphism $h:H\to\mathbb Z$ and that jointly
bounding $|z|$ and $|h(z)|$ leaves only finitely many $z\in H$.
The same walk and cover work at every larger radius.
[Lean definition and monotonicity](../../TDCSG/CriticalRadius/DenseCosetOrders.lean) ·
[Switch-walk equivalence](../../TDCSG/CriticalRadius/SwitchWalk.lean)

Orders $0,1,2,3,4,6$ have no infinite-range switch walk at any radius. At the four
quartic orders $5,8,10,12$, a finite cover would put infinitely many bounded
walk centres in one dense proper-height coset. Subtracting one of those
centres places them in $H\cap K$ for $K=\mathbb Q(q)$, since all switch
increments lie in $2\mathbb Z[q]$. Such an intersection has three
rationally independent vectors, two noncollinear in the kernel of the
height and one of nonzero height. The rational span of these vectors and
its multiple by the irrational real $q+q^{-1}\in K$ intersect only at zero.
An intersection would give an irrational real ratio between elements of
$H$ after clearing denominators, which proper height and density forbid.
This would make $[K:\mathbb Q]\ge6$. The construction below handles all
orders with $[K:\mathbb Q]=\varphi(n)>4$, which are exactly $7,9,11$ and
$13$ and higher.
[Quartic obstruction](../../TDCSG/CriticalRadius/QuarticCosets.lean) ·
[Dense proper-height subgroups](../../TDCSG/CriticalRadius/DenseHeight.lean) ·
[Orders admitting infinite groups](../../TDCSG/CriticalRadius/Nonempty.lean)

## Two distinct cosets at radius 13

Take the rotation differences
$$
v=2(1-q),\qquad w=2(1-q^{-1}),\qquad d=2(1-q^3).
$$
The ratio $w/v=-q^{-1}$ is nonreal, so $v,w$ form a real basis of the plane.
For the real trace $\tau=q+q^{-1}$, the coordinates of $d$ in that basis are
$\alpha=\tau(\tau+1)$ and $\beta=\tau+1$. A rational relation
$i\alpha+j\beta=k$, after multiplication by $q^2$, gives
$$
i+(i+j)q+(2i+j-k)q^2+(i+j)q^3+iq^4=0.
$$
The powers $1,q,q^2,q^3,q^4$ are rationally independent when
$\varphi(n)>4$. Thus $1,\alpha,\beta$ are rationally independent and $d$
has infinite order modulo $\mathbb Zv+\mathbb Zw$.

The subgroup $H=\mathbb Zv+\mathbb Zw+\mathbb Zd$ has a proper height
$h(iv+jw+kd)=k$. The coefficients are unique. For each bounded $k$, the
vectors $iv+jw$ in a bounded disk belong to a finite subset of a lattice.
To see density, reduce the nonnegative multiples of $d$ modulo that
lattice to get infinitely many distinct points in a bounded parallelogram.
Their differences accumulate at zero. The closure of $H$ therefore
contains a real line. If the closure were proper, projecting to a normal
of that line would give a discrete cyclic subgroup of $\mathbb R$. If the
projections of $v,w,d$ are $i,j,k$ times its generator, they obey
$i\alpha+j\beta=k$. Independence forces all three projections to vanish,
which contradicts the nonparallel basis. Thus $H$ is dense.

The cosets $H$ and $2+H$ are distinct. If $2\in H$, the group would also
contain $4-v-w=2\tau$, giving a pair with the irrational real ratio
$\tau$. The same dense proper-height obstruction used at quartic orders
excludes that ratio.
[Rotation differences, density and height](../../TDCSG/CriticalRadius/DenseGenerators.lean) ·
[Distinct cosets](../../TDCSG/CriticalRadius/DenseCosetOrders.lean)

For a displacement $u=2(1-q^k)$ among $v,w,d$, the switches through the
two cosets are
$$
(x,-1)\longrightarrow(x+2,1)\longrightarrow(x+u,-1).
$$
The exponents in the switch equation are $0$ and $-k$ modulo $n$. The
same path works in reverse for a negative displacement. At phase $1$,
the two left vertices and the right vertex pass the radius $13$ tests
whenever both $x$ and $x+u$ have norm at most $12$.

Here is why the component of $(0,-1)$ is infinite within that bound.
For real coefficients $(a,b,c)$ with $av+bw+cd=x$, follow the segment
of coefficients $(ta,tb,tc)$ for $0\le t\le1$. Round each coordinate
within distance one. Every rounded sum stays within
$\|v\|+\|w\|+\|d\|\le12$ of $tx$. At a fixed parameter all such
roundings are joined by changing one integer at a time. Their
reachability is therefore locally constant along the segment. Apply
this at $x=0$ with coefficients $(-k\alpha,-k\beta,k)$. The resulting
rounded endpoints as $k$ ranges over the nonnegative integers are
distinct by the infinite order of $d$ modulo the two sides. Thus
infinitely many left vertices are reachable. Finite branching gives an
injective ray from $(0,-1)$, with the physical centre alternating and
determining which coset holds the pulled-back centre.
[Bounded rounding paths](../../TDCSG/ForMathlib/BoundedSteps.lean) ·
[Two-coset switch walk](../../TDCSG/CriticalRadius/DenseCosetOrders.lean)

## Restricted orbits and scaled copies

An equivalent witness is an infinite physical orbit restricted to a set $S$
covered by finitely many dense proper-height cosets. Each turn in a restricted
orbit must be valid and stay in $S$. The cosets in this formulation may use
different subgroups. Starting from a walk, evaluate its vertices at
$x_i=c_i+p-a_i$. Each switch can be realized by at most $n$ turns, first
about one disk centre and then undoing turns about the other. All intermediate
points lie in finitely many global rotation images of the evaluations. These
images preserve the coset-cover property because nonzero complex affine maps
preserve density and transport proper height.

Starting from a restricted orbit, the pulled-back centres lie in finitely
many affine images of $S$. The affine maps use the two disk centres and the
finitely many rotation factors. The finite-family coset theorem extracts a
walk at the same radius covered by finitely many translates of one of the
subgroups in those images.
[Equivalence with restricted orbits](../../TDCSG/CriticalRadius/RestrictedCosets.lean) ·
[Finite-family coset theorem](../../TDCSG/CriticalRadius/FamilyCosetCover.lean)

Suppose $C\ne0$ and a permutation in the radius-$r$ group implements the
model right disk generator at radius $R$ on the scaled model right disk.
Conjugation by negation gives a permutation implementing the scaled left
generator. Fix a target rotation word for each permutation. Starting with
an infinite restricted orbit in $S$ at radius $R$, the words simulate
each active turn at scale $C$. Intermediate points belong to the union of
the images of $CS$ under bounded-length sequences of global rotations, since
each individual disk turn acts by a rotation or fixes the point. That union
has a finite cover by dense proper-height cosets. The infinite restricted
orbit thus gives a dense coset walk at $r$. The scale factor may be any
nonzero complex number.
[Scaled-copy theorem](../../TDCSG/CriticalRadius/DenseCosetCopy.lean)

At order seven, the same pair of certified folded words implements these
scaled generators in two transfers, from radius $13$ to $1.62361$ and
then to $1.623576492$. The radius margin is
$(1+R)(0.000000665/1.5636)\le r/2-0.81178713$ in each transfer. The
result at $1.623576492$ gives a finite cover. At the larger original
candidate radius, $1.62357803128285\ldots$, the same witness works by
monotonicity.
[Close-pair certificate and margins](../order-seven/seven-close-pair.md) ·
[Lean order-seven theorems](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

## Interior and the critical endpoint

Let $F$ be the closure of the pulled-back centres in a dense coset walk
at radius $r$. Lift the walk to the coset graph with integer height.
Properness gives finitely many vertices with bounded height and bounded
centre, so the walk reaches arbitrarily high vertices after a choice of
height sign. Translation by a subgroup element preserves edges and
changes the height by that element's height. Density and properness
supply translations with arbitrarily large positive rise that
approximate any chosen small complex shift.

For a shift of large rise chosen this way, take a walk prefix reaching
above that rise and take its last entrance at or above the rise.
The height overshoot is bounded by the largest upward step. Subtracting
the translation therefore places the entrance in a fixed height strip.
Its centre stays within distance $r+2$ of $p$ when the translations
approximate points in the unit ball to within one. Properness gives
only finitely many possible translated entrance vertices. Each shift
then lies in a translate of $F$ by the negative of one of those
centres. Their union is closed and covers the unit ball. At least one
translate has nonempty interior, since finitely many closed sets with
empty interior have a union with empty interior.

The evaluations $c_i+p-a_i$ all belong to the physical orbit of
$c_0+p-a_0$. The two possible disk centres give a cover of $F$ by two
affine images of that physical orbit closure, so this closure also has
nonempty interior. At fixed radius, seeds with finite orbits form an
open set. Every point in the closure of this infinite orbit therefore
has an infinite orbit. In particular, at order seven and radius
$1.623576492$ there is an open ball in the closure of one orbit, all
of whose points have infinite orbits.
[Interior and the order-seven ball](../../TDCSG/CriticalRadius/DenseCosetInterior.lean) ·
[Closedness of infinite-orbit seeds](../../TDCSG/CriticalRadius/Attainment.lean)

At $r_c(n)$ the same interior conclusion would hold and strip
persistence would force three contacts on one circle of radius $r_c(n)$.
The contact centres have pairwise differences in $2\mathbb Z[q]$ because
their paths start at a common source of the underlying graph. Taking a
contact as the origin gives a circumcentre in $K=\mathbb Q(q)$ and
$r_c(n)^2\in K$, hence $r_c(n)$ is algebraic. Strip persistence also
yields finitely many reachable boundary contacts that isolate a phase with
unbounded reach.
The corresponding physical point is finitely isolated and has an infinite
orbit, so $r_c(n)$ is the minimum of $J_n$. Excluding interior for all
critical orbit closures would exclude dense coset walks there.
[Critical endpoint in Lean](../../TDCSG/CriticalRadius/DenseCosetOrders.lean) ·
[Strip contacts and degree](strip-persistence.md#three-critical-contacts-for-a-dense-subgroup) ·
[Finite isolation from a dense walk](../../TDCSG/Family/DenseIsolation.lean) ·
[Isolation radii and the definition of $J_n$](isolation-radii.md)

## The exact order-seven two-coset threshold

An infinite-range order-seven switch walk with a dense proper-height cover
by at most two cosets exists exactly when $r\ge 2\sqrt 2$. Every finite
cover of an infinite-range switch walk by cosets of such a subgroup below
this radius requires at least three translates. The bound follows by
normalizing the ray to four lattice directions and using the exact covering
radius of the resulting lattice lens.
[Proof and lattice construction](../order-seven/seven-two-cosets.md) ·
[Lean threshold theorem](../../TDCSG/CriticalRadius/SevenTwoCosetThreshold.lean)

## Four cosets up to radius 1.7

At physical radii $r\le1.7$, an infinite-range alternating switch walk
covered by finitely many cosets of a dense subgroup with a proper integer
height uses all seven directions. Every finite cover of an infinite-range
switch walk in this radius range has at least four translates. This applies
at $r_c(7)$, at the certified close-pair radius $1.623576492$, and at the
original candidate radius. The close-pair construction supplies finite
dense coset covers at the latter two radii.
[Directions and the rank argument](../order-seven/seven-two-cosets.md#four-translates-and-all-seven-directions) ·
[Lean four-coset theorem](../../TDCSG/CriticalRadius/SevenThreeCosets.lean) ·
[Finite covers at both certified radii](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

## The projection obstruction for two cosets

Write $\zeta=\exp(2\pi i/7)$. A separate projection argument rules out
a two-coset cover at every physical radius
$r\le |1-\zeta^3|=2\sin(3\pi/7)$.
[Lean projection obstruction](../../TDCSG/CriticalRadius/SevenTwoCosets.lean)

Suppose the walk is covered by $b_0+H$ and $b_1+H$. Extract an injective
ray on its visited pairs $(a_i,c_i)$. Its evaluations $c_i+p-a_i$ belong to
one physical orbit, which meets each boundary circle in finitely many
points. Each evaluation and physical centre determine the pair uniquely.
Only finitely many pairs of the ray lie on the boundary, so a tail has
$|p-a_i|<r$ at every vertex. The labels $c_i\in\{-1,1\}$ alternate. Reducing
each direction index $k_i$ modulo seven gives
$$
a_{i+1}-a_i=(c_{i+1}-c_i)\zeta^{k_i}.
$$
Each $2\zeta^{k_i}$ belongs to $H+\mathbb Z(b_1-b_0)$, since the
difference of representatives is zero or $\pm(b_1-b_0)$. Lifting an
expression $z+m(b_1-b_0)$ to the coordinates
$(z+m(b_1-b_0),h(z),m)$ gives a discrete subgroup of the four-dimensional
real space $\mathbb C\times\mathbb R^2$. Properness makes the lifts in a
bounded neighborhood of zero finite. Five distinct seventh roots would
give five rationally independent lifts. This exceeds the rank bound for
a discrete subgroup of that real space, so at most four directions occur.
[Finite orbit intersections with circles](../../TDCSG/CriticalRadius/OrbitSphere.lean) ·
[Rank bound](../../TDCSG/CriticalRadius/SevenDirections.lean)

Successive indices are distinct because repeating one retraces an edge.
Two switches with indices differing by $\pm3$ would displace the centres
by the full diameter of the disk at the endpoint radius, or more than its
diameter below that radius. Strict activity excludes this in both cases.
Three switches of the form $x,y,x$ with $x-y=\pm2$ give an alternating sum
of norm greater than $2$, which also exceeds the allowed radius for the
alternating sum. Lean checks all subsets of at most four indices. In each
case the indices that can appear as the middle of a permitted triple
project onto at most two real values $s,t$ for a suitable nonzero
projection $F(z)=\operatorname{Re}(Uz)$.
[Direction geometry](../../TDCSG/CriticalRadius/SevenDirectionGeometry.lean)

For $i\ge1$, the corrected projection $F(a_i)-s\operatorname{Re}(c_i)$
changes at each step by an integer multiple of $t-s$. Thus $F(a_i)$
belongs to two translates of $(t-s)\mathbb Z$, with the initial term
possibly adding one point. This is a closed countable subset of the real
line. Since $F$ is continuous and open, the centre closure has empty
interior. The ray retains the dense coset cover, whose interior theorem
gives a contradiction.
[Lean projection argument](../../TDCSG/CriticalRadius/SevenTwoCosets.lean)

## Algebraic slice walks

An algebraic slice walk confines its pulled-back centres to finitely many
parallel lines with algebraic direction and signed offsets relative to its
phase. A dense coset walk has interior in the closure of its pulled-back
centres, so no finite family of lines can support that walk. In fact, each
line meets its range in only finitely many points. An infinite bounded
intersection in one coset, translated into $H$, would contradict the
dense proper-height intersection theorem. The two kinds of witness can
exist at the same radius, as they do at $1.623576492$ for order seven.
Algebraic slice walks occur at the exact quartic critical radii and
give open segments of infinite-orbit seeds there. Dense coset walks are
excluded at those orders.
[Algebraic slice walks](interval-slices.md) ·
[Dense subgroup intersections](../../TDCSG/CriticalRadius/DenseHeight.lean)
