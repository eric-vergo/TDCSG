# Crossing components at a universal overlap maximum

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Result and proof status

Use centers $-1,1$, an admissible pair $m,n$, $N=\operatorname{lcm}(m,n)$,
$H=\mathbb Q(\zeta_N)$, $P=H\cap\mathbb R$ and $d=[P:\mathbb Q]$.
Write $U$ for the first common radius making every seed in the
nonempty closed overlap infinite. Put $\ell(p)=\max(|p+1|,|p-1|)$
and let $f(p)$ be the least common radius giving $p$ an infinite
closed orbit.

**Written theorem.** Suppose $U^2\notin P$. Take a minimal compact
set of lifted maximizing seeds as in [Critical orbit measure](critical-orbit-dimension.md#perfect-sets-and-translation-returns-written-proof),
with the core chosen as below. If $d=2$ and this set lies in finitely
many parallel lines in slope-normalized coordinates, then $U^2$
has degree **two** over $P$ and is **smaller** than its other conjugate
over $P$. In particular the rational degree of $U$ is at most eight.
For $d=2$ and transcendental $U$, every nonempty relatively open
piece in any occupied sheet must be Zariski dense, meaning that no
nonzero real polynomial vanishes on it. This leaves the dense case
open. It gives no algebraicity conclusion for the first minimum.

The same conditional degree and conjugate conclusions hold for any
$d$ if the scalar increments of the bounded returns below have
rational rank at most two. The bound on the rational degree is then
$4d$. For $d=2$ the rank bound is automatic.

Three parts have Lean proofs in `TDCSG.CriticalRadius.StripMarker`.

* [StripMarker](../../TDCSG/CriticalRadius/StripMarker.lean) proves
  `Chain.finite_component`, `Chain.finite_of_infinite_defects`
  and `infinite_of_full` for partial bijections on finite labels.
* [StripMarkerLift](../../TDCSG/CriticalRadius/StripMarkerLift.lean)
  proves `comparison`, `chain_of_comparison`, `finite_lift` and
  `Chain.finite_lift_of_infinite_defects`. The hypotheses expose the
  component maps, finite excursions and their possible endpoints.
* [StripMarkerGap](../../TDCSG/CriticalRadius/StripMarkerGap.lean)
  proves `gap_of_opposing` for the exact displaced line and radius,
  and `exists_gap_direction` for transcendental radius and any set
  of algebraic centers. The direction uses
  [LineContacts](../../TDCSG/CriticalRadius/LineContacts.lean).

The [downstream checks](../../scripts/critical-radius/StripMarker.lean) cover one
and two missing edges at width one, full links swapping two labels
and the exact gap above the intersection of two circles.

The passage from disk motion to these hypotheses, recurrence,
the defect limit and the relative degree argument are written proofs.
The proof below obtains the opposite contact without a disjoint-path
theorem. The [independent review](referee-report-random-strip.md)
checks the hypotheses of the strip reduction and both perturbations.

## The extremum and a uniform return bound

[OverlapMono](../../TDCSG/Supercritical/OverlapMono.lean)
gives universal closed infinitude at $U$ by `allInfinite_overlap_iff`.
[FixedLens](../../TDCSG/CriticalRadius/FixedLens.lean) gives
attainment at each seed by `infinite_iff`, continuity by
`lipschitz_value` and a seed with $f=U$ and $\ell\le A$ by
`thresholds`, where $A$ is the fixed lens radius. We have $A<U$
by `radius_le` and [the field test](../../TDCSG/CriticalRadius/OrbitDimensionLens.lean)
$A^2\in P$. Every seed with $\ell<U$ has infinite strict orbit
at $U$ by [OrbitDimensionStrict](../../TDCSG/CriticalRadius/OrbitDimensionStrict.lean),
`sq_mem_of_finite`, since all nearby seeds have infinite closed
orbit. Its `value_eq` preserves $f=U$ along strict words starting
at a maximizer. A strict word uses only active letters with strict
tests. A block is a nonidentity power of one rotation, tested at
its source. Reversing a block at its target preserves this test.

On the open overlap connect sites by such blocks. An infinite
strict orbit starting there has infinitely many reachable vertices
in this graph. Each change of center occurs inside the overlap and
the remaining one-center cycles through a finite list would be finite.
The same argument works for closed motion on the closed overlap.
From the initial vertex take a geodesic ray by finite branching,
using shortest paths to arbitrarily distant vertices. Successive
blocks alternate centers since two consecutive powers of one
rotation could be combined.

There are $R_0<U$ and an integer $B\ge1$ such that every $B$
consecutive vertices on any of these rays at $U$ include a visit
to $\ell<R_0$. Otherwise take increasingly long simple alternating
segments uniformly approaching $\ell=U$. On a fixed finite prefix,
pass to constant labels and a convergent initial point. Each
limiting internal vertex is a double-rim corner or has a neighboring
turn about the closer center. In the latter case the neighbor has
the same closer distance and is also on the boundary, so the two
sites coincide or are complex conjugates. A nontrivial rotation
fixes only its center. Mapping a site to its conjugate constrains
it to one line through the center, meeting the rims in finitely
many points. Thus the internal vertices lie in a finite list
independent of the chosen prefix length. Take more internal vertices
than $N$ times its cardinality. Two limiting sites agree with the
same prefix slope, so the two affine maps agree identically. The
approximating paths also repeat a vertex, a contradiction.

## Why whole segments are available

Choose $\max(A,R_0)<R<U$. In the compact nonempty set
$\{f=U,\ \ell\le R\}\times\mu_N$ take a minimal nonempty compact
subset $K$ preserved by every strict word at $U$ ending at $\ell<R$.
A word of slope $q$ sends $(p,s)$ to $(wp,qs)$. Nested compact
intersections give existence. These domains are open, including at
sources with $\ell=R$. Each forward orbit is dense by invariance
of its closure. It is infinite by the return bound. Its accumulation
set is nonempty and invariant by local injectivity, so $K$ has
no isolated points.

Write $z=s^{-1}p$. Between fixed sheets words act by translations
in $H$. If a polynomial vanishes on a relatively open piece,
some irreducible real factor vanishes on a smaller open piece.
There is a nonzero same-sheet translation returning a still smaller
piece into it, by density and absence of isolated points. The factor
and its translate have infinitely many common zeros, hence a common
factor by elimination. Irreducibility and the highest homogeneous
part give equality. Periodicity makes the polynomial independent
of that direction. A real zero and irreducibility then give a line.
A finite subcover by domains mapping into the piece gives parallel
lines for all of $K$. Conversely a finite line cover gives a line
piece. We may therefore take their direction $t\in H\setminus\{0\}$
even if none was specified.

Keep a separate state $j$ for each occupied line in each sheet $s_j$,
merging duplicates on the same sheet only. Distinct states are
separated on $K$. By dense returns from one $z_0$, write the lines
as $z_0+b_j+t\mathbb R$ with $b_j\in H$. For a word translating by
$v$ from state $j$ to $k$, the scalar increment is
$$
 \delta=(b_j+v-b_k)/t\in P.
$$
Use all strict words of one to $B$ blocks between points of $K$
with both entries $\ell<R$. This is a finite list of word and
state triples. Its increments generate an additive group $G$
of rational rank at most $d$. Assume rank at most two from here on.
Visits along a ray give infinitely many distinct lifted vertices,
with bounded scalar coordinates and increments from this list.
A finitely generated subgroup of rank at most one is discrete,
so the rank is exactly two. Write $G=g(\mathbb Z+\theta\mathbb Z)$
with $g>0$, $g,\theta\in P$ and $\theta$ irrational.

After dropping a prefix, ray visits have scalar coordinates
$u_*+g(a_i+b_i'\theta)$ with $a_i,b_i'\in\mathbb Z$. The $b_i'$
have bounded jumps and are unbounded in at least one sign, by
bounded physical coordinates and finitely many states. Every large
integer $b$ in that direction lies a bounded distance from some
$b_i'$. The points $u_*+g(\{b\theta\})$ are dense in
$[u_*,u_*+g]$. Each differs from the corresponding visit by one
of finitely many values because both the physical difference and
the integer height difference are bounded. Thus finitely many
translates of the compact scalar sections of $K$ cover this interval.
Some section contains an interval.

Choose an open subinterval strictly inside $\ell<R$. Every point
of $K$ maps into it by a strict word. Invert this word on the
subinterval. For a source strictly inside $\ell<R$, all sufficiently
nearby points on its line thus belong to $K$, since the inverse
ends strictly inside too. Each occupied line has such an interior
point by perfection and strict convexity of the lens. Its section
is both open and closed in the open clipped interval, hence fills
it. Closedness adds both ends. This is the required **whole segment**
property.

## A strip with explicit states and tests

Put $\omega=\zeta_N-\overline{\zeta_N}$, $\kappa=|\omega|^2>0$.
Use the basis $1,\omega$ of $H$ over $P$. For one common $h\in\mathbb R$
the lines have coordinates
$$
 z=b_j+t(\xi+\omega h),\qquad p=s_j z.
$$
A phase $\tau\in\mathbb R/\mathbb Z$ indexes candidate vertices
$(j,a,b)$ with $\xi=g(a+b\theta+\tau)$, $a,b\in\mathbb Z$.
A change of local phase representative shifts $a$ by the opposite
integer. At fixed phase the encoding in each state is injective.
Physical points have at most as many labels as states.

Take $R_0<L<R$, with the exclusions below. Keep only $\ell(p)<L$.
For true radius $r$ use **all** words of one to $B$ blocks passing
their strict radius-$r$ tests and ending in this open core. Require
the target sheet and line to match, and $\delta\in G$. Add the
unique integer pair representing $\delta/g$ to $(a,b)$. Reverse
words give the reverse edges. There is no first-return test.
Call any successful word failing a match or the group condition
an exit. At $(h,U)$ exits cannot occur, by the whole segments,
invariance and the definition of $G$. These match rules are
independent of a common change of $h$.

In any finite range of heights $b$, only finitely many $a$ can
contribute, locally uniformly in phase and height parameter.
Indeed $\ell<L$ bounds $|a+b\theta+\tau|$ uniformly. Keep a
margin in these finite candidate lists and relabel at phase seams.
For every candidate include both source core tests, every block
test and both final core tests, even for words with unlisted targets.
After pulling back and subtracting the fixed displacements, the
squared distances in a common phase variable $X=g\tau$ have form
$$
 D_{a,c}(X,h)=|t|^2\big((X-a)^2+\kappa(h-c)^2\big),\qquad a,c\in P.
$$
Here $a,c$ denote center coordinates. Pullback through the sheet
and the prefix only multiplies by roots of unity and translates
by elements of $H$. The offsets $b_j$ and $g(a+b\theta)$ likewise
belong to $H$. This applies even to unrelated vertices in one slab.

Choose $L$ avoiding artificial tangencies, artificial equalities
at any true equality, and simultaneous artificial equalities of
distinct quadratics in $X$ at fixed $h$. Only countably many values
are forbidden. Each true quadratic hits $U^2$ at most twice,
two distinct artificial quadratics have at most one intersection,
and each has one minimum. Identical quadratics at fixed $h$ have
the same derivative in $X$. Some line meets $\ell<L$ by the
uniform return bound, so every phase has vertices by irrationality.

Group $J$ consecutive heights as one layer, where $J\ge1$ bounds
the absolute integer height change for every possible matched word
with $\delta\in G$. Edges change layer by at most one. Reindexing
by a layer adds $J\theta$ to phase. A phase is regular if no listed
test anywhere is tied. This excludes a countable set and is invariant
under layer shifts. A finite slab consists of consecutive whole
layers with the induced graph. Each regular slab occurs on an open
phase interval, hence recurs with bounded gaps in both directions
on every strip. Indeed irrational rotation has dense forward and
backward orbits, and finitely many translates of any open interval
cover the phase circle.

At the base every vertex has infinite component. Start a strict
geodesic at the actual point with that sheet and compress visits
to $\ell<L$. The bound $B$ applies starting immediately after the
initial vertex, and every return stays on the list. Conversely an
infinite component gives infinitely many physical sites by bounded
multiplicity. At unchanged $h$ and any $L<r<U$ every component
is finite, since the whole segment property puts its seed at $f=U$
and every strict path at $r$ is also a closed path there.

## Crossing components and finite excursions

Among all regular base slabs of at least two layers let $c$ be
the minimum number of connected components meeting both end layers.
It is positive. A regularly recurring slab with no crossing would
confine every component between two of its copies, contradicting
infinitude. A traversal must contain a crossing inside the slab
by cutting at the first visit to its far end and the last prior
visit to its near end.

Fix a witnessing slab as marker. Choose open phase intervals
$I_0,I_1$ with $\overline{I_0}\subset I_1$ and $\overline{I_1}$
inside an interval where all its decisions have strict slack and
the graph is fixed in local labels. Choose $I_1$ short enough
that successive visits give disjoint markers separated by at least
one layer. This excludes only finitely many short return shifts.
Both selections have bounded gaps, uniformly in the starting phase.
The marker survives unchanged on $\overline{I_1}$ for all sufficiently
small perturbations.

For any two disjoint marker copies in a regular base strip take
the slab including both full markers. Each of its at least $c$
crossing components contains a crossing component of each end
marker. Label the latter by $1,\ldots,c$ on each side. The two
maps to components in the larger slab have at least $c$ distinct
common images. Both are injective and their images agree. Thus
connectivity in this slab pairs the labels bijectively. In any
subgraph keeping both markers unchanged, no two different labels
on the same side can merge and the remaining connections form
a partial bijection.

Select a bi-infinite sequence of separated markers with this
comparison for consecutive pairs. Tag **all vertices** in their
crossing components by marker index and label. Between successive
tagged visits an excursion can use only the two neighboring gaps
of the initial marker and the adjoining markers. An untagged path
cannot cross a marker since it would then contain a crossing
component's vertices. A component internal to a marker touching
only one end can return only to that same side. Thus an excursion
between tags either stays inside a marker or uses just one gap
and its two markers. Its endpoints have the same tag or are linked
by the corresponding partial bijection. Excursions from any fixed
tag have only finitely many possible vertices, since the neighboring
slabs are finite. Splitting a path at tagged visits now shows a
finite component of tags lifts to a finite component of the strip.

If every link is full, following successors yields infinitely many
connected tags, and their connections lift by concatenation within
each crossing component. Conversely **$c+1$ missing outgoing edges
suffice** for a finite component. From any tag without a successor
every reachable tag can return to it by increasing steps. Induct
along an undirected path, cancelling reversals by uniqueness of the
successor. Two distinct terminal tags cannot be reached by increasing
steps from the same tag, again by uniqueness. If all $c+1$ components
were infinite they would each meet a common marker below all their
terminal indices, since each layer of tags is finite and steps are
unit. This requires $c+1$ different labels there, impossible.

## Finding the broken connection

Keep one regular base phase and the $I_0$ selection. Decrease the
true radius to $r\uparrow U$ from below while fixing $h,L$. Every
link is a partial bijection by edge deletion. For each sufficiently
close $r$ some link is deficient, since a full chain would contradict
finiteness. Reindex that link at its first marker. Pass to a
subsequence with constant gap and convergent phase, using the
uniform gap bound and compactness. Both limiting marker phases
lie in $\overline{I_0}$. In common local labels the limiting
**strict** base slab is a subgraph of each sufficiently late
decreased-radius slab. Every retained test passes with strict
slack at the limit. The end markers agree exactly. Consequently
the limiting slab still lacks a full pairing.

If all tied tests could simultaneously be made to fail at nearby
regular base phases, this same slab would occur at a regular phase,
contradicting the full pairing. A tangency alone fails strictly
on both sides, and ties with only one nonzero derivative sign all
fail on one side. Artificial ties cannot give opposing signs by the
choice of $L$. Hence there are two true ties with opposite nonzero
horizontal derivatives. The two tests may have different source
states and need not be simultaneously reachable from any one site.
The argument uses the entire slab of potential tests.

## Moving the line and increasing the radius

For a pair of true ties with horizontal centers $a\ne b$ and
vertical centers $v,w$, the common horizontal coordinate is
$$
 X=\frac{a+b}{2}-\kappa\left(h-\frac{v+w}{2}\right)\frac{v-w}{a-b}.
$$
Substitution gives $U^2=Q(h)$, where
$$
 Q(Y)=|t|^2\big((a-b)^2+\kappa(v-w)^2\big)
 \left(\frac14+\frac{\kappa}{(a-b)^2}
             \left(Y-\frac{v+w}{2}\right)^2\right).
$$
Thus $h\notin P$. Distinct center pairs $(a,v)$ now give distinct
quadratics in $X$, since a vertical reflection would put $h$ in
$P$. Three distinct true ties are impossible. A trio of distinct
equidistant centers must be noncollinear, so the two linear
bisector equations over $P$ determine $X,h\in P$. A tangency
cannot coincide with a second true tie either, since $X$ then
equals one center's horizontal coordinate and the difference
equation forces $h\in P$ or identical centers.

Take the family of all these $Q$ from opposing pairs on any
finite window, together with true tangency polynomials
$Q(Y)=|t|^2\kappa(Y-v)^2$ at height $h$ and radius $U$. All have
coefficients in $P$, take value $U^2$ at $h$ and have nonzero
derivative there, since each vertex lies over $P$.

Suppose all these derivatives have one sign. Give $\lambda$ that
sign, with $|\lambda|$ small. Move every line by $t\omega\lambda$
in normalized coordinates and use true squared radius
$$
 r_+^2=U^2+|t|^2\kappa\lambda^2.
$$
This leaves $L$ fixed. At each old true tangency the new minimum
strictly exceeds $r_+^2$. At each opposing pair the new bisector
value $Q(h+\lambda)$ likewise strictly exceeds $r_+^2$, since
the quadratic coefficient is at least $|t|^2\kappa$. For a fixed
pair and sufficiently small displacement the new bisector remains
between the two horizontal centers. On each side at least one
distance is at least the bisector distance. In an open interval
around the bisector **both** tests strictly fail. The Lean result
`gap_of_opposing` even removes this smallness restriction for
separation. In orthonormal coordinates with line height $y$, old
contact $x$ between horizontal centers $a_1,b_1$, weight the
two squared distances by $b_1-x,x-a_1$. The horizontal linear
terms cancel, and the remaining normal linear term has positive
sign for motion away from the midpoint. The horizontal squared
term is nonnegative and the vertical squared term exactly matches
the increase in squared radius.

**Uniform comparison on bounded slabs.** Fix the maximum slab
length needed for consecutive $I_1$ markers, including both ends.
For all sufficiently small displacements of the chosen sign, every
such slab at every phase is contained in some regular base slab
in local labels with end markers unchanged. Include every
candidate exit test. To see uniformity, otherwise take a
countersequence with constant length and convergent phase. All
decisions with strict slack at the limit persist. Among the tied
tests, at most one distinct artificial equality can occur and
it is alone, or there are only true ties. Count repeated identical
tests once. A true tangency stays inactive. For an opposing pair
at most one test passes after displacement, so choose a side of
the limiting phase making that test pass at the base. If neither
passes either side works. With just one transverse direction of
derivatives choose the side making all pass. Arbitrarily close
regular phases exist on either side. This contains every perturbed
success and preserves the markers because their limiting phases
are in $\overline{I_1}$, where there is uniform slack.

The same argument for a single layer of possible starts rules
out **every exit**, uniformly across the strip. A successful exit
would give a regular base exit by retaining the strict source,
block and target tests. Neither a missing target line in the
required sheet nor a scalar increment outside $G$ can become a
match by changing the phase or common height. Source and terminal
inequalities here are strict $\ell<L$. There is no assumption
that the perturbed source still belongs to $K$.

Every perturbed vertex therefore has infinite component. Its
physical seed is inside $\ell<L<U$, hence has an infinite closed
orbit at $U$. Take the closed geodesic beginning at that very seed.
Returns to $\ell<L$ have gaps at most $B$ from the start, and
the compressed words pass strictly at $r_+>U$. Absence of exits
puts every successive return on the same phase strip, with the
updated sheet and integer labels. Infinitely many distinct sites
give infinitely many vertices. This step uses universal infinitude
at $U$, which is unavailable at a general first minimum.

## Repeating the broken connection

At the limiting deficient slab there are only the two opposing
true boundaries, counting duplicate tests once. The displaced
bisector tends to the old phase in the local chart. Choose a small
open phase interval around it where both tests strictly fail and
all other decisions agree with the limiting strict slab. Both end
markers now lie in the **larger** interval $I_1$, since their
limits lie in $\overline{I_0}\subset I_1$. The identical deficient
slab recurs infinitely often in the displaced strip by irrational
rotation, with infinitely many disjoint copies.

Use every $I_1$ marker. The transported ends need not be consecutive.
If every intervening link were full, chaining the bijections inside
the transported slab would give a full pairing between its two
ends. Thus every such copy contains a deficient consecutive link.
All links are partial bijections by uniform comparison. Infinitely
many deficient links force a finite component, contradicting the
preceding paragraph. The gap bound used in comparison is fixed
before displacing the line. No bound on the recurrence time of
the transported defect is needed.

## Arithmetic conclusion and next test

There must be two members $Q_1,Q_2$ with opposite derivative
signs at $h$. Their difference is a nonzero polynomial over $P$
of degree at most two with root $h\notin P$, so $[P(h):P]=2$.
Since $U^2=Q_1(h)\notin P$, it generates the same extension.
The other root $h'$ is real and distinct. Whichever direction
leads from $h$ to $h'$, one of the quadratics increases strictly
in that direction by convexity. Thus
$$
 Q_1(h')=Q_2(h')>U^2.
$$
This proves the conjugate assertion and the degree bound.
If $U$ is transcendental, already the first opposing pair forces
$h$ transcendental, so all the quadratics through the contact agree
identically and the contradiction applies at once.

For higher degree the next test is the rational rank of the actual
bounded return increments, allowing a different choice of origin
in $H$ on each state line. They can be reduced to increments around
cycles by setting increments on a spanning forest to zero. Rank
three or more gives multiple unbounded integer coordinates, where
the finite set of labels per layer used here is no longer assured.
For the quadratic dense alternative the argument supplies no
parallel-line reduction.
