# Moving a binary alphabet costs one logical dimension

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Assign an ordered pair of distinct disk sites to each vertex of a square
quadrant or of either Penrose graph. Require the assignment to be injective
and each edge to use a bounded number of turns. The same word acts on both
sites of an edge, but a particular turn may be active at only one site.

At each vertex consider one known erasure followed by an unknown collective
disk word on the surviving registers. For an even number $N\ge4$ of
registers the sharp joint conditions are

$$
 r\ge R=\sqrt{3+\varphi},\qquad K\le 2^{N-2}-1,
$$

where $K$ is the logical dimension. [BlockCapacity](../../TDCSG/Walls/BlockCapacity.lean)
proves the two directions in different strengths. The upper bound holds
even if the encoding amplitudes are chosen separately at each vertex.
Conversely, one amplitude matrix works simultaneously at every vertex.
This concerns correction for the alphabet at that vertex. Recovering a
vertex address after an unknown word is a separate question.

For instance at $R$, four binary registers allow dimension four with
[free static placement](walls-erasure-bound.md), and exactly three under
either transport requirement. The static threshold is the larger necklace
radius. Above that threshold stationary and moving alphabets have the
same maximum.

## Equal stabilizers force linear growth

Write $p,q$ for two distinct points and assume that every disk permutation
fixing one fixes the other. This equality of stabilizers persists at every
ordered image of the pair by conjugation. Thus at each step either both
points move or both stay put. Delete the idle steps. The remaining letters
act on both sites by the same unrestricted rotations.

The displacement $q-p$ therefore takes just five possible orientations.
[BlockOrbit](../../TDCSG/Walls/BlockOrbit.lean) splits the ball of ordered
pairs reached within $M$ letters according to the final displacement $v$.
For one fixed $v$, the first endpoint $x$ determines the pair $(x,x+v)$.
It remains to count those endpoints.

### Why a narrow cone is forbidden

Consider two such pairs based at $x$ and $x+\delta$. Suppose

$$
  \delta=t v+e,\qquad 0<t<1/2,\qquad 4(|r|+1)|e|<t|v|^2.
$$

If $r<|v|$, require also $|\delta|<|v|-r$. These inequalities persist
when both differences are rotated by the same angle.

Suppose at some test disk the first pair moves and the second stays put.
Measure coordinates from the test centre. Both $x,x+v$ are in the disk.
Expanding the squares gives

$$
 |x+t v|^2+t(1-t)|v|^2=(1-t)|x|^2+t|x+v|^2\le r^2.
$$

If $|x+\delta|\ge r$ then $r-|x+t v|\le |e|$. Multiplying by
$r+|x+t v|\le2r$ contradicts the error bound. Thus the stationary near
endpoint lies strictly inside the disk and must be its centre. Its partner
is distinct and stationary, so $r<|v|$. But that partner lies within
$|\delta|$ of the corresponding moving point. This gives
$|v|\le r+|\delta|$, again impossible. Exchanging the two pairs and
reversing both orientations handles the opposite discrepancy.

It follows by induction that every word acts on all four points by a
common rigid motion. [Cone proof](../../TDCSG/Walls/BlockCone.lean)

Now let $g$ carry the first ordered pair to the second. For every $m$,
the action of $g^m$ on the two pairs rotates their two copies of $v$ by
the same multiplier. The displacement at iterate $m+1$ therefore equals
that at iterate $m$, hence always equals $v$. Since $v\ne0$, that
multiplier is one, and consecutive first endpoints differ by $\delta$.
The resulting progression $x+m\delta$ lies in a bounded disk orbit.
Thus $\delta=0$.

### Counting one orientation

For sufficiently short differences the preceding exclusion and its reversal
give the [transverse estimate](../../TDCSG/Walls/BlockProjection.lean)

$$
 |x-y|\le (|v|+4(|r|+1))\left|\operatorname{Im}\frac{x-y}{v}\right|.
$$

Indeed take $|x-y|<|v|/2$ and, when needed, $|x-y|<|v|-r$.
If the estimate failed, choose the sign of $\delta=x-y$ making
$t=\operatorname{Re}(\delta/v)$ nonnegative. The triangle inequality
would give $4(|r|+1)|\operatorname{Im}(\delta/v)|<t|v|$, precisely
the forbidden cone after multiplication by $|v|$.

The unrestricted word yields an affine lift $x=\zeta^d p+P(a)$, with
internal coordinate bounded by $|1-\zeta^2|M$. The
[counting lemma](walls-block-count.md) gives reciprocal spacing among
lifts of a fixed phase. In a bounded number of small patches the transverse
coordinate therefore separates endpoints at scale $1/(M+1)$. Summing over
the five displacements gives
[at most $C(M+1)$ ordered pairs](../../TDCSG/Walls/BlockGrowth.lean),
at every radius, with $C$ depending on the starting pair and radius.

## From growth to the dimension bound

A grid of edge budget $B$ gives $L^2$ distinct pairs within $2LB$ letters
of any chosen grid point, by using the translated $L$ by $L$ quadrant
patch. This contradicts linear growth for large $L$. A Penrose graph
contains a sampled quadrant with at most ten edges per step. Every vertex
connects to that quadrant, so conjugation transfers the same obstruction
to every vertex. [Transport proof](../../TDCSG/Walls/BlockTransport.lean)

If translates of a two-site alphabet were always equal or disjoint,
a permutation fixing one site would have to fix both. The obstruction
therefore forces two translates to intersect in exactly one site.
The [single-collision bound](walls-erasure-bound.md) gives the claimed
upper dimension. Below $R$ the required pair maps themselves cannot exist.
At and above $R$, use the [quadrant](walls-paired-chord.md) or
[Penrose](walls-paired-penrose.md) constructions together with the
[complement code](walls-erasure-code.md), deleting excess logical columns.

## The extra constraint at the critical radius

For a pair with equal stabilizers, an infinite ordered orbit requires

$$
 r^2\ge R^2+|q-p|^2/4.
$$

Whenever a letter moves both endpoints, the parallelogram identity puts
the midpoint in the concentric disk of radius
$\sqrt{r^2-|q-p|^2/4}$. After deleting idle letters the same rotations
therefore realize every resulting midpoint at this reduced radius. Each
midpoint has at most five possible ordered pairs above it. An infinite
ordered orbit forces an infinite midpoint orbit, so the reduced radius is
at least $R$. In particular, at $R$ every distinct pair with equal
stabilizers has finite orbit.
[Midpoint proof](../../TDCSG/Walls/BlockMidpoint.lean)

## Further question about three points

**Conjecture.** Three distinct points with identical stabilizers have
finite ordered orbit at every radius. The following is a proposed proof
to verify.

An infinite orbit would give arbitrarily close distinct configurations
of the same orientation. Delete common idle letters from a word between
them. The resulting unrestricted motion translates the triple by a
nonzero $\delta$ as small as desired. Repeat this word until its first
failure to move the triple as prescribed. Boundedness forces a failure.
Run the inverse word in the opposite direction starting at the translated
triple. At each first failure compare the turn with the corresponding
turn of the preceding successful repetition. Pull the disk centres back
through the common active prefixes. Equal stabilizers make all three
sites fail together. To exclude a failed site at the centre use the
positive gap between $r$ and any pair distance strictly greater than
$r$, taking $|\delta|$ smaller than every such gap.

The intended consequence is a pair of centres $c,d$ such that every
original site $z$ satisfies

$$
 |z-c|\le r<|z+\delta-c|,\qquad |z-d|\le r<|z-\delta-d|.
$$

Then $z$ lies closer to $c$ than to $d+\delta$, while $z+\delta$ lies
closer to $d+\delta$ than to $c$. All three original sites must lie in
one strip of width at most $|\delta|$ against the same perpendicular
bisector. A noncollinear triangle has positive minimum width. For a
collinear triple the middle site has a uniform positive margin inside
every such disk containing the outer two, by the squared-distance
identity above. Either case would contradict arbitrarily small shifts.
