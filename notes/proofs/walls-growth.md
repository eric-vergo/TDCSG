# How much of a new circle is exposed?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix order $n\ge 2$ and radius $r>0$. Let $M$ be the largest norm of a
[pulled centre](physics-exterior.md) in a nonempty word. Among its prefixes
there are **disjoint open arcs of jumps on distinct circles** of total length
at least
$$
2\min(1,r/2)(M-1).
$$
Each arc belongs to the physical prefix ending at its own test. Subsequent
letters can undo the jump, for example by immediately applying the inverse.
[Growth](../../TDCSG/Walls/Growth.lean) proves the bound in `radial_growth`
simultaneously for every centre, so one can use a farthest centre.

## An arc from a record

Suppose all preceding centres have norm at most $B$, and the next one, $p$,
has norm $B+\delta$ with $\delta>0$. Choose an outward point
$x=p+r e^{ia}$ of norm $B+\delta+r$. Write $y(t)=p+r e^{it}$ and
$e=\min(\delta,r)/r$. For $a-e<t<a+e$, the chord estimate gives

$$
|y(t)-x|\le r|t-a|<\min(\delta,r).
$$

Hence $B+r<|y(t)|\le |p|+r$. The entire arc clears every earlier closed
disk. The new test fixes its boundary, while the exterior limit rotates it.
The resulting discontinuity holds at every parameter in the interval.
Its width is at most two radians, so the parametrization is injective.
The integral of speed over this open interval is $2er=2\min(\delta,r)$.
These are the conclusions of `chord_le` and `record_jump_arc` with `norm_score`.

## Adding the lengths

The first centre has norm one. Consecutive pulled centres are at most two
apart because the intervening rotation fixes its own centre and all earlier
motions are isometries (`dist_pull_snoc`). Thus every increase of the running
maximum is at most two. For each increase,
$$
2\min(\delta,r)\ge 2\min(1,r/2)\delta.
$$
The increments sum to $M-1$. Each new arc lies strictly above the preceding
radial band, even if adjacent bands share an endpoint in their closures.
The certificate lists the centres and previous levels in decreasing record
order. `Certified.distinct` and `Certified.disjoint` prove that neither a
centre nor a point of an arc gets counted twice.

For an unbounded programmed walk, the next left test after each programmed
prefix reaches its prescribed vertex. Thus for every target length, one finite
word already certifies a larger total (`unbounded_exposure`). No common
starting point for all infinite tests is assumed.

## Directional records

The same proof works for a real function $f$ that increases by at most the
distance travelled, starts at most at one on the two letter centres and
attains $f(p)+r$ on each circle of radius $r$ about $p$. In particular
`projection_score` takes $f(z)=\operatorname{Re}(z\bar u)$ for any unit
direction $u$. The resulting disjoint bands are parallel strips.
The bound in `exposure_growth` uses baseline one for these projections as well.
