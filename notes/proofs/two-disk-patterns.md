# How many records can two disks produce?

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At ten fixed sites there are $1024$ possible strings of bits. Translates
of the same two disks realize at most $391$ of them. This gap limits both
the size of a classical alphabet with a fixed decoder and the distance
of a quantum code. The two applications have different hypotheses.

## A quadratic count including rim contacts

Fix $m$ labeled points $c_i$ in the plane. They may coincide. Fix a radius
$r$ and let $K_r$ be the union of the two closed disks of that radius at
$-1,1$. The reading at offset $x$ is the set of indices with $c_i-x\in K_r$.
Let $F$ consist of all these readings as $x$ ranges over the plane.

**Theorem.** For all such configurations
$$
 |F|\le 1+m+2m(2m-1).
$$
For $r<1$ a second bound is $1+2m+4m(m-1)$. In particular eight sites
give at most $249$ patterns, or $241$ below radius one. Neither count is
asserted sharp. See
[`card_family_le` and `card_family_le_of_lt_one`](../../TDCSG/Tiling/CirclePatterns.lean).

*Proof.* In the offset plane a hit at $i$ means membership in either of
the disks at $c_i\pm1$. Pick one witness for every realized pattern.
A sufficiently small increase in the common radius makes every hit
strict while retaining every miss. Below radius one stay below one.
Perturb the $2m$ centers independently within these margins. The
[placement lemma](../../TDCSG/Tiling/CirclePlacement.lean) permits distinct
centers, no triple intersection and no leftmost point on a second
circle. When $r\ge1$, the leftmost point of the right disk of each
enlarged pair lies strictly inside its partner. Preserve this as well.
When $r<1$, preserve separation of partners.

At the auxiliary positions allow either bit at equality with the
minimum distance to a pair. For each nonempty pattern minimize the
real coordinate on its weakly feasible set. This set is closed and
lies in the compact union for any required hit. Call a circle active
if the minimizing point is on it and the other disk of its pair does
not contain the point in its interior. With no active circle, a small
move left is possible. With just one, one can move left along the
circle unless already at its leftmost point.

Distinct patterns cannot choose the same minimizing point. Free a
site where the two answers differ. Away from equality the other
requirements persist locally. Keeping every remaining active circle
at equality leaves at least one of the two patterns feasible, whichever
bit the freed site gives. At most one active circle remains, and its
leftmost point cannot lie on the circle of the freed site. Hence a move
left is possible, a contradiction.
[Minima and the counting argument](../../TDCSG/Tiling/CircleMinima.lean)

Count one empty pattern, at most $m$ exposed leftmost points in the
overlap case and at most two intersections per unordered pair of circles.
In the separated case count $2m$ leftmost points and omit the $m$
partner pairs. The enlargement step matters. At eight coincident sites
with $r=1$, the simultaneous contact allows all weak assignments but
the closed records are only the empty and full sets.

The [planar convex-body theorem of Naszódi and Taschuk](https://arxiv.org/pdf/0907.5223#page=2)
bounds the VC dimension of positive homothets of one convex body by
three. The disk union here is nonconvex. Even for overlapping disks,
the midpoint of their two top points lies outside both disks.

## A distance bound on actual orbit charts

No eight sites realize all $256$ patterns, so the VC dimension of $F$
is at most seven. Forcing any fixed set of bits to zero preserves the
bound. By the [support theorem](support-menu.md#how-many-patterns-does-a-quantum-memory-require)
every nontrivial isometric binary code supported on these rows has
distance at most seven. This gives a failing known erasure of at most
seven sites. Its sites may be far apart.

For fivefold rotation fix $r\ge 2\sqrt{4-\sqrt5}$ and one list of
internal addresses. Each supported word may use a different eligible
seed and chart index. The [orbit formula](../../TDCSG/Walls/OrbitRow.lean)
expresses the chart by a common offset. An address outside the internal
image of the weight-zero labels always reads zero. For a label $a$ of
weight zero test its physical projection $2P(a)$ against the translated
window. The [window theorem](../../TDCSG/Walls/OrbitMeterWindow.lean)
identifies it with $K_r$ in this radius range. This proves
[`distance_le_seven_of_sample`](../../TDCSG/Tiling/CirclePatterns.lean).
The proof permits arbitrary coherent amplitudes. Additional registers,
a radius depending on the word or independent offsets for different
sites require new tests.

## A decoder that needs more than ten sites

In a [diffuse code](physics-zoom-decoder.md) the letters carry amplitudes
in several sectors. Each sector has a fixed radius and every letter has
positive mass in every sector. Pick a point of nonzero amplitude for
each letter in **one** sector. A fixed list of tests that decodes all
letters has to give distinct records on these representatives.

[`CirclePatternsCheck.ten_fail`](../../scripts/tiling/CirclePatterns.lean)
uses $392$ letters and sectors with radii $2\sqrt{4-\sqrt5}+i$ for
$0\le i<392$. Already in sector zero the bound for ten tests is
$391$. Two distinct letters collide at nonzero amplitudes. Even
allowing a null set of errors for each letter fails by
[the independent sector test](referee-report-chart-code.md).
Yet for
every erased set with arbitrarily large holes a finite list of surviving
tests and a decoder exist. The list can depend on the erased set.
There is no assertion that eleven tests suffice.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/tiling/CirclePatterns.lean
```

The script also constructs a normalized two-word repetition code
on eight distinct addresses in chart zero at the necklace threshold.
It uses the two disk centers as seeds.
