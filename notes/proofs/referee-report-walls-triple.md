# Referee report on synchronized triples and point codes

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Three distinct sites with equal stabilizers have finite ordered orbit
for every common radius and equal rotation orders $n\ge2$. This implies
that a one-register point code at order five with an infinite site orbit
has at most two symbols. Two given distinct sites with one infinite orbit
form such a code exactly when their stabilizers coincide.
[Article, Section 29](../walls.md#29-three-sites-with-equal-stabilizers) ·
[Proof guide](walls-triple.md)

## Replay and opposite cuts

1. The synchronization predicate quantifies over the entire group.
   Conjugation by any group element transports it to every attained
   triple. Each letter, including either inverse letter, therefore
   moves all three sites or fixes all three. A moving letter puts all
   three in its closed disk. There it agrees with the unrestricted
   affine rotation. The linear factor of each retained letter is a
   unit $n$th root of unity.
2. Fix a shape $X$ and a displacement $\delta$. After a prefix the
   first triple and its replay have the forms $uX+b$ and
   $u(X+\delta)+b$. If the next letter fixes the first triple, skip
   it in replay and keep the same affine map. The letter could move
   the second triple, and skipping it still gives a reachable
   configuration. If the letter moves the first triple, pull its
   closed disk back through the common affine isometry. Its centre
   is $(c-b)/u$, where $c$ is the physical centre of the letter.
3. With no cut at $\delta$, at least one shifted site lies in this
   pulled-back disk. A fixed site in it must be the centre, since
   $n>1$ and the rotation has nonidentity linear factor. If the
   centre were the only shifted site inside, take a distinct shifted
   site outside. Its distance $d$ to the centre is the distance
   between the corresponding two original sites. The unshifted site
   was inside, so $r<d\le r+|\delta|$. This contradicts the
   requirement that $|\delta|$ be less than every positive gap $d-r$.
   The gaps form a finite set. A noncentral shifted site in the
   closed disk moves, even at equality with the radius.
   Synchronization then makes all shifted sites move. This closes
   the induction for the replayed word.
   [Replay and centre check](../../TDCSG/Walls/TripleReplay.lean)
4. A word joining $X+a$ to $X+a+\delta$ has final linear factor one,
   by subtracting the equalities for two distinct sites. If replay
   is available, it attains $X+a+2\delta$. The argument applies to
   every consecutive pair of translates and can choose a word anew
   at each step. This would give an unbounded ray of attainable
   coordinates when $\delta\ne0$. A point in the disk union stays
   in the union and each point outside it is fixed, so every point
   orbit is bounded. Thus there is a cut at $\delta$. Starting at
   $X+a+\delta$ and stepping towards $X+a$ gives a cut at $-\delta$.
   Both cuts refer to the same $X$, because the comparison uses
   translated copies and pulls back through their common affine
   coordinates. The smallness condition is the same in both
   directions.
   [Step and boundedness](../../TDCSG/Walls/TripleShift.lean)

## Geometry and finiteness

1. If $c$ cuts at $\delta$ and $d$ cuts at $-\delta$, then every
   $X_i$ is closer to $c$ than to $d+\delta$, and every $X_j+\delta$
   is closer to $d+\delta$ than to $c$. The centres are distinct by
   the strict inequalities. The unit normal to their perpendicular
   bisector gives a strict comparison of the projections for every
   pair $i,j$.
2. If there were arbitrarily small opposite shifts, the centres $c$
   would stay in the closed disk of radius $r$ about $X_0$, and the
   normals would stay on the unit circle. A joint convergent
   subsequence gives equal limiting projections by comparing both
   orders of $i,j$. The cut inequalities give exact distance $r$
   from every $X_i$ to the limit centre. For a fixed real coordinate
   and norm there are at most two imaginary coordinates. This
   contradicts injectivity and also covers collinear triples. The
   argument assumes only that cuts exist, which already forces
   $r\ge0$.
   [Cut obstruction](../../TDCSG/Walls/TripleCuts.lean)
3. In a fixed orientation the bound on one coordinate bounds the
   offset. Use balls of radius half the smaller of the gap scale and
   the opposite-cut scale. Two offsets in one ball would produce a
   forbidden shift unless they coincide. A finite cover of the
   offset ball and the finite set of $n$th roots of unity give
   finiteness of the ordered orbit. Projection gives the coordinate
   orbits. The formal result covers equal finite orders and a common
   radius. The root-of-unity argument for orientation suggests using
   the least common multiple for mixed orders at common radius. The
   swap argument additionally requires that $-1$ be excluded from the
   rotation factors.
   [Finiteness](../../TDCSG/Walls/TripleShift.lean)

## One-register point codes

1. If the orbits of two distinct synchronized sites $p,q$ meet,
   composing one word with the inverse of the other gives $g$ taking
   $p$ to $q$. Conjugation transfers the equal stabilizer to $gq$,
   and $gq\ne q$ by injectivity. If $gq$ also differs from $p$, the
   triple theorem forces the orbit of $p$ to be finite. A swap is
   impossible because a common affine map exchanging two distinct
   sites has linear part $-1$, whereas a fivefold word acting on the
   pair has a fifth root of unity as its linear part.
2. The existing Knill–Laflamme characterization gives pairwise
   disjoint orbits and common stabilizers. Disjointness implies
   distinctness because every site is in its own orbit. Conversely,
   take one infinite-orbit symbol and suppose the sites are distinct
   with common stabilizers. Its orbit is disjoint from every other
   orbit by the previous argument. Any two further symbols would
   give a synchronized triple and force that orbit to be finite.
   This proves the two-symbol bound and the binary equivalence.
   The statements concern basis-site encodings in one register.
   The existence of an infinite synchronized pair in the disk
   union for $R<r<S$ and the bounds for superposed encodings remain
   open here.
   [Point code consequences](../../TDCSG/Walls/Triple.lean) ·
   [Open questions](walls-next.md)

## Public verification

The [umbrella module](../../TDCSG/Walls.lean) exposes the four triple
modules through `import TDCSG`. Lean 4.36.0 completed all 9,464 jobs
in `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. The four
triple modules were lint-clean. The build replayed eight existing
unused-tactic warnings in `CriticalRadius/Eight` and twelve in
`CriticalRadius/Twelve`. The latest project test-driver run remains
the [paired review](referee-report-walls-paired.md#public-verification)
at `e661864`.

Seventeen fresh examples with only `import TDCSG` passed. They covered
closed-disk boundary letters in both directions, cuts allowing an
original boundary point, zero-shift rejection, the opposite-cut
obstruction for a collinear triple, the replay invariant, finite
offsets and finite orbits at orders two and seven, the two fivefold
finiteness statements, the swap exclusion, orbit disjointness, the
Knill–Laflamme characterization, the logical dimension bound, the
binary equivalence, and exclusion of a three-symbol code with an
infinite orbit.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| TripleCuts | 1 | 1 |
| TripleReplay | 5 | 3 |
| TripleShift | 3 | 0 |
| Triple | 7 | 0 |
| Total | 16 | 4 |

All 20 public roots matched `#print axioms` entries and their
declaration kinds in the leanexport 3.1.0 stream. The dependency closure
contained 14,315 distinct theorem names, 5,200 definitions, 638
inductive types, 717 constructors and 640 recursors. The axioms in both
inventories were `propext`, `Classical.choice` and `Quot.sound`.
The empty default kernel accepted the stream using
`leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.Triple, `TDCSG.Walls.TripleCuts, `TDCSG.Walls.TripleReplay,
    `TDCSG.Walls.TripleShift].contains m
```
