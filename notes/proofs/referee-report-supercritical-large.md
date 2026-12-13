# Referee report on large-order overlap and union thresholds

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $k=\min(m,n)$. For $k\ge110$, both density questions on all
three seed domains have the exact answer $r\ge2$. Every overlap seed
has infinite orbit at and above $1+110/k$. For $k\ge111$ that bound
lies strictly below two, separating the overlap and union infima.
The first radius and the overlap infimum both tend to one as the
orders independently tend to infinity.
[Article](../supercritical-radii.md#large-orders-separate-the-overlap-from-the-union) ·
[Local density guide](supercritical-large-local.md) ·
[Overlap guide](supercritical-large-overlap.md)

## Local density

1. For $m,n\ge7$, the unit rotation factors $u,v$ satisfy
   $0<|1-u|,|1-v|<1$ and both magnitudes are at most $d=7/k$.
   The upper bound follows from $|e^{it}-1|\le|t|$ and $2\pi<7$.
   A turn about either unit center increases the norm by at most
   $d$. Each of the two words comprising the two turns in opposite
   order and then $j$ common left turns has drift bound $(2+j)d$.
   For $0\le j\le3$, the bound on the combined approach to their
   shared input and the onward path is at most $10d$. Both words
   act legally on closed disks under this bound. Traversing the two
   paths in one order gives the difference $u^jw$, and reversing
   their order gives its negative, where $w=2(1-u)(1-v)$.
   The estimates give $0<|w|\le2d$.
2. In the open ball $|z|<D=r-1-10d$, continuity of each available
   translation extends its orbit-preserving property to orbit
   closures. The input theorem on the trace of a root of unity
   gives the irrational increment $\alpha=2\cos(2\pi/m)-1$ with
   $0<\alpha<1$. On the segment along $u^{j+1}w$, for $j=0,1$,
   subtract that vector, add $u^jw$ and $u^{j+2}w$, then subtract
   $u^{j+1}w$ once more if the parameter has reached one. The
   relation $\alpha u=1+u^2-u$ gives addition modulo one.
   The partial offsets have norm at most $2|w|$ and the endpoint
   parameter lies in $[0,1)$. Density of the positive iterates
   in the circle quotient and closedness give the open positive
   segment. Taking $-w$ gives the negative one.
3. The ratio of the two segment vectors is $u$, which is nonreal.
   The coordinates in the resulting real basis depend continuously
   on the displacement. The first intermediate point can be kept
   within the strict norm bound needed to apply the second segment.
   Since $10d+2|w|\le98/k<100/k$, the orbit closure is relatively
   open as well as closed in the ball $|z|+1+100/k<r$.
   Connectedness and the presence of the seed give the entire ball.
   Any finite orbit is closed and cannot contain that nonempty
   open ball. The separate bound with $200/k$ allows equality in
   its sufficient hypothesis because $k>0$.
   [Local density and infinitude](../../TDCSG/Supercritical/LargeLocal.lean)

## Two turns and the radius-two endpoint

1. If $p$ belongs to the closed overlap, the distance to at least
   one center is at least one, by the distance two between the
   centers. Denote that distance by $a$. For $r\le2$ we have
   $a\le2$. Along a semicircle of radius one about the other center
   the distance to the first center ranges from one to three.
   An intermediate point on the circle therefore has distance $a$
   to the first center. A nearest power about the first center
   reaches within $a\pi/k$ of the intermediate point. The estimate
   uses the half-step angle and the cosine bound for a chord.
   Every iterate is legal because its distance to its center is
   constant. The point reached is within $1+2\pi/k\le1+7/k$ of the
   other center, so a second power is legal at the same common
   radius. Apply the power that takes the intermediate point
   within $\pi/k$ of zero. The combined error is at most
   $3\pi/k<10/k$. This strict last estimate leaves the margin
   needed for local density even at $r=1+110/k$.
   [Closed-overlap entry](../../TDCSG/Supercritical/LargeOverlapGeometry.lean)
2. At $r=2$ every closed-union seed reaches the closed overlap and
   hence an open central ball of radius $10/k$. The radius-two
   local density inequality for any $|z|<10/k$ follows already
   when $k=110$. For a target in the open union distinct from the
   centers, a nearest turn about a center at distance $0<a<2$
   puts it within squared distance $4-2a+a^2<4$ of the other.
   Here the cosine of the half-step angle is at least $1/2$ since
   the order is at least three. The target reaches the open overlap.
   The maximum of the radii needed for this first turn, for the
   two distances of the reached point, and for the two-turn
   reduction is still strictly below two. This works because
   $1+7/k<2$. The reverse path therefore stays in the closure once
   its central endpoint lies there. The smaller-radius orbit
   inclusion only uses continuity of the radius-two turns in the
   interior. The centers and rim targets follow by closedness.
   [Density transfer](../../TDCSG/Supercritical/LargeOverlapTransfer.lean)

## Domains, thresholds and limits

1. Below two the disk centers have finite orbits. The existing
   implication from one dense orbit to infinitude throughout the
   closed union therefore excludes even one dense seed below two.
   At and above two, density in the union transfers to each of the
   three seed domains, and monotonicity above two uses descent from
   the enlarged union. The density tests require $r>0$ and take
   closure in the whole plane, with the closed union as target.
   The exact union infimum is $T=2$.
2. For $1+110/k\le r\le2$, reduction plus local density gives
   infinite orbits for every overlap seed directly. In particular
   the strict bound on entry supplies the endpoint directly for the
   growing overlap. The origin
   supplies nonemptiness. For $r\ge2$, density suffices. The attained
   overlap infimum $U$ is at least the first radius $F$, by choosing
   one overlap seed there. Admissibility follows from $m,n\ge7$,
   since $\operatorname{lcm}(m,n)\ge m$ for positive $n$. The
   explicit bound gives $U\le1+110/k\le2$. The strict comparison
   in the public theorem uses $k\ge111$. These are sufficient
   bounds for universal infinitude on the overlap.
3. In the product order on `ℕ × ℕ`, for every $b$ the pairs are
   eventually at least $(b,b)$, so the minimum order tends to
   infinity. Its real reciprocal tends to zero. A fixed $r>1$
   eventually exceeds the sufficient bound, and
   $1<F\le U\le1+110/k$ gives both limits.
   [Threshold statements](../../TDCSG/Supercritical/LargeOverlap.lean)

## Public verification

The [umbrella module](../../TDCSG/Supercritical.lean) exposes the four
modules through `import TDCSG`. The inventory covers the source proofs
through `3c7c8dc`. Lean 4.36.0 completed all 9,474 jobs in
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. The four
modules were lint-clean. The build replayed eight existing unused-tactic
warnings in `CriticalRadius/Eight` and twelve in `CriticalRadius/Twelve`.

`GIT_ALLOW_PROTOCOL=file caffeinate -i lake test` passed all 4,654 orbit
engine checks. PILean checked 16 animations with no engine errors and
no label gaps below three pixels.

Twenty-two fresh examples with only `import TDCSG` checked the local
ball and the inclusive $200/k$ margin, admissibility at mixed orders,
the two-turn entry bound including a center on the opposite rim,
radius-two density at $k=110$ on each seed domain, the exact union
infimum, infinitude for $(220,221)$ and $(221,220)$ at the sufficient
bound $3/2$, strict separation at $k=111$, absence of density below
two including empty and tangent overlap, density above two, and
the eventual statement and both limits.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| LargeLocal | 3 | 0 |
| LargeOverlapGeometry | 1 | 0 |
| LargeOverlapTransfer | 1 | 0 |
| LargeOverlap | 12 | 1 |
| Total | 17 | 1 |

All 18 public roots matched `#print axioms` entries and their
declaration kinds in the leanexport 3.1.0 stream. The dependency closure
contained 26,866 distinct theorem names, 8,073 definitions, 827
inductive types, 920 constructors and 829 recursors. The axioms in
both inventories were `propext`, `Classical.choice` and `Quot.sound`.
The empty default kernel accepted the stream through
`leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.LargeLocal, `TDCSG.Supercritical.LargeOverlap,
    `TDCSG.Supercritical.LargeOverlapGeometry,
    `TDCSG.Supercritical.LargeOverlapTransfer].contains m
```
