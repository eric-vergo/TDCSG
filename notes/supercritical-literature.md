# Density above the last finite orbit

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

Let $U_s$ and $D_s$ be the open and closed unions at radius $s$. All orbits here use
**closed** disks. Write $I(r)$ for infinitude of every orbit starting in $D_r$,
$E(r)$ for existence of a dense orbit there and $A(r)$ for density of every such orbit.
Density means the closure contains $D_r$. Restrict thresholds to nonnegative radii.

## What the literature supplies

- Hearn, Kretschmer, Rokicki, Streeter and Vergo,
  [Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950)
  ([Bridges paper](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)),
  study where the **group** becomes infinite and ask whether there must then be an
  infinite orbit. Even an affirmative answer leaves $I(r)$ open. An orbit of one fixed
  word can be strictly smaller than the orbit under both generators.
- J. Wu, [Compound Symmetry Groups](https://repository.tudelft.nl/record/uuid%3Aee0c82fe-e3a1-4e5c-b922-e46b40885948)
  (Delft bachelor thesis, 2025), describes permutation models and estimates for three
  disks. This assessment uses the institutional abstract only.
- Gaboriau, Levitt and Paulin,
  [Pseudogroups of isometries of ℝ and Rips’ theorem on free actions on ℝ-trees](https://perso.ens-lyon.fr/gaboriau/Travaux-Publi/GLP1/GLP1.pdf),
  Theorem 3.1, describe a decomposition into pieces with finite or dense orbits in
  dimension one. The analogous obstacle here is to rule out separate components in the
  plane. A line of local periods suggests a one-dimensional slice, but the rotated
  slices need not be the same line.
- É. Salem, [Une généralisation du théorème de Myers-Steenrod aux pseudogroupes
  d’isométries](https://www.numdam.org/item/AIF_1988__38_2_185_0/), gives a Lie
  pseudogroup theorem assuming completeness and closure in the $C^1$ topology.
  Words in disk rotations can lose their domain at a circle. The uniform margin
  $s-r$ below supplies the extension needed for certain words only.
- A. Goetz, [Dynamics of a piecewise rotation](https://www.aimsciences.org/article/doi/10.3934/dcds.1998.4.593),
  studies a noninvertible map with two atoms and accumulation on the boundary of an
  attractor. Here the overlap admits two moves, and their inverses, at the same point.
  Boundary accumulation for a prescribed itinerary cannot establish $A(r)$.

Searching the paper title, authors, overlapping disk rotations, arbitrary and irrational
angles, and partial isometry dynamics did not locate an external proof of the threshold
identity below. No arbitrary-angle follow-up was verified in those searches. This is a
limit of the search. For rational turns in lowest terms, taking a suitable power
recovers the basic rotation of the denominator order on the same disk. Irrational turns
have no such reduction. A point other than the centre already has infinitely many
images on one circle, even in disjoint disks. The finite set of linear parts used below
is a substantive assumption. See also [spin coordinates](critical-radius/spin-family.md).

## Internal results

[Stability](../TDCSG/Supercritical/Stability.lean) treats finite orbits by uniform
neighbourhood bounds and proves $E(r)\Rightarrow I(r)$ for positive radii.
The centre itself witnesses failure of $I(r)$ for $0\le r<2$.
[Descent](../TDCSG/Supercritical/Descent.lean) gives monotonicity above two, assuming
$m,n\ge3$ and at least one order greater than three. Its strict descent reaches $U_2$
using an orbit at a single smaller radius. For matching orders the
[regularity note](proofs/regularity-scale.md), §§4–6, gives finite islands and a
sufficient condition for ergodicity. Its conjectural last-island value is
$\max(2,d_n)$, where $d_n^2=\sec^2(\pi/n)+16\sin^2(\pi/n)$.
The [local periods argument](critical-radius/local-periods.md) concerns short differences in switch
components. A full straight segment in a frontier below need not be an algebraic chord
in the terminology of that note.

### Proof of $I(r)\Rightarrow A(s)$ for $2\le r<s$

[Density](../TDCSG/Supercritical/Density.lean) and
[Equality](../TDCSG/Supercritical/Equality.lean) prove the implication and equality
of the three infima for $m,n\ge3$ with $\mathrm{lcm}(m,n)\notin\{1,2,3,4,6\}$.
[Local translations](../TDCSG/Supercritical/LocalShifts.lean),
[frontier directions](../TDCSG/Supercritical/FrontierDirection.lean),
[extension to chords](../TDCSG/Supercritical/FrontierChords.lean) and
[crossing chords](../TDCSG/Supercritical/ChordGeometry.lean) supply the main steps.
The proof below outlines why the strict radius increase is useful.

1. Let $K$ be a proper orbit closure within $D_s$, and take its frontier inside $U_s$.
   It is relatively closed with empty interior since $K$ is closed. It is nonempty:
   $U_s$ is connected, the orbit reaches $U_2$, and $U_s$ is dense in $D_s$.
   Interior rotations in either disk preserve the frontier in both directions by local
   invertibility and continuity. Strict descent therefore puts a frontier point in $U_2$.
2. For any frontier point, first transport a neighbourhood into $U_2$ by strict descent.
   At the image choose words reaching infinitely many distinct points at radius $r$.
   Omit inactive letters. Each remaining word acts isometrically on the same open
   ball of radius $s-r$ at radius $s$, even when some test at $r$ was an equality.
   Pass to words with a common linear part, then take pairs with distinct arbitrarily
   close images by boundedness. Follow the first word by the inverse of the second.
   These compositions give translations tending to zero, valid on the concentric
   ball of half the radius once the displacement is small. Their inverses also work
   there. Transport back through the fixed strict word, shrinking the ball as needed.
3. Pass to a subsequence of unit directions converging to $v$. Integer multiples
   approximate every sufficiently short real multiple of $v$ while all intermediate
   points stay in the patch. Relative closedness gives short segments in direction
   $v$ through **every** frontier point in a smaller patch. Any other nonparallel
   segment through such a point would sweep out an open parallelogram. Thus the
   direction is unique. Along a line in an open disk the points admitting its local
   segment form a relatively open and closed set: at a limit point the patch direction
   must agree with the directions at nearby points. Connectedness gives the full chord.
4. A chord at distance $d\le1$ from a centre intersects its one-step rotation
   at distance $d/\cos(\pi/k)\le2<s$ for order $k\ge3$. The directions are distinct.
   Otherwise start with a chord through a point of $U_2$ in its radius-two disk,
   so $1<d<2$. Rotate the unit normal pointing to its foot toward the opposite
   centre to within $|\theta|\le\pi/3$. The rotated foot is in both open disks:
   its squared distance to the opposite centre is
   $d^2+4-4d\cos\theta\le d^2-2d+4<4$.
   The second disk thus has the same chord line locally and hence throughout it.
   Its distance to the line is $|d-2\cos\theta|\le1$, already excluded.

The strict inequality $s>r$ enters the uniform word domains. For the endpoint, a
useful separate question is whether all infinite seeds on the frontier admit infinitely
many images with one common positive clearance, after a fixed strict change of seed.

## A checked fivefold covering

For $n=5$ the [triangle certificate](../TDCSG/Supercritical/FiveCover.lean)
works at $r=d_5$. Join the midpoints of the triangle with vertices $-1,0,q$,
where $q=i\tan(\pi/5)$. With $A,B$ the clockwise generators, read each row
from left to right.

| Triangle | Moves into $\overline B(0,1/2)$ |
|---|---|
| At $-1$ | $B^{-1}A^{-1}B^{-1}ABA$ |
| At $0$ | Empty word |
| At $q$ | $BABA^{-1}B^{-1}A^{-1}B^{-1}$ |
| Central | $B^{-1}A^{-1}B^{-1}$ |

Double all coordinates. In the original coordinates $q=1+2\zeta+2\zeta^3$ for
$\zeta=\exp(2\pi i/5)$, so every doubled vertex is in $\mathbb Z[\zeta]$.
The doubled disk has squared radius $80-32\varphi$. The kernel checks all
vertex tests, including the second move at $q$ where the disk test is an equality.
Each word is valid and reaches the target on a convex set, so checking the vertices
suffices. The squared-distance comparisons use the existing
[cyclotomic model](../TDCSG/CriticalRadius/Five/Cyclotomic.lean).

[FiveExact](../TDCSG/Supercritical/FiveExact.lean) and
[FiveEndpoint](../TDCSG/Supercritical/FiveEndpoint.lean) give the exact fivefold
common threshold $2\sqrt{4-\sqrt5}$, including density at contact. The critical
chord gives density in the target by [FiveCore](../TDCSG/Supercritical/FiveCore.lean).
The [transfer argument](../TDCSG/Supercritical/CoreTransfer.lean) uses a dense set
of seeds avoiding all boundary contacts to reverse paths on orbit closures.
See the [core referee report](proofs/referee-report-supercritical-core.md).

## Exact computation of individual orbits

**Computed, outside the Lean kernel.** The [engine](engine.md) exhausts a breadth-first
search using certified membership tests in closed disks. A cap means at least 10,000
points, without deciding infinitude. The CLI uses matching orders. No row tests all seeds.

Let $\zeta=e^{2\pi i/n}$, $q=(\zeta-1)/(\zeta+1)=i\tan(\pi/n)$.
The table gives the numerator coefficients in ascending powers of $\zeta$, divisor $M$,
and the first and second squared radii where the orbit of $q$ grows. Write
$u_j=2\cos(2\pi j/n)$. The second event is $d_n^2$.

| $n$ | numerator | $M$ | first event | size | second event | size |
|---|---|---:|---|---:|---|---:|
|5|0,1,-1,1,-1|1|$4-4u_1$|8|$12-8u_1$|cap|
|7|0,1,-1,1,-1,1,-1|1|$8-4u_1+4u_2$|12|$16-8u_1+4u_2$|cap|
|8|0,1,-1,1|1|$4-2u_1$|14|$12-6u_1$|cap|
|10|-3,6,-4,2|5|$(12-4u_1)/5$|18|$(52-24u_1)/5$|cap|
|12|1,0,-2,2|1|$8-4u_1$|22|$16-8u_1$|64|

For order 12 the next event is exactly $44-24\sqrt3$ in squared radius, where
the cap is reached. Direct runs at radii 1.46, 1.47, 1.55, 1.56 respectively
give 22, 64, 64 and the cap. The first three reported zero boundary tests at equality.
This refines the approximate end of the 64-point interval in §4 of the regularity note.
Its upper radius is below two.

The centre $-1$ gave one point at radius 1.99 for all five orders. At 2, 2.01 and 2.3
it gave five points for order five and reached the cap for every other listed order.
At 2.4 all five runs reached the cap. In particular testing only centres could miss
the obstruction at order seven, where $d_7>2$.

Reproduce with the corresponding row and radii substituted in these commands.

```sh
lake build tdcsg-orbit
B=.lake/build/bin/tdcsg-orbit
n=12
P=1,0,-2,2
M=1
"$B" thresholds -n "$n" --start "pow:$P" --scale "$M" --cap 10000 --max-steps 5 --format lines
"$B" orbit -n "$n" --start "pow:$P" --scale "$M" --r 155/100 --cap 10000 --format lines
"$B" orbit -n "$n" --start pow:-1 --r 2 --cap 10000 --format lines
```
