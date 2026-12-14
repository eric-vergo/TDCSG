# Orbit closures from two annuli

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $U$ for the overlap threshold and $K_s$ for the
[active core](../../TDCSG/Supercritical/ActiveCore.lean), the set of
points that can reach the closed overlap. The orders are admissible.

* At equal orders eight and twelve, for $U<s\le2$, the closure of
  **every** orbit from $K_s$ equals $K_s$. All orbits outside $K_s$
  are finite. The same closure formula holds for every infinite
  strict orbit, where each turn must use a disk interior.
* At any pair of orders with $U<2$, every closed-union orbit is dense
  in that union at radius two. Among positive radii, the existence of
  one dense orbit and density of every orbit in the union are both
  equivalent to $s\ge2$. At two, strict orbits from the open union
  except the centres have closure the entire closed union. The centres
  and all points outside the open union have singleton strict orbits.
  The [cyclotomic height bound](supercritical-height.md) verifies
  $U<2$ at every equal order from eight on.

[AnnulusDensity](../../TDCSG/Supercritical/AnnulusDensity.lean)
gives the closed-orbit results and
[AnnulusStrict](../../TDCSG/Supercritical/AnnulusStrict.lean)
gives the strict classification. The lower endpoint $s=U$ for the
active core remains outside these results.

## Local structure at the frontier

Let $C$ be closed and contain with each point its orbits at every
smaller radius. [AnnulusFrontier](../../TDCSG/Supercritical/AnnulusFrontier.lean)
proves this stability for both types of orbit closure. In the strict
case take the union of all smaller orbits before taking the closure.
To pass a turn of radius $r<s$ to this closure, first apply a turn
of radius $t$ strictly between $r$ and $s$. On the smaller closed
disk nearby points all use the same continuous rotation at $t$.
In either case the frontier of $C$ is preserved by rotation in the
corresponding open disk.

Use the [annulus bounds](supercritical-annulus-bounds.md) with a
common inner radius $a$ and intermediate radius $K$. For a centre $c$
and $a<|x-c|<s$, a turn power puts $x$ in the open overlap.
Take $r$ strictly between $U$ and $s$ large enough for both distances
to stay below $r$. The orbit of $x$ at $r$ is infinite by overlap
monotonicity. [Local shifts](../../TDCSG/Supercritical/LocalShifts.lean)
at an intermediate radius give arbitrarily small translations on one
fixed neighbourhood preserving membership in $C$ in both directions.

The [direction argument](../../TDCSG/Supercritical/FrontierDirection.lean)
takes a limit of normalized translations. Near $x$ the frontier
contains parallel short segments through each of its points. Two
crossing segments would force interior, impossible for the frontier
of a closed set. Thus a segment continues along any connected
portion of its line inside this annulus, by
[local line extension](../../TDCSG/Supercritical/FrontierChords.lean).

## Excluding frontier points

1. Let $d$ be the signed offset of a line from $c$. For
   $a<|d|\le K$, its whole open chord lies in the annulus.
   [Rotating the chord](../../TDCSG/Supercritical/AnnulusChord.lean)
   one step produces a crossing at distance
   $|d|/\cos(\pi/n)$ from $c$, strictly between $a$ and $s$.
2. For $|d|\le a$, orient the line as $c+w(t+id)$ so the point
   under study has positive parameter. Continue only along this
   component to $t=1.48$. The
   [line transfer](../../TDCSG/Supercritical/AnnulusTransfer.lean)
   rotates a neighbourhood of this point into the other disk,
   with offset in the forbidden range there.
3. The first two steps rule out frontier points with
   $a<|x-c|\le K$, since the offset is at most the distance to $c$.
   [AnnulusGeometry](../../TDCSG/Supercritical/AnnulusGeometry.lean)
   rotates every point farther out in the annulus into this excluded
   region of the opposite disk.

## Recovering the orbit closures

At least one distance to the centres is at least one, so the open
overlap misses the frontier. The open overlap is convex. Once $C$
meets it, $C$ contains all of it. By stability it also contains
all rotations of that open overlap around either centre. Taking
closures gives $K_s$. The reverse inclusion for orbits starting in
$K_s$ follows from compactness and invariance. A closed orbit reaching
a rim of the overlap enters the opposite annulus by a power of the
turn at that rim and then reaches the open overlap by another power.
This includes simultaneous rim contacts.

For $s>U$, strict infinitude is equivalent to membership of the seed
in some $K_r$ with $r<s$. Otherwise every smaller orbit lies in
the same finite union of the two rotation orbits. Conversely, from
such $K_r$ one reaches the open overlap at $s$ and has infinite
orbit already at $\max(r,U)$. At $s=2$ each noncentral open-union
point has distance $0<d<2$ to some centre. A nearest power makes
its squared distance to the other centre at most $4-2d+d^2<4$, using $\cos(\pi/n)\ge1/2$ for the order $n$ of
the chosen turn. The two distances after turning are both strictly
less than two. Their maximum yields the needed smaller core.

For $U<2$, the small-order comparison forces both orders to be at
least seven, so the common bounds at two apply. Here $K_2$ is the
whole closed union. Density propagates to larger radii by
[monotonicity](../../TDCSG/Supercritical/Descent.lean).
Below two a centre has finite orbit, whereas one dense orbit would
force all orbits in the union to be infinite.
