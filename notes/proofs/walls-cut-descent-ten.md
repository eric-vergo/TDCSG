# Fifty-two sites at the tenfold overlap radius

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $U=\sqrt{34-14\sqrt5}$ be the [tenfold overlap threshold](../../TDCSG/Supercritical/TenCoverExact.lean).
With $\zeta=e^{2\pi i/5}$ take
$$
x=\sqrt5-2,\qquad y=13+2\zeta+6\zeta^2+10\zeta^3.
$$

**The endpoint price is $U$. A sharp finite barrier requires exactly
52 sites when rooted at $x$. No finite barrier at $U$ works from $y$.**
The word `BabbaBAbaB`, read left to right with uppercase for inverse
turns, attains this price. These statements are
[`TDCSG.Walls.FiniteCut.axial_ten`](../../TDCSG/Walls/CutDescentTen.lean).
Here $a$ is the clockwise left turn and $b$ the clockwise right turn.

## Two different strict orbits

* `Axial.strict_orbit` certifies the complete strict orbit of $x$.
  All 52 listed paths are valid already at $\sqrt{4-\varphi}$.
  Every pair of outputs has distance at least $1/100$. At each output
  and each centre, either the distance squared is at least
  $48-28\varphi=U^2$ or the clockwise turn stays on the list.
  This proves closure under all strict moves, since a reverse turn
  is nine forward turns about the same centre. The kernel checks the
  [cyclotomic arithmetic](../../TDCSG/CriticalRadius/Five/Cyclotomic.lean)
  and the path tests.
* The point $y$ lies within $9/100$ of $-0.73\zeta^2$ on the
  [critical chord](../../TDCSG/Supercritical/TenCoverChord.lean).
  The orbit there is infinite at $\sqrt{4-\varphi}$ and
  $\sqrt{4-\varphi}+9/100<U$. Replaying that orbit from $y$ makes
  its strict orbit infinite. Thus $y$ cannot lie in the strict orbit
  of $x$. The ten-letter path is valid on the closed disks at $U$.
  Together these facts prove equality of the price and show why a
  change of root cannot save any sites.

By `fifty_two_le_of_certified_ten`, every uniform budget at $U$
must be at least 52. For $U<r<2$ the [uniform optimum is ten](../../TDCSG/Walls/FiniteCutTen.lean).
Whether 52 suffices at $U$ is open. Two remaining tests are to bound
every finite strict orbit meeting the overlap and to exclude a pair
of infinite strict components at price $U$. The [sector triangles](../../TDCSG/Supercritical/TenCover.lean)
give a possible starting point for the first test. On an open
segment between different certified vertices, each closed prefix
disk test becomes strict by strict convexity. The axial seed is the
vertex where the 52-site orbit must be handled separately.

## Replay

The [downstream checks](../../scripts/walls/CutDescentTen.lean) verify
success at 52 and failure at 51 for this pair, and compare the next
interval. The axiom checks use only `propext`, `Classical.choice`
and `Quot.sound`.

```sh
lake build TDCSG.Walls.CutDescentTen
lake env lean scripts/walls/CutDescentTen.lean
```
