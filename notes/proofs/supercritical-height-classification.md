# Which overlap thresholds lie below two?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $m,n$ be admissible orders. Each is at least three, and their least
common multiple is five or at least seven. With centres at $-1,1$, write
$U$ for the threshold for every closed overlap seed to have infinite orbit.
Write $T$ for the corresponding threshold on the closed union.

[AllHeight](../../TDCSG/Supercritical/AllHeight.lean) proves
`TDCSG.Supercritical.overlapSuperRadius_lt_two_iff`,

$$
U<2\quad\Longleftrightarrow\quad
\min(m,n)\ge7\ \text{ and }\ (m,n)\ne(7,7).
$$

In all these cases $U\le1.98$. This gives a uniform gap below two.
It leaves the exact value of $U$ open for many pairs.

## The order split

If either order is at most six, then $U=T\ge2$ by the
[overlap comparison](../../TDCSG/Supercritical/OverlapMono.lean).
At $(7,7)$ the [necklace formula](../../TDCSG/Supercritical/SevenExact.lean)
gives $U>2$. Three height arguments cover the rest.

| Orders | Upper bound argument |
| --- | --- |
| Equal, from eight on | [Exact small cases and cyclotomic heights](supercritical-height.md) |
| Distinct, both at least seven and one at least twenty | [Two switches with a common relative turn](supercritical-height-mixed.md) |
| Distinct, both from seven through nineteen | [Finite sector covers with two or four switches](supercritical-height-boxes.md) |

All three establish infinitude for every seed of the closed overlap at
$1.98$. The boundary of each disk is included.

## Density at two

Whenever $U<2$, the formula $T=\max(2,U)$ gives $T=2$. Both closed-union
density infima are also two. For each positive radius $r$ choose the seeds
from the closed union, the open union or the closed overlap. In all three
cases the following are equivalent for the closed action.

1. Some seed has orbit dense in the closed union.
2. Every seed has orbit dense in the closed union and the seed set is nonempty.
3. $r\ge2$.

The [annulus density argument](supercritical-annulus-density.md) gives
attainment at two on the closed union. The [domain equivalences](../../TDCSG/Supercritical/Domains.lean)
transfer both density statements. In Lean the theorems are
`superRadius_eq_two_of_seven_le`, `density_radii_eq_two_of_seven_le` and
`density_iff_of_seven_le`.

For strict tests at radius two, the orbit is the union of the orbits at
all smaller radii, written `Annulus.smaller m n 2 p`. It is dense in the
closed union exactly when $p$ is in the open union and differs from both
centres. All remaining strict orbits are singletons. See
`closure_smaller_two_iff_of_seven_le` and
[AnnulusStrict](../../TDCSG/Supercritical/AnnulusStrict.lean).
The classification concerns $U<2$. Equality $T=2$ can hold also when
$U=2$, and the proof of density here needs the strict inequality for $U$.
