# An attained hole and the exact covering radius

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $τ=φ-1$. The [upper bound](walls-rhomb-radius.md) holds in every
unit rhomb tiling. [RhombHole](../../TDCSG/Walls/RhombHole.lean) proves
that a single thick rhomb forces equality.

Let the thick tile have base $z$ and unit edge vectors $u,v$ at 72 degrees.
The point $c=z+(u+v)/(φ+1)$ lies at distance $τ$ from $z,z+u,z+v$ and
at distance one from $z+u+v$. Those are all the vertices on the tile.

Suppose an outside vertex $p$ is nearer than $τ$. The Gram matrix of the
edges has diagonal one and off-diagonal $τ/2<1/2$, so each coefficient of
$p-c$ in the edge basis has absolute value at most $2‖p-c‖<4/3$. Since
$1/3<1/(φ+1)<1/2$, the quarter point $q=c+(p-c)/4$ still lies in the
tile. But $‖q-p‖<3τ/4<1/2$, contradicting
[separation from nonincident rhombs](walls-rhomb-star.md).

## Finding the tile uniformly

For a generic pentagrid, raise heights zero and one at the origin to their
ceilings. Both changes have magnitude at most one. The same Gram matrix
bound gives a crossing within four of the origin. The tile base differs
from five halves times the crossing by at most five, so its norm is at
most fifteen. All four corners lie in the radius-seventeen patch. Agreement
on that patch transfers a thick tile to either one-sided limit.

Thus the closed disks cover exactly for radii at least $τ$ in unit
coordinates, and $2τ$ after doubling the centres. This last value satisfies
$2τ<2<√(3+φ)$. The [critical radius theorem](../../TDCSG/CriticalRadius/Five.lean)
therefore gives a finite two-disk group at this covering threshold.
Geometric covering alone does not imply dense disk orbits.
