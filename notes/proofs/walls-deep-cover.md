# Middle-level covering radius and two exposure thresholds

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

In either one-sided Penrose tiling take the subset $D$ of vertices whose
normalized labels have weight 2 or 3. Its covering radius is exactly 1.
For the disks centred at $2p$, $p\in D$, say $p$ is exposed if its test
circle has a point strictly outside all the other disks. For $r>0$,
the [two thresholds](../../TDCSG/Walls/DeepSideThreshold.lean) are

* Every site is exposed exactly when $r<2(\varphi-1)$.
* At least one site is exposed exactly when $r<2$.

Both endpoints are excluded.

## Crossing rhombs

At a generic crossing the four labels have weights $n,n+1,n+1,n+2$
between 1 and 4. Both intermediate corners therefore belong to $D$.
Write a point of the rhomb as $z+av_i+bv_j$, $0\le a,b\le1$.
If $a\ge b$ its distance from $z+v_i$ is at most $1-a+b\le1$.
Otherwise use $z+v_j$. The [covering bound](../../TDCSG/Walls/DeepCover.lean)
passes to either one-sided model by matching a bounded patch large
enough to include the chosen vertex.

Conversely, vertices separated by $v_i$ belong to a
[common rhomb](../../TDCSG/Walls/PentagridEdges.lean). For a generic
grid the lifted labels differ by the corresponding basis vector.
Interpolating between their open grid cells gives a point incident to
both. Apply [coverage](walls-potential.md) to the midpoint of their
projections. At the resulting crossing, the supporting inequality for
the midpoint forces equality for both endpoints, so the crossing rhomb
contains both. The local rhomb detection test transfers this to either
one-sided model.

## A sharp hole

For $c=(3,1,-2,-2,1)$ one has $P(c)=\varphi^4$ and
$I(c)=5-3\varphi$. When $|u|\le1/100$, the shifted internal projection
has norm at most $4/25$. All five labels $c+e_i$ therefore meet the
level-two pentagon test. They supply points of $D$ exactly one unit
from $P(c)$.

For a [closer candidate](../../TDCSG/Walls/DeepCoverSharp.lean) $b$ in a
small generic shift put $d=b-c$. Its weight is 1 or 2, $|P(d)|<1$ and
$|I(d)|\le\varphi+4/25$. Parseval gives $\sum d_i^2<3$. Weight one
forces a unit step. Weight two forces two positive steps with distinct
indices. Adjacent indices give physical norm $\varphi$. Indices $i,i+2$
give internal projection $-\varphi v_{2i+2}$. Even adding the shifted
$I(c)$ leaves the component along $v_{2i+2}$ below $-\varphi^2/2$,
outside the level-three pentagon. Thus the open unit disk is empty in
all sufficiently small generic shifts and hence in both one-sided models.

## Contact circles

The [horizontal clearance](walls-clearance.md) applies to each pair in
either one-sided model by simultaneous generic realization. The direction
depends only on the tested label, so it works for the entire set.
The explicit 18-site ring shows that even a simple unit walk can block
its terminal contact at and above the first threshold.

For the [second threshold](../../TDCSG/Walls/DeepCoverContact.lean),
each of the five neighbours of the empty disk has an exposed inward
contact when $r<2$. Indeed, for its direction $v$ and any competing
displacement $w$ from $P(c)$,
$$
|(2-r)v-2w|^2-r^2=2(2-r)|v-w|^2+2r(|w|^2-1)>0.
$$
Local finiteness gives an open arc. At $r\ge2$ the scaled covering
bound supplies a centre within two of every point. To exclude the tested
centre even at equality, approach the contact radially from outside.
Only finitely many other centres can cover these nearby points, so their
closed disks cover the limit as well.
