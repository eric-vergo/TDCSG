# Penrose crops in one interior fivefold orbit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Hearn’s observation concerns the interior orbit of one point just past the
first critical radius. We use zero as an explicit seed. The disk centres
are $-1,1$ and a forward turn rotates the corresponding closed disk clockwise
by $2\pi/5$. Write $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$,
$\tau=\varphi-1$, $R=\sqrt{3+\varphi}$ and $M=2E\mathbb Z[\zeta]$.

## The exact orbit near zero

For every $r>R$, throughout the open ball $B(0,r-R)$,

$$
\operatorname{Orb}_r(0)=\bigcup_{i=0}^{4}(\zeta^i-1+M)
\qquad\text{after restricting both sets to the ball}.
$$

For any $0\le\rho<r-R$ there is a common $s<r$ with two properties.
For each $d\in M$ there is a word for translation by $d$ whose tests
all pass at radius $s$ on the whole lens
$\{y:|y|\le\rho,\ |y+d|\le\rho\}$. Every affine word whose
endpoint from zero lies in $\overline B(0,\rho)$ has a representative
that passes every test at zero at radius $s$. These are strict tests
at $r$. [Lean theorem](../../TDCSG/Physics/SingleSeed.lean)

The critical split chord supplies valid translations from zero whose
endpoints approach $-E$. The empty word is the starting frame, so the
translations retain phase one. This is the same irrational circle
density that gives the critical chord’s infinite orbit, applied to
phase-preserving words. Let $u$ be such a word with displacement $a$.
Starting at $y$ instead of zero increases its required radius by at
most $|y|$. Thus points in the ball about zero go to a ball about $a$,
and the latter fits inside a ball about $-E$ of radius
$\rho+|a+E|$. Use the lens words there and reverse $u$ at the shifted
endpoint. The three words compose to the original translation.

For a prescribed affine motion $f$ from zero, translate coordinates
by $a$ to obtain the motion $z\mapsto f(z-a)+a$. It sends $-E$ within
$|f(0)|+2|a+E|$ of $-E$, by the isometry property of $f$. Realize
this motion by a strict word at $-E$, shift the itinerary from $-E$
to $a$ at a radius cost of at most $|a+E|$, and then conjugate back.
Choosing $a$ sufficiently near $-E$ makes these bounds uniform on
the closed ball of radius $\rho$. The affine normal form gives the
reverse orbit inclusion at every radius. [Local translations at the endpoint](physics-cloud.md)

## The tiles and their edges

Take either of the two one-sided Penrose tilings selected by the four
pentagonal windows. Use the unmarked unit rhombs with side directions
$\pm\zeta^j$. Fix a radius $L$ in the tiling plane and keep every tile
meeting $\overline B(0,L)$, including tiles crossing the rim. Their
corners lie in $\overline B(0,L+4)$ and are in $\mathbb Z[\zeta]$.
Multiply by $2E\tau^k$, fixing the placement at zero, rotating by
$\arg E$, and scaling lengths by $2|E|\tau^k$.

At every sufficiently large $k$ all corners of the resulting patch
are in the same orbit of zero. At that scale there is a common strict
word for each of the ten directed side vectors, usable on every edge
of that direction in the crop. The proof actually handles all bounded
cyclotomic sets and all their directed differences. One strict test
radius works throughout the crop and over all sufficiently large $k$.
[Lean crop and words](../../TDCSG/Physics/SingleSeedPenrose.lean) ·
[The two Penrose tilings](walls-tiling.md)

The Penrose selection here is the four-window rule. Orbit membership
alone includes arbitrarily small nonzero module displacements near
zero, because $2E\tau^k$ tends to zero. The unmarked Penrose tilings
are locally finite. A single orbit can also contain the incompatible
arrow configuration already exhibited below criticality. Neither the
choice of tiling nor its markings follows from membership and legal
edge motion. [Competing reachable patch](physics-rhombs.md)

## A restriction on rhomb scale at every radius

For a rhomb with edge vectors $d$ and $e=\pm\zeta^j d$,
$j\in\{1,2,3,4\}$, the orbit of zero can contain all four corners
only if $d,e\in M$. In particular, a rhomb of edge vector
$E\tau^k$ cannot occur at any radius. The same conclusion holds for
the fivefold rotations and negatives of that vector.

Give each of the four corners its affine class index. If all four
indices differ, then the sum of the four corresponding roots is
the negative of the remaining root. The parallelogram equation and
$M\subseteq2\mathbb Z[\zeta]$ would put this sum in
$2\mathbb Z[\zeta]$. This would make $1/2$ an algebraic integer, because
each root is a unit. Thus two class indices coincide.

If the coinciding pair are adjacent, one edge belongs to $M$, and
multiplication by $\pm\zeta^j$ or its inverse shows that the other
does too. If the pair are opposite corners, $d+e$ or $d-e$ belongs to
$M$. Every difference of orbit sites is an $E$-multiple in
$\mathbb Z[\zeta]$, since $\zeta^i-1$ is divisible by $\zeta-1$ and
$E=\zeta(1-\zeta)$. In particular $2d\in M$. It follows that
$(1+\zeta^j)d\in M$. The inverse of $1+\zeta^j$ is
$-\zeta^j-\zeta^{3j}$, giving $d\in M$. The half-size vector
$E\tau^k$ would force $1/2\in\mathbb Z[\zeta]$ because $\tau$ is a
unit. [Lean scale obstruction](../../TDCSG/Physics/SingleSeedRhomb.lean)

## Next test

The patch theorem is a reproducible placement from the explicit test
seed zero. Determining the seed, radius, scale, orientation and rule
used for Hearn’s visible overlay remains an empirical question. The
existing tile recovery uses a separate exterior observation. For the
interior experiment, compare a specified finite observation of the
ordered orbit with the prescribed Penrose crop and with the competing
patterns at the same scale. The local affine classification constrains
the geometry and a fixed observer could still select different subsets.
