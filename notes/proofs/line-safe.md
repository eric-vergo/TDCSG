# One surviving component for every central crop

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the order-five rotations of the two closed disks centered at $-1,1$
in the [two-disk problem](https://arxiv.org/abs/2302.12950). Write
$R=\sqrt{3+\varphi}$ for their first infinite-orbit radius. A forbidden
set $D$ removes vertices. The [component](../../TDCSG/Walls/ThinWallBasic.lean)
$C_r(a)$ consists of endpoints of signed words from $a$ whose every
prefix, including the empty one, lands outside $D$.

**Theorem.** Let $r>R$ and prescribe any infinite orbit at radius $r$.
If $D$ is closed and has zero one-dimensional Hausdorff measure, then
for every $\delta>0$ that orbit contains an $a\notin D$ with
$|a|<\delta$ such that

$$
\overline{C_r(a)}\supseteq
K_r=\overline{\{z:T(z)<r\}}\supseteq \overline B(0,r-R),
$$

where $T(z)$ is the first radius giving $z$ an infinite orbit.
Here $K_r$ is the [common accumulation set](../../TDCSG/Walls/CutDescentLimits.lean)
of the infinite orbits by `common_limits`. The same conclusion holds
for all closed countable sets, and even for closed sets whose five
height images have empty interior. In
[LineSafe](../../TDCSG/Walls/LineSafe.lean), the declarations are
`all_crops_of_null`, `all_crops_of_countable` and `all_crops` in
`TDCSG.ThinWall`.

## Choosing an actual anchor

Let $E$ be the direction vector of
[the critical chord](../../TDCSG/Suspension/Itinerary.lean)
and $\zeta$ the primitive fifth root used in the disk model.
The hypothesis `ThinHeights` tests the five functions
$h_j(z)=\operatorname{Im}(\zeta^jz/E)$, $0\le j<5$.
Each is Lipschitz. A set of zero length therefore projects to a null
subset of the real line, proving `thinHeights_of_null`.
No compactness of $D$ is required.

The [three return words](../../TDCSG/Suspension/ItineraryValidity.lean)
move points of the half-open chord $[-E,E)$ by translations.
In the coordinate $t=2s-1$ at $tE$ the induced map on $0\le s<1$
adds $\varphi-1$ modulo one. At a shift $a$ with $|a|<r-R$, each
prescribed return still has cost at most $R+|a|<r$ by the Lipschitz
bound for word cost. The affine action translates the shifted point
by exactly the original displacement.

For an unrestricted prefix motion $g_u$ define

$$
B_u=\{a:\exists t\in[-1,1],\ g_u(a+tE)\in D\}.
$$

[LineSafeChord](../../TDCSG/Walls/LineSafeChord.lean) proves
`badShift_closed` by projecting out the compact parameter interval.
Write $g_u(z)=\zeta^kz+b$. Choose $j$ with $j+k=0\pmod5$.
If an open ball of shifts about $a$ were bad, perturbing $a$ by
$i sE$ for small real $s$ would give an interval of forbidden heights
$h_j(g_u(a))+s$, independent of the witnessing $t$. Thus $B_u$ has
empty interior. The complement of the union for the finite family
`chordPrefixes` is open and dense by `safeShifts_open` and
`safeShifts_dense`. This set is independent of $r$.

The prescribed orbit is dense in the central disk by
[OrbitMeter](../../TDCSG/Walls/OrbitMeterBase.lean).
It therefore meets that open set arbitrarily near zero. This use
of finitely many prefixes matters since a dense countable orbit may
miss a dense countable intersection of open sets. From each such
anchor the irrational return starting at $s=1/2$ gives a dense walk
on the shifted chord. The lemma `chord_subset` needs only avoidance
of the finite prefix segments and the strict shift bound.

## From a chord to the full accumulation set

For each word now choose $j+k=1\pmod5$. Then
$h_j(g_u(a+tE))=h_j(g_u(a))+t\operatorname{Im}\zeta$.
The slope is nonzero. The parameters hitting $D$ form a closed set
with empty interior. By Baire's theorem choose one $z=a+tE$ on the
open chord with $|z|<r-R$ avoiding $D$ under **every** unrestricted
word. We need only $z\in\overline{C_r(a)}$.

For a target $y$ with $T(y)<r$, take
$\max(R+|z|,T(y))<s<r$. By `infinite_orbit_add_dist` the orbit
of $z$ at $s$ is infinite. Each endpoint there has an all-active
spelling of cost at most $s$, obtained by dropping idle letters.
The strict cost bound at $r$ and avoidance of closed $D$ persist for
that spelling throughout a neighborhood of $z$. Apply the word to
component points approaching $z$. Continuity puts the endpoint in
$\overline{C_r(a)}$ by `closure_word`. The closure of this smaller
orbit contains $y$. Taking closures proves `spread`, and hence
`safeShifts_dense_component`.

## Capacity and limits

For every $\rho>0$, the same anchor supplies all finite banks in
$C_r(a)\cap B(0,\rho)$. At logical dimension $k\ge2$ the admissible
widths without a prescribed margin are exactly $m\ge2k$.
For $0<\rho\le r-R$, `dense_crop` gives the entire closed disk
as the crop closure. The [sharp clearance theorem](clearance-lower.md)
then permits a positive clearance $\epsilon$ at width $2k$ exactly when
$\epsilon<\rho\sin(\pi/(4k))$. Equality fails at every width.
The crop restricts endpoints. Intermediate vertices may leave it,
and the anchor need not lie in it. The proof gives neither a bound
on word length nor an assertion about a preselected anchor.

The [public checks](../../scripts/walls/LineSafe.lean) use $r=R+1$.
`punctured` removes zero itself and tests one anchor for all widths
and crops. `sharp` tests the full unit disk and the excluded qubit
limit. `remove_orbit` shows why countability alone fails by taking
the prescribed orbit as $D$. The checked declarations use only
`propext`, `Classical.choice` and `Quot.sound`.
