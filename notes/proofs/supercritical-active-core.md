# The common closure of the infinite orbits

Eric Vergo and OpenAI GPT-6.3 Astra

Let $L$ be the closed overlap of the disks of radius $r$ centered at $-1$ and
$1$. Let $A$ and $B$ be the full-plane rotations about these centers by
$-2\pi/m$ and $-2\pi/n$. Define the **active core**

$$
K=\bigcup_{i=0}^{m-1} A^i(L)\ \cup\ \bigcup_{j=0}^{n-1} B^j(L).
$$

For $m,n\ge110$ put $k=\min(m,n)$. Whenever

$$
r\ge\min\left(1+\frac{110}{k},\sqrt{1+\frac{40000}{k^2}}\right),
$$

the [classification in Lean](../../TDCSG/Supercritical/ActiveCoreDensity.lean#L164)
gives exactly two cases for every seed in the plane.

1. **Inside $K$**, the orbit is infinite and its closure equals $K$.
2. **Outside $K$**, a seed belonging to a disk has just its rotation orbit in
   that disk. A seed outside both disks is fixed.

Both bounds include equality. They are sufficient conditions for the classification.
At $r\ge2$ the core is the entire closed union. Below two, both centers are fixed,
so the distinction between the core and the full union matters. For example, at
$(m,n)=(151,150)$ and $r=5/3$ the quadratic bound holds with equality, and zero
has an infinite orbit while each center has a singleton orbit.

## Which seeds can reach the overlap?

The [geometric statements](../../TDCSG/Supercritical/ActiveCore.lean#L56)
hold independently of the displayed radius bound. Compactness follows from the
finite union formula. If a point is in a left rotation of the overlap, the left
turn stays within that family of images. A right turn can move it only if it is
already in the overlap, in which case the result is in a right rotation of the
overlap. The same reasoning applies with left and right exchanged. Since each
turn has finite order, its inverse also preserves the core.

Every power used in the definition of $K$ acts inside its own disk, so it can
be reversed by legal moves. Thus membership in $K$ is equivalent to the orbit
meeting $L$. Outside $K$, a point in one disk never reaches the other disk.
This gives the [exact finite orbit formula](../../TDCSG/Supercritical/ActiveCore.lean#L131).
The Lean definition uses all nonnegative powers, which also covers an order
of zero under the library's convention that this turn is the identity.

## Why a common reachable region determines the closure

Suppose $r>1$, both orders are positive, every overlap seed can reach a region
$U$, and the orbit from each point of $U$ approximates all of $U$.
The [transfer theorem](../../TDCSG/Supercritical/ActiveCoreDensity.lean#L104)
shows that every orbit from $K$ has closure $K$.

Fix a seed in $K$ and let $S$ be its orbit closure. Compactness and invariance
give $S\subseteq K$. The seed reaches $L$ and hence $U$, so $U\subseteq S$.
To pull this inclusion back along a target's path to $U$, we need a path
whose turns remain valid at a slightly smaller radius.

A dense set of targets avoids every circle of radius $r$ with algebraic center.
Indeed, the algebraic centers are countable and each circle is closed with empty
interior. Put $N=\operatorname{lcm}(m,n)$. Both turns are powers of the
corresponding turns of order $N$. In this equal-order group every contact with
a rim pulls back to one of the excluded circles, so the original mixed-order
orbit also avoids both rims. Each point on such an orbit can therefore be
reached using a common smaller radius along its finite path.

For one of these targets in the open overlap, take its path to $U$. The path
reverses on $S$ because it is valid at a smaller radius. Thus the target lies
in $S$. Density and closedness give all of $L$. Each power about one center
can likewise be followed on $S$ from a point of the open overlap. The full-plane
power is continuous, so approximating the closed overlap by its interior gives
every image in the definition of $K$.

## Two choices of region

For $r\le2$ the [linear margin](../../TDCSG/Supercritical/ActiveCoreDensity.lean#L126)
uses the open ball of radius $10/k$ and [density on a central ball](supercritical-large-local.md).
The [quadratic margin](../../TDCSG/Supercritical/ActiveCoreDensity.lean#L140)
uses the [thin closed rectangle](supercritical-quadratic-local.md).
For $r\ge2$ the known density theorem on the whole union applies.
