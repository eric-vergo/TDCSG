# Three polygons per disk at orders ten and twelve

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $U_n$ for the infimum of the positive common radii at which every
seed in the closed overlap has infinite orbit. Put $t=\pi/n$ and
$d_n=\sqrt{\sec^2 t+16\sin^2 t}$, the necklace radius. The
[Lean proofs](../../TDCSG/Supercritical/PolygonTrap.lean)
`polygonTrap_ten` and `polygonTrap_twelve` give

$$
d_{10}<\sqrt{34-14\sqrt5}\le U_{10},
\qquad
d_{12}<\sqrt{44-24\sqrt3}\le U_{12}.
$$

Both bounds come from the same finite configuration. Write $D$ for
the squared lower bound in the appropriate order.

## Two coordinates for one point

Use $u=z+1$ about the left center and $u=1-z$ about the right.
A turn in either disk multiplies its own coordinate by $e^{-2it}$.
Switching to the opposite coordinate sends $u$ to $2-u$.

Take $A_k=ae^{ikt}$ and $B_k=be^{ikt}$ for even $k$, and
$C_k=ce^{ikt}$ for odd $k$, with indices modulo $2n$. Let $P$ be
the union of these three regular polygons' vertex sets.

| $n$ | $a$ | $b$ | $c$ | $d_n^2$ |
|---|---|---|---|---|
| 10 | $\sqrt5-1$ | $3-\sqrt5$ | $2b\cos t$ | $(40-12\sqrt5)/5$ |
| 12 | $2\sqrt3-2$ | $4-2\sqrt3$ | $\sec t$ | $16-8\sqrt3$ |

In both cases $a+b=2$, $1<a$, and $\max(a^2,b^2,c^2)\le d_n^2<D$.
For example $c^2$ equals $20-8\sqrt5$ and $8-4\sqrt3$ respectively.
The inequalities follow by squaring or using
$2.236<\sqrt5<2.237$ and $1.732<\sqrt3<1.733$.

## Which vertices can switch?

For $d_n\le r<\sqrt D$, all switches with $|2-u|\le r$ appear
in the table, including their conjugates. The arrows are reversible.

| $n$ | Axial pair | Pair on one polygon | Pair on two polygons |
|---|---|---|---|
| 10 | $A_0\leftrightarrow B_0$ | $A_2\leftrightarrow A_{-2}$ | $B_2\leftrightarrow C_{-1}$ |
| 12 | $A_0\leftrightarrow B_0$ | $C_1\leftrightarrow C_{-1}$ | $A_2\leftrightarrow C_{-3}$ |

For the decagon $a\cos(2t)=1$, $b\cos(2t)+c\cos t=2$ and
$b\sin(2t)=c\sin t$. For the dodecagon $c\cos t=1$ and
$c\cos(3t)=c\sin(3t)=\sqrt3-1$. Consequently
$a\cos(2t)+c\cos(3t)=2$ and $a\sin(2t)=c\sin(3t)$.
These identities verify the arrows.

The opposite squared distance of a vertex $\rho e^{ikt}$ is
$\rho^2+4-4\rho\cos(kt)$, increasing with $|k|$ up to $n$.
Here are the first omitted nonnegative indices and their distances squared.

| $n$ | $A$ | $B$ | $C$ |
|---|---|---|---|
| 10 | $A_4$, $4$ | $B_4$, $26-10\sqrt5$ | $C_3$, $34-14\sqrt5$ |
| 12 | $A_4$, $24-12\sqrt3$ | $B_2$, $44-24\sqrt3$ | $C_5$, $4$ |

Thus all omitted distances squared are at least $D$. The strict upper
endpoint matters because disk membership includes the boundary.

## From the trap to the threshold

The finite set $(P-1)\cup(1-P)$ is preserved by both disk turns.
Indeed, outside the active disk a point is fixed. Inside, the switch
table places the point in the appropriate chart if needed, then the
turn subtracts two from its index. The axial seed $p=a-1$ has
distances $a,b$ and belongs to the overlap.

The [necklace lower bound](../../TDCSG/Supercritical/EqualGap.lean)
gives $d_n\le U_n$, and [attainment](../../TDCSG/Supercritical/Domains.lean)
gives universal infinitude at $U_n$. If $U_n<\sqrt D$, the finite orbit
of $p$ at $U_n$ contradicts attainment.

## Counting the orbit

The following count supplements the Lean finiteness proof. Each chart
has $3n$ distinct vertices because the radii are positive and distinct.
The switch table lists eight common points in either order, counting
both directions and conjugates. Each polygon is a full legal cycle.
At order ten the two $A$ cycles meet each other, each meets the opposite
$B$ cycle, and each $B$ cycle meets the opposite $C$ cycle. At order
twelve the two $C$ cycles meet each other, each meets the opposite
$A$ cycle, and each $A$ cycle meets the opposite $B$ cycle. Hence the
six cycles form one orbit of $6n-8$ points, giving 52 and 64 respectively.

## Reproduction

With $\zeta=e^{2\pi i/n}$, the two axial seeds are
$-1+2\zeta^2-2\zeta^3$ and $-3+4\zeta-2\zeta^3$.
The [exact engine](../engine.md) uses coefficients in ascending powers
of $\zeta$ and reports squared radii.

```sh
lake build TDCSG.Supercritical.PolygonTrap tdcsg-orbit
B=.lake/build/bin/tdcsg-orbit
"$B" thresholds -n 10 --start pow:-1,0,2,-2 --cap 10000 --max-steps 5 --format lines
"$B" thresholds -n 12 --start pow:-3,4,0,-2 --cap 10000 --max-steps 5 --format lines
```

At order ten the engine finds 52 points at $20-8\sqrt5$ and reaches
the cap at $48-28\varphi=34-14\sqrt5$, where $\varphi=(1+\sqrt5)/2$.
At order twelve it finds 64 points at $16-8\sqrt3$ and reaches the
cap at $44-24\sqrt3$. A capped run certifies only the presence of at
least 10,000 points in that individual orbit.
