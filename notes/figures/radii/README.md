# Two-disk radii in three paired plates

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../../LICENSE)

The centers are $-1$ and $1$. Each elementary move turns its own disk and
fixes points outside it. Closed-disk turns include the rim. Strict turns
require the input to lie in the open disk. The plates illustrate the
[order-seven endpoint and the large-order thresholds](../../supercritical-radii.md).

## 1. A strict orbit at contact

![Two heptagons with twelve vertices and four rim contacts beside the two-turn path that leaves the heptagons](01-necklace.svg)

The two order-seven heptagons share $q=i\tan(\pi/7)$ and $-q$. At radius

$$
N_7=\sqrt{\sec^2(\pi/7)+16\sin^2(\pi/7)}
$$

the twelve vertices are one strict orbit. They are the only exceptions to
strict density among seeds in the open union. Each heptagon has two
vertices that now also lie on the opposite disk's rim, shown with gold
rings. Let $A$ and $B$ be the counterclockwise turns about $-1$ and $1$.
The step $A$ takes $q$ to the upper left contact $p$, with $|p-1|=N_7$.
The closed-disk step $B$ takes $p$ off both heptagons. At $N_7$ all
closed-disk orbits starting in the closed union are dense there.
[Strict endpoint classification](../../../TDCSG/Continuation/Seven.lean) ·
[Closed endpoint proof](../../proofs/supercritical-seven-exact.md)

## 2. Four paths to the central ball

![Four source triangles and their images under the certified words, with the unique contact test in the six turns from vertex 04](02-cover.svg)

The sector reduction reaches the triangle with vertices $0$, $1$ and $q$,
up to symmetries that preserve norm and legal paths. The left diagram
subdivides this triangle. The right shows the actual image of each piece
under its word, with all four views at the same scale. Read words from
left to right. Lowercase $a,b$ are clockwise turns about $-1,1$ and
uppercase $A,B$ are their inverses. Vertex $ij$ has coordinates
$(i/4,j\tan(\pi/7)/4)$.

All twelve vertex paths reach $|z|\le43/100$. Every path except the one
from $04$ is legal at radius two. From $04=q$, the word begins with the
two turns shown in plate 1, so the second test is exactly $N_7$. Each
turn is affine on its disk, and every disk is convex. The vertex tests
therefore imply the whole-piece tests, at a common radius strictly below
$N_7$ for every source other than $04$.
[Four-triangle proof and exact checks](../../proofs/supercritical-seven-cover.md)

## 3. The overlap feeds the active core

![The mixed-order active core and finite orbits, beside a rotated lens and an ordering of the three equal-order thresholds](03-active-core.svg)

At orders $(220,221)$ and radius $3/2$, let $L$ be the closed overlap.
The teal region $K$ is the union of all $220$ left and all $221$ right
rotated copies of $L$, drawn as circular lenses. A seed belongs to $K$
exactly when its orbit meets $L$, and its orbit closure then equals $K$.
Zero lies in $L$. The fixed disk centers and the finite cycle about
$-1$ lie in the unshaded parts of their disks. The gold dots show
every fifth point of that $220$-point cycle at distance $1/4$ from $-1$.
[Active core classification](../../proofs/supercritical-active-core.md)

The lower right panel illustrates a separate result for **equal** orders
$n\ge111$. There $F$ is the first radius admitting an infinite orbit, $U$
is the first where every closed-overlap orbit is infinite, and $T$ is the
first where every closed-union orbit is infinite. They satisfy
$1<F<U<2=T$ and $U-F>3/n^2$. The drawing shows the inequalities with
schematic spacing.
[Equal-order threshold gap](../../proofs/supercritical-equal-gap.md)

## Reproduce the SVGs

Run this command from the repository root.

```sh
lean --run scripts/plates/RadiusPlates.lean
```

The [Std-only generator](../../../scripts/plates/RadiusPlates.lean) checks all
necklace vertices and opposite rim contacts, all test distances and endpoints
of the twelve certificate paths, the triangle areas, and all $220$ points of
the displayed finite cycle. The checks and plots use floating-point
arithmetic. The linked Lean theorems give the exact claims.
