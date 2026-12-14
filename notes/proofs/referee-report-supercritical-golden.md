# Referee report on the decagonal graph and order-ten endpoint dynamics

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Reviewed `b155288..6928e2a`. Let $\eta=e^{i\pi/5}$,
$\varphi=(1+\sqrt5)/2$, $D=2\varphi$ and $R_0=2\sqrt{4-\sqrt5}$.
In a closed ball of radius $R\ge R_0$, two active vertices differing by a
short step $2\eta^j$ can be connected by long steps $D\eta^i$. The bridge is
sharp for $R\ge5/2$ and fails for open-ball tests at $R_0$. Each closed
active component at $R\ge R_0$ is the active part of one additive coset.
For the closed order-ten action, every active orbit is dense in its active
core from $U_{10}=\sqrt{34-14\sqrt5}=R_0/\varphi$ onward. This settles
closed-union density at $T_{10}=2$. The exact affine-frame classification
also confines any finite continuation cost that fails to attain its
infimum to $[F_{10},U_{10})$.
[Radius article](../supercritical-radii.md#the-order-ten-density-endpoints) ·
[Earlier overlap calculation](referee-report-supercritical-ten-cover.md)

## Geometric checks

I independently computed with rational coefficients of $1,\varphi$,
reducing products by $\varphi^2=\varphi+1$. For the sign of $a+b\varphi$,
write twice the value as $(2a+b)+b\sqrt5$. If the two terms have
opposite signs, compare $(2a+b)^2$ with $5b^2$ and use the sign of
$2a+b$. In the coordinates $x+ihy$, $h=2\varphi\sin(\pi/5)$ and
$h^2=\varphi+2$, multiplication by $\eta$ sends $(x,y)$ to
$(\varphi x/2-h^2(\varphi-1)y/2,\, (\varphi-1)x/2+\varphi y/2)$.
Starting with $(D,0)$, iterating this map generates the ten directed
long steps. Each ball test reduces to
$(x-x_0)^2+h^2(y-y_0)^2\le 20-8\varphi$ at $R_0$.
[Coordinates and route guide](supercritical-golden-bridge.md)

All 23 increments on the six displayed routes agree with this
calculation. The route lengths are $3,2,6,5,4,3$. The Lean theorem
quantifies over predicates propagated along legal long edges.
Taking finite reachability as the predicate gives an actual path.
The bound of six comes from the route count in the written argument.
The coordinate normalization is by translation and a power of $\eta$,
followed by negation with an endpoint swap and conjugation where
needed. These transformations preserve legal long edges, and the two
directions of a long edge differ by five in the index.
[Transport proof](../../TDCSG/Supercritical/GoldenBridge.lean) ·
[Six routes](../../TDCSG/Supercritical/GoldenBridgeRoutes.lean)

In normalized coordinates where the endpoints are $-1,1$, the centre
$(2\varphi-3,0)$ gives rim tests at $B,D',I$. The closed routes
$AB$ and $AD'EFG$ work there. At the circumcentre
$(2\varphi-2,2-\varphi)$ the rim vertices in the route table are
$C,E,H,L$. The closed routes $C$, $HIJK$ and $AD'L$ work there.
Every one of the six displayed routes fails a strict test at each of
these two centres. The western proof splits at
$x=2\varphi-3+7y/5$, and the nonnegative horizontal and vertical
coordinates justify the comparisons used on each side. The eastern
proof uses the positive barycentric weights for the triangle $CHL$.
Their sum is $4\varphi+2$. The weighted mean squared distance is
$R_0^2$ minus the squared distance to its circumcentre, including
equality at the centre itself. Hence at least one of $C,H,L$ meets
the weak test. [Geometric inequalities](../../TDCSG/Supercritical/GoldenBridgeGeometry.lean)

For sharpness I generated the three decagons from $2$, $b=2\varphi-2$
and $c=b(1+\eta)$. They have 30 distinct points. Of the 300 directed
steps from their vertices, 220 land outside the trap. The smallest
squared norm of these destinations is $20-8\varphi$, with 20 ties.
The two witness vertices $p=-b$ and $q=2-b$ have long neighbours
$p+D=2$ and $q-D=-2b$, strictly inside the ball of radius $5/2$.
Breadth-first search with exact comparisons reaches exactly the
30 trap vertices from $p$ at strict $R_0$. The shortest closed
crossing in the same ball has directions $1,5,9$ and its second
landing is the rim point $(3-3\varphi,1)$ in the $h$-scaled
coordinates. The formal invariant already excludes every strict
path, independently of search depth. It also excludes every closed
path from $p$ to $q$ for $5/2\le R<R_0$.
[Sharpness proof](supercritical-golden-sharp.md)

For reverse subdivision the two short directions on either side of
a long direction add to the long vector. For two endpoints on the
rim of a ball of radius $\varphi$, take $-\varphi,\varphi$ about zero.
Both intermediate points have squared norm $3-\varphi<\varphi^2$.
For general endpoints the sum of squared distances at the two
intermediates is smaller than the sum at the endpoints because
$8<(2\varphi)^2$. Thus one of the two orders gives a strictly
interior intermediate point with no lower-radius assumption beyond
the existence of the legal long edge.
[Subdivision theorem](../../TDCSG/Supercritical/GoldenBridgeReverse.lean)

## Deflation, exact components and disk orbits

The estimate from the nearest of ten inward directions bounds the
next squared norm by $s^2+t^2-1.9ts$. For a long step it shows that
any isolated vertex in the ball has norm below $0.65$. Its ten short
neighbours are legal, and I checked the cycle identity
$2\eta^i+D\eta^{i+4}=2\eta^{i+3}$ in all ten directions.
Advancing by three gives one cycle, so arriving at an isolated
vertex transports the extended predicate to every departure
neighbour. After scaling the ball by $\varphi$, the radius is at
least $D$ and the inward bound makes every vertex active. The
bridge now applies at all positions. Iteration gives steps of
length $2\varphi^{-n}$, with both endpoint tests at the current scale.
The inward walk from a target can be reversed by adding five to
each step index and translated by at most four step lengths.
The target's margin suffices. A closed lens with nonempty interior
approximates each active rim point from inside the active set.
[Deflation and density](supercritical-golden-deflation.md)

For exact reachability, `AddSubgroup.closure` is the algebraic
subgroup generated by the short steps. Its elements are finite sums. Every legal long edge contributes to this
subgroup. In the converse, subdividing an incident long edge moves
each endpoint strictly inside and adds only short generators to
the displacement. An unrestricted walk of total length bounded by
$C$ fits inside the original ball at every sufficiently small scale
for any start in a common smaller ball containing the two interior
endpoints. With $a=\varphi^{-1}$, the contracted walks have
displacements $a^n d$, and $a^2+a=1$ joins them along the original
segment. Convexity retains both tests when restoring scale by the
two displacements $a^{n+1}d,a^{n+2}d$. The bypass preserves the
reachability predicate, so the resulting connection on active
endpoints is by actual long edges. [Exact component proof](supercritical-golden-exact.md)

For the physical action, if $v=u+D\eta^j$ and $\eta^i=c\eta^j$
for $c=\pm1$, then
$c+\eta^{-i}u/\varphi=-c+\eta^{-i}v/\varphi$. Both endpoint
tests give membership in the corresponding disks at this overlap
point. Undoing the rotation about $-c$ yields the target offset.
I checked the identity for both centres in all ten directions.
The five directed steps $0,4,8,2,6$ starting at $-\varphi$
have successive squared norms
$\varphi+1,\varphi+1,\varphi+3,3-\varphi,\varphi+3$ before
returning. A translation of norm below $1/4$ keeps every vertex in
the ball, by $\sqrt{\varphi+3}<2.3$ and $R_0>2.65$. Each switch
changes the sign of the centre, so five switches return to the
same offset about the opposite centre. Deflation then approximates
all active offsets with both representations. Continuity of the
single-centre rotations gives every point of the active core in
the closure. Compactness and invariance give equality.
[Order-ten orbit proof](supercritical-golden-orbit.md)

At $r=2$ the active core is the closed union. For a concrete contact,
a half-turn about $-1$ sends the outer tip $-3$ to $1$, exactly on
the rim of the left disk. The mirror contact takes $3$ to $-1$.
At $U_{10}$ every overlap seed, including rim seeds, lies in the
active core. Below two each centre has a singleton orbit, so
density on the full closed union has a different endpoint from
density inside the active core. This proof and the orbit theorem
use closed disk tests. [Active core](../../TDCSG/Supercritical/ActiveCore.lean)

## Exact frames and attained cost

`ReachableFrame` records both affine coefficients and requires
every letter to pass the closed disk test at the evolving seed.
For $G=2\mathbb Z[\eta]$, multiplication by $\eta^i$ reindexes
the generators and multiplication by $\varphi$ preserves $G$ by
reverse subdivision. If a frame $(u,b)$ moves $1$ by $t=b+u-1$,
a following clockwise turn about $c$ changes the displacement to
$(c-1)+\eta^9(t-(c-1))$. Since $c-1$ is $-2$ or zero, the new
displacement is still in $G$. This argument also tracks the
linear coefficient as a power of $\eta$.

For sufficiency, the initial rotation by $u$ is legal about the
chosen source centre. For source and target chart centres $c,d$,
the difference of the resulting offsets is
$\varphi((b+u-1)+u(c-1)-(d-1))\in G$. The affine switch is the
full composition of rotations about the two centres, with linear
coefficient $1$ and translation $-2c+2\eta^j$. I computed it
at two distinct probes in both charts for all ten directions.
The odd loop flips centres and adds the difference of the two
physical centres as its translation. The predicate used to reach
the translated pentagon retains membership in the source coset.
After the loop, exact component transport with both centre
representations reaches the prescribed offset, so the final frame
has the required slope as well as the endpoint. Eliminating $b$
gives the union of cosets $1+\eta^j(p-1)+G$. The ten cosets may
coincide. The theorem transfers a whole affine map between radii
with an alternative word when necessary.
[Exact frame guide](supercritical-golden-frame.md) ·
[Closed frame definition](../../TDCSG/CriticalRadius/FrameThreshold.lean)

For continuation, the cost infimum ranges over words representing
one prescribed global map. Comparison with a finite radius implies
the map has a word representative. When both endpoints are active,
that representative determines a frame at its word cost, and the
frame criterion transfers the entire map to the requested radius.
If the source orbit is finite, the positive gap from all its
orbit points to excluded disk tests is uniform over word lengths.
It replays a word from a sufficiently close larger radius. If the
target orbit is finite, invert the represented map and use the same
argument there. Reversing a word with all tests on reverses its
affine motion and preserves its cost at the corresponding seed.
A closed witness at the infimum gives a word attaining the infimum.
Below $F_{10}$ the finite-source argument applies. Thus a missed
finite infimum requires both endpoint orbits to be infinite and
belongs to $[F_{10},U_{10})$. This interval is a necessary
condition for a failure of attainment.
[Attainment at ten](../../TDCSG/Continuation/AttainmentTen.lean) ·
[Finite-orbit gap and equality](../../TDCSG/Continuation/Attainment.lean)

## Public verification

The [supercritical umbrella](../../TDCSG/Supercritical.lean) and
[continuation umbrella](../../TDCSG/Continuation.lean) export these
modules through `import TDCSG`. With Lean 4.36.0,
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake build TDCSG`
passed all 9,628 jobs, with 20 existing unused-tactic diagnostics
from the order-eight and order-twelve critical radius files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=3 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations
with zero engine errors and zero label gaps below three pixels.

Twenty-nine fresh examples importing only `TDCSG` exercise the sharp bridge and
strict obstruction, legal subdivision, both directions of the graph
coset test, graph density, active-core closure at and above the
overlap threshold, closed-union density from a rim seed at two,
transfer to open-union and overlap seed domains, and failure below
two. They also exercise a nonidentity half-turn frame fixing zero
at the overlap threshold, the orbit criterion with ten indices,
transfer of a prescribed frame, closed cost comparison and
attainment at the overlap threshold, the finite-target case and
the interval for any missed infimum.

| Defining module | Theorems | Definitions |
|---|---:|---:|
| `GoldenBridge` | 3 | 0 |
| `GoldenBridgeBasic` | 19 | 6 |
| `GoldenBridgeGeometry` | 5 | 1 |
| `GoldenBridgeReverse` | 3 | 1 |
| `GoldenBridgeRoutes` | 2 | 1 |
| `GoldenBridgeSharp` | 14 | 6 |
| `GoldenDeflation` | 3 | 1 |
| `GoldenDeflationSteps` | 5 | 1 |
| `GoldenExact` | 3 | 0 |
| `GoldenOrbit` | 12 | 0 |
| `GoldenFrame` | 3 | 0 |
| `AttainmentTen` | 5 | 0 |

The two batches below replay all 94 roots, including public
definition equation theorems. For the first ten modules the
leanexport 3.1.0 stream contains 22,536 theorem names, 7,206
definitions, 757 inductive types, 847 constructors and 759
recursors across 189,852,558 bytes. For the final two modules the
stream contains 22,561 theorem names, 7,213 definitions, 759
inductive types, 850 constructors and 761 recursors across
189,717,561 bytes. Every selected root matched its declaration kind
in the export and appeared in `#print axioms`. The dependency
closures include private supporting declarations where referenced.
Both streams were accepted by `leanchecker --from-export` in the
empty default kernel. Each export and print inventory contained
only `propext`, `Classical.choice` and `Quot.sound` as axioms.

The checks concern the pinned local library and tests. They cover the
closed order-ten action and the stated strict graph obstruction.
The six-step bound was checked by the route table. The strict
disk action and the count of its exceptional orbits are separate
questions. A future comparison could test strict frames on the
union of smaller active cores, where a closed witness at a smaller
radius supplies strict margin at the target radius.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay).
Build the umbrellas and choose the ten graph and orbit modules in the
first pass. Count all public declaration kinds, including definitions.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.GoldenBridge, `TDCSG.Supercritical.GoldenBridgeBasic,
    `TDCSG.Supercritical.GoldenBridgeGeometry, `TDCSG.Supercritical.GoldenBridgeReverse,
    `TDCSG.Supercritical.GoldenBridgeRoutes, `TDCSG.Supercritical.GoldenBridgeSharp,
    `TDCSG.Supercritical.GoldenDeflation, `TDCSG.Supercritical.GoldenDeflationSteps,
    `TDCSG.Supercritical.GoldenExact, `TDCSG.Supercritical.GoldenOrbit].contains m
```

Use a fresh scratch directory for the second pass and replace the
selector with the following two modules.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.GoldenFrame, `TDCSG.Continuation.AttainmentTen].contains m
```
