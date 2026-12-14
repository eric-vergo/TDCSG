# Certified physical lifts at the tangent rims

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take two squared-radius logistic twists with centres zero and one,
common radius $1/2$, positive order $q$ and width $h>0$. A block
consists of $qN$ letters. The physical word applies the block about
zero and then the block about one. The auxiliary half-step $T$
applies the block about zero and exchanges the two centres by
$z\mapsto1-z$. Lean identifies the physical word with $T^2$.
[TangentBasic](../../TDCSG/Smoothing/TangentBasic.lean)

For $N\ge3$ and $4096N^3h\le1$, every two-sided sequence of windings
$j_i\in\{1,\ldots,N-2\}$ with $j_{i-1}+j_i\le N-1$ and arbitrary
upper or lower side labels has exactly one physical half-step
trajectory with those readings and $|Nx_i-j_i|\le1/4$. Here $x_i$
is the logistic activation at the distance of the $i$th point to
zero. The winding uses the principal arguments of $z_i$ and
$1-z_{i+1}$ in turns. Both have positive real parts on this
subsystem. The code and trajectory have the same integer periods.
An even half-step period $2m$ gives one marked seed fixed by the
$m$th physical word iterate. Distinct codes give distinct seeds
because the half-step is injective and the orbit recovers both
readings. [TangentOrbit](../../TDCSG/Smoothing/TangentOrbit.lean)

## Estimates and reconstruction

Radius preservation gives $|1-z_i|=|z_{i-1}|$, so the two circle
equations have squared radii $1/4+h\ell(x_i)$ and
$1/4+h\ell(x_{i-1})$, where $\ell(x)=\log((1-x)/x)$.
Their sum is at least $1/2$, which implies $x_i+x_{i-1}\le1$
at every positive width. Inside the chosen boxes both activations
lie in $[1/(2N),1-1/(2N)]$ and their sum is at most $1-1/(2N)$.
The real part and its distance from one are at least $1/3$.
The imaginary part has magnitude at least $\sqrt{h/(4N)}$ and
at most $1/(32N)$.

On this interval the elementary log estimates bound the absolute
change of $\ell$ by $4N$ times the activation change. Two pairs
within distance $D$ in the supremum metric have horizontal
coordinates within $D/1024$. Their squared heights are within
$5NhD$, and each height is at least $32Nh$. Dividing by the sum
of heights bounds their height difference by $5D/64$. In the
right half-plane the principal argument is the arctangent of
the ratio of imaginary to real parts. This gives the turn
bound $1/(64N)$ and Lipschitz constant $1/16$ for both arguments.
[TangentBounds](../../TDCSG/Smoothing/TangentBounds.lean)

The update acts on $e_i=12(Nx_i-j_i)$ in the closed cube
$|e_i|\le3$. It sends this cube into itself and contracts by at
most $1/(8N)\le1/18$, which lets the proof reuse
`Rim.unique_fixed`. The fixed point gives the two signed circle
intersections at every step. Their radii and a polar identity in
terms of the actual principal argument give the half-step equation.
Conversely, the two radii and side of any orbit with the prescribed
readings reconstruct the same intersections and hence give the
same fixed point.

## The marked-return observer

Use $n=N-3$ and bins $0,\ldots,n$, with bin $i$ representing
winding $i+1$. Both physical sides exist when $i+j=n$, but the
marked observer retains only the upper source side there. For
$i+j<n$ it retains both sides. In `SidePath`, zero denotes
upper and one denotes lower. The proof identifies the number
of accepted sides with `RadialScan.edge`. Each closed `SidePath`
of positive even length extends to a two-sided itinerary from its
marked bin and lifts to a unique seed of the physical word iterate.
This includes the side selected on the closing edge. Distinct
records at the same anchor lift to distinct physical seeds. Odd
half-step coordinates are reflected relative to the physical point
between blocks. The accepted upper side at those steps is the
physical lower side.
[TangentRecords](../../TDCSG/Smoothing/TangentRecords.lean) ·
[Marked radial returns](physics-radial-scan.md) ·
[Independent review](referee-report-tangent-lens.md)

Build the four modules and their prerequisites from the project root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Smoothing.TangentRecords
```

The compact conjugacy, isolation among all nearby fixed points and
arithmetic limits are in the [written tangent proof](physics-tangent-spectrum.md).
Multiplicity in the unrestricted plane and the coupled Fejér parity
test remain open.
