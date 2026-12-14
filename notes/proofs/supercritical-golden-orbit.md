# The order-ten active core and density at radius two

Eric Vergo, OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## Statements

For every common radius at or above the order-ten overlap threshold, the
closure of each active orbit is the active core. At radius two this gives
density for every seed in the closed union.

```lean
open TDCSG TDCSG.Supercritical

theorem closure_orbit_eq_activeCore_ten {r : ℝ} {p : ℂ}
    (hr : overlapSuperRadius 10 10 ≤ r) (hp : p ∈ activeCore 10 10 r) :
    closure (orbit 10 10 r r p) = activeCore 10 10 r

theorem allDense_two_ten : AllDense 10 10 2 (closedUnion 2)
```

[Lean implementation](../../TDCSG/Supercritical/GoldenOrbit.lean)

## Offset coordinates

Set $R=\varphi r$ and $\eta=e^{i\pi/5}$. An orbit point in the closed
disk of center $c\in\{-1,1\}$ is represented by the scaled offset
$u=\varphi(z-c)$. Thus $z=c+u/\varphi$ and $|u|\le R$. A point in
the overlap gives an active offset about either center. The offsets
about the two centers differ by $2c\varphi$.

For an edge from $u$ to $v=u+2\varphi\eta^j$, choose a power
$\eta^i=c\eta^j$. Rotate the orbit point about $c$ by $\eta^{-i}$.
The result is also $-c+\eta^{-i}v/\varphi$. The tests $|u|,|v|\le R$
put the common point in the overlap. Rotating back about $-c$ produces
the orbit point $-c+v/\varphi$. These rotations are powers of the
order-ten generators, and each power stays in its own closed disk
throughout. The long step exchanges the centers.

## Two representatives at one offset

An active seed can reach the closed overlap. Starting with the offset
of that overlap point about $1$, golden deflation gives represented
active offsets arbitrarily close to $-\varphi$. With
$h=2\varphi\sin(\pi/5)$, the steps with indices $0,4,8,2,6$ from
$-\varphi$ visit these five vertices and return to the first one.

| Vertex | Squared norm |
|---|---:|
| $-\varphi$ | $\varphi+1$ |
| $\varphi$ | $\varphi+1$ |
| $-1+ih$ | $\varphi+3$ |
| $i(1-\varphi)h$ | $3-\varphi$ |
| $1+ih$ | $\varphi+3$ |

Every vertex has norm at most $2.3$. Since
$R\ge \varphi U_{10}=2\sqrt{4-\sqrt5}\ge 2.65$, the loop is legal
after any translation of norm less than $1/4$. Take a represented
offset within that distance of $-\varphi$ and translate the loop to
start there. Five switches return to the same offset about the
opposite center. The same orbit now represents this offset about both
centers. The predicate that an offset is represented about both
centers propagates along every long edge, so another application of
deflation approximates every active offset with both representatives.
[Golden deflation](supercritical-golden-deflation.md)

## Return to the disks

Any target in the active core is a single-center rotation of a point
in the overlap. Approximate that point's offset by active offsets
represented about both centers. Use the representative about the
target's rotation center. The rotated approximants are still orbit
points because the approximating offsets have norm at most $R$.
Continuity of the affine rotation yields the target in the closure,
including at a rim contact. The active core is compact and invariant,
so it equals the orbit closure.

At radius two the active core equals the closed union, and
$U_{10}<2$. Thus every seed in the closed union has dense orbit at
radius two. [The active core](../../TDCSG/Supercritical/ActiveCore.lean)
· [The overlap threshold](../../TDCSG/Supercritical/TenCoverExact.lean)
