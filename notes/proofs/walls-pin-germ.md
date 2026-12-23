# A fivefold orbit jumps from forty sites to infinitely many

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One prescribed Penrose vertex stays absent at every depth of the
[annulus experiment](walls-marker-annuli.md).** Its exact entry radius
from zero is $R=\sqrt{14753-9114\varphi}$. At equality the closed orbit
of the vertex is infinite and its strict orbit has exactly 40 points.
The same jump occurs throughout a closed neighborhood, with the radius
given by distance to one fixed point.

## Which vertex and which orbit?

Take centres $-1,1$, order five and signed interior turns. A forward
turn rotates clockwise by $2\pi/5$. A closed test includes the rim.
A strict path fits at some common smaller radius. Write
$\zeta=\exp(2\pi i/5)$ and $[a,b,c,d]=a+b\zeta+c\zeta^2+d\zeta^3$.

In the magnified chart take $q=[-3,6,8,4]$. The [chart check](../../TDCSG/Walls/PinGermBasic.lean)
`pin_annulus` proves the prescribed four-window predicate at internal
shift one and the annulus tests at 13 and 22. The downstream theorem
`PinGermChecks.pin_norm` places it in the first band, with
$|q|^2=63+74\varphi$ and $13<|q|<16$. The physical seed is

$$
y=(1-\zeta)(13-8\varphi)q=(1-\zeta)[-55,-2,-32,-36].
$$

For every real $r$, `pin_mem_orbit_iff` and `pin_mem_strictOrbit_iff`
give $y\in\operatorname{Orb}_r(0)$ exactly when $R\le r$, and strict
membership exactly when $R<r$. The photograph used
$r^2=3+\varphi+1/100$, so `pin_notMem_training_orbit` rules out this
vertex even with unlimited word length. This tests one fixed placement.
The [single-orbit embedding](physics-single-seed.md) allows further
golden contractions. [Hearn et al., p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8)
mention quasicrystals above criticality. The original seed and sampling
remain open.

## One circular level set through each seed

Let $T(z)$ denote the least radius with infinite orbit from $z$.
Put $v=[-96,11,-68,-46]$, so $|v|=R$. For **every complex** $h$
with $|h|\le1/1000$, the [threshold theorem](../../TDCSG/Walls/PinGerm.lean)
`seedThreshold_add` gives

$$
T(y+h)=|v+h|=\operatorname{dist}(y+h,y-v).
$$

At radius $t=|v+h|$ the strict orbit of $y+h$ has 40 sites, all at
distance at least $0.099$ from zero. The closed orbit is infinite
exactly for $r\ge t$ and the strict orbit exactly for $r>t$
(`infinite_orbit_iff`, `infinite_strictOrbit_iff`). These same
inequalities characterize reachability of $y+h$ from $\zeta^4 h$.
Only at $h=0$ is this moving starting point zero.

Within the closed neighborhood each level $r$ is the intersection
with the circle of radius $r$ about $y-v$ (`level_eq_sphere`).
The levels fill exactly $[R-0.001,R+0.001]$ (`image_seedThreshold`).
At $R$ the intersection gives a circular arc through $y$.

## The certificate

The [forty paths](../../TDCSG/Walls/PinGermBarrier.lean) track both a
physical site $p$ and its accumulated rotation $\zeta^j$. Moving the
seed by $h$ moves that site to $p+\zeta^j h$. Before transport each
pair of sites is separated by at least $0.1$. Each site is at least
$0.1$ from zero. All forty paths fit at radius $2.48$ after transport.

For each site and each centre, exact quadratic signs certify a step
staying in the list with original squared cost at most $6.1$, a test
at original distance at least $2.5001$, or one exceptional contact.
The first two cases remain strictly inside and outside, respectively,
since $2.489\le t\le2.499$. Closure under the two forward turns
suffices because their inverses are fourth powers. This proves
`strictOrbit_finite` and `strictOrbit_ncard` without a depth cutoff.

The unique equality in `strictOrbit_contact_iff` is the left test at
$g+\zeta h$, where $g=(1-\zeta)[39,-17,34,6]$ and $g+1=\zeta v$.
Around $g$ itself the threshold is distance to $-1$
(`seedThreshold_gate`). In `escapeWord`, six strict turns reach the
contact. Turn seven rotates counterclockwise about $-1$. The remaining
96 strict turns reach $\zeta^4h$ (`applyWord_escapeWord`). Its orbit
is already infinite by $\sqrt{3+\varphi}+|h|<t$, using
[infinitude at zero](../../TDCSG/CriticalRadius/Five/Chord.lean) and
[transport](../../TDCSG/CriticalRadius/SeedThreshold.lean).
The word witnesses reachability without claiming shortest length.

## Replay

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Walls.PinGerm TDCSG.Continuation.RadiusEndpoint
lake env lean scripts/walls/PinGerm.lean
```

The [downstream tests](../../scripts/walls/PinGerm.lean) also prove
`PinGermChecks.endpoint`, identifying the infimum of the costs of all
words between the moving endpoints. The kernel replay accepted this
and all 24 public theorems, using only `propext`, `Classical.choice`
and `Quot.sound`. The check against the array `targetCrop 22` is
executable. The proof uses the target and annulus predicates directly.

A next test is to continue the neighborhood until a second exit ties
the first. At such a tie, compare the two transported distances and
check which exits still admit a path to an infinite orbit.
