# Independent review of annular density and its code consequences

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The nine `TDCSG.Supercritical.Annulus*` modules from `f8c6702` and
`TDCSG.Walls.SpinKLAnnulus` from `874c459` are available through
`import TDCSG`. The review covers these ten modules and their three
proof guides. The frontier refactor is covered by the earlier
[stabilizer review](referee-report-walls-pair-general.md#local-line-patches-and-the-frontier-refactor).

Write $U$ for universal infinitude on the closed overlap,
$T$ for universal infinitude on the closed union, and $K_s$ for the
active core at radius $s$. Every admissible order pair with $U<2$ has
closed-union density at $T=2$. Both positive-radius density predicates
on that union hold exactly for $s\ge2$. At eight and twelve the
closed-orbit closure is $K_s$ for each seed in $K_s$ when $U<s\le2$.
The same closure formula holds for each infinite strict orbit in this
range. At radius two for any admissible pair with $U<2$, noncentral
open-union seeds have strict-orbit closure the full closed union. Both
centres and every point outside the open union are strict singletons.
[Density guide](supercritical-annulus-density.md)

## Geometry and the lower endpoint

The geometry uses an inner radius $a>0$ and an intermediate radius
$K$ with $a<1<K<s\cos(\pi/n)$ for the order $n$ at each centre.
The trigonometric bounds work with $(a,K)=(0.15,1.70)$ at eight
and $(0.465,1.50)$ at twelve for the full **closed** interval
$U\le s\le2$. At two and orders $m,n\ge7$, the common choice is
$K=1.78$ and $a=\min(0.01,\sin(\pi/m),\sin(\pi/n))$. The small-order
comparison implies $m,n\ge7$ from admissibility and $U<2$.
[Geometric bounds](supercritical-annulus-bounds.md)

The nearest power takes each point with centre distance in $[a,s]$
strictly inside the opposite disk. The farther of two bracketing
powers takes points with centre distance in $[K,s]$ strictly between
$a$ and $K$ at the opposite centre. The latter uses an absolute
angular error in $[\pi/n,2\pi/n]$ and the endpoint bounds at $K$ and
$2$ for the squared distance. Both statements include the initial rim.
For a line of offset $|d|\le a$, the same two bracketing powers give
offsets differing by at least $2\sin(2\pi/n)>2a$. A power taking the
sample at longitudinal coordinate $1.48$ into the opposite open
annulus also puts the rotated line at offset strictly between $a$ and
$K$ there. The inequalities at $|d|=a$ and the signed residual at a
zero angle are covered.

Stability of each orbit closure under smaller-radius orbits gives
both directions of the membership test used for frontier shifts.
At each point of an open annulus, the nearest turn enters the open
overlap. A radius between the maximum of $U$ and the two distances
and the current radius $s$ gives the required infinite orbit.
An intermediate radius then supplies the local shifts on a fixed
neighbourhood. This is the use of $U<s$. For a line with offset in
$(a,K]$, the entire open chord avoids the inner hole, and its
one-step rotation crosses it at distance $|d|/\cos(\pi/n)<s$.
The nonparallel lines at that crossing contradict the local parallel
patch property for a frontier with empty interior. A line with offset
at most $a$ continues on its own annulus component to the sample
point before transferring to the other disk. The two point transfers
also handle points outside $K$ and closed overlap points on either
rim, including double contacts.

The open overlap misses the frontier of the stable set since one
distance to the centres is at least one. The intersection with the
stable set is then relatively open and closed in the convex open
overlap. Once it contains a point, it contains the whole open
overlap. Taking the two families of rotated copies and their closure
recovers $K_s$. At eight and twelve, the closed geometric bounds at
$s=U$ still leave open the existence of the local patches there and
the corresponding closed and strict density questions. The general
radius-two result uses $U<2$, while the previously proved large-order
density at two applies independently for $m,n\ge110$.
[Frontier patches](../../TDCSG/Supercritical/AnnulusFrontier.lean) ·
[Annulus density](../../TDCSG/Supercritical/AnnulusDensity.lean) ·
[Large-order result](../../TDCSG/Supercritical/LargeOverlap.lean)

## Strict versus closed turns

At mixed orders the strict orbit `Annulus.smaller` is the union of
closed orbits at radii $t<s$. Any finite strict path replays at a
single smaller radius because all its active tests have positive
clearance. Conversely each active step at a smaller radius is
legal for the strict convention at $s$. Unused letters may be
removed when replaying a path. This agrees definitionally with
`strictOrbit` when the two orders coincide.

For $U<s$, strict infinitude is equivalent to the seed belonging
to some $K_t$ with $t<s$. If the seed lies outside every smaller
core, each smaller orbit lies in the same finite union of rotation
orbits. If the seed lies in $K_t$, the path entering the overlap
replays at $\max(t,U)<s$ where universal overlap infinitude holds.
The closure formula uses the additional geometric bounds at $s$.
At two, a nearest power sends every seed with distance $0<d<2$
from its chosen centre to squared distance at most
$4-2d+d^2<4$ from the other centre. The larger of the two distances
after that turn is a smaller radius as required. At a centre, its
own turn fixes it and the opposite centre is at distance exactly
two. A rim point outside both open disks also has no active strict
turn. The closed action still gives all such seeds in the closed
union dense orbits.
[Strict-orbit theorems](../../TDCSG/Supercritical/AnnulusStrict.lean)

## Spin and finite phase-free support

The code results use admissible **equal** orders. For any $p$ with
orbit-closure interior and any $q\ne p$ in the plane, cone separation
provides a transported disk test accepting $p$ and rejecting $q$.
Conjugating a disk generator by the transporting word gives a turn
that fixes $q$ and whose powers give $n$ distinct images of $p$.
The predicate `PairSeparated` records the directional noninclusion
of signatures and this cycle. The conclusions
apply for $r\ge2$ throughout the closed union whenever density at two
is attained, and for $r>U$ with $p$ active at eight and twelve. The
cycle may move $p$ outside a list of support sites.
[Cone separation](walls-pair-cone.md) ·
[Annulus consequences](walls-spin-kl-annulus.md)

For the **lifted** one-register action on the first moving-frame line,
the sign tests give scalar compression on each full signature class.
The signature separation at an active site is from every other site
in the plane. With a nontrivial alphabet the scalar compression of its
rank-one site projection forces every column amplitude there to vanish.
At eight and twelve this sitewise conclusion for $r>U$ requires no
support restriction. When density at two is attained, the obstruction
on the whole closed union starts at two and allows arbitrary
square-summable supports and arbitrary nontrivial alphabets. The
construction for $0<r<2$ requires an embedding of the alphabet into
$\mathbb C$ and uses the point kets of the common-syndrome,
common-signature ball. The equivalences cover eight and twelve,
every admissible equal order with $U<2$, and all $n\ge110$.
[Spin equations](walls-spin-kl.md)

For **phase-free** permutations, the cycle gives the necessary
strict inequality $k(k-1)>nd(d-1)$ for $d>1$ orthonormal columns on $k$ sites
all in the indicated region. For $d=2$ the order-eight and order-twelve
minimum support bounds are five and six sites respectively. The
finite-cycle witness supplies a lower bound on stabilizer suborbit
size. Excluding arbitrary square-summable phase-free codes by site
projections requires infinite suborbits. That question near the
density threshold remains open in the ranges discussed in the
[permutation guide](walls-permutation-kl.md).

One next test at $s=U$ is to find a local translation mechanism with
clearance on a fixed neighbourhood of an annulus point using paths
at the critical radius itself. Any such mechanism would need to
recover the membership equivalence through contacts before it can
supply the frontier patches.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,718 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed all 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.

Twenty-two fresh `import TDCSG` examples passed. They covered a
genuine mixed pair $(111,112)$ with $U<2$, the positive-radius density
equivalences, the closed geometric lower endpoints at eight and twelve,
the strict and closed core statements at each order, a mixed
noncentral strict orbit, centre singletons, a rim singleton, closed
density at a centre and a rim, separation from a comparison point
outside the union, spin existence below two and impossibility at two,
support-free active spin vanishing, and the phase-free qubit support
bounds. For example, a strict and a closed orbit at the same centre
behave differently at the same radius.

```lean
import TDCSG

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.Supercritical

example : DenseOrbit 8 8 2 leftCenter :=
  allDense_two_eight.2 _ (Or.inl (mem_closedBall_self (by norm_num)))

example : strictOrbit 8 2 leftCenter = {leftCenter} :=
  Annulus.smaller_two_singleton (Or.inr (Or.inl rfl))
```

All 106 public roots appeared in `#print axioms` and in the export
with the corresponding declaration kind. This count includes the
generated fields, constructors, recursors and eliminators.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
With leanexport 3.1.0 the 328,880,225-byte stream contained 36,648
theorems, 10,063 definitions, 972 inductive types, 1,073 constructors
and 974 recursors. Lean 4.36.0 accepted it with
`leanchecker --from-export` from the empty default kernel. The ten
source modules contain no placeholders, `native_decide` or axiom
declarations.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `AnnulusAngles` | 4 | 0 | 0 | 0 | 0 |
| `AnnulusBounds` | 25 | 2 | 1 | 1 | 1 |
| `AnnulusChord` | 5 | 2 | 1 | 1 | 1 |
| `AnnulusDensity` | 12 | 0 | 0 | 0 | 0 |
| `AnnulusFrontier` | 8 | 3 | 1 | 1 | 1 |
| `AnnulusGeometry` | 1 | 0 | 0 | 0 | 0 |
| `AnnulusStrict` | 7 | 0 | 0 | 0 | 0 |
| `AnnulusTransfer` | 3 | 0 | 0 | 0 | 0 |
| `AnnulusTurn` | 4 | 0 | 0 | 0 | 0 |
| `SpinKLAnnulus` | 20 | 1 | 0 | 0 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. Save the example block in a fresh scratch
file such as `.lake/AnnulusExamples.lean` and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean .lake/AnnulusExamples.lean`.
Use the same environment for the roots inventory, the generated
axioms file, `lake env leanexport TDCSG -- $(cat "$d/names")`
and `lake env leanchecker --from-export "$d/roots.ndjson"`.

```lean
  let selected (m : Name) := [
    `TDCSG.Supercritical.AnnulusAngles, `TDCSG.Supercritical.AnnulusBounds,
    `TDCSG.Supercritical.AnnulusChord, `TDCSG.Supercritical.AnnulusDensity,
    `TDCSG.Supercritical.AnnulusFrontier, `TDCSG.Supercritical.AnnulusGeometry,
    `TDCSG.Supercritical.AnnulusStrict, `TDCSG.Supercritical.AnnulusTransfer,
    `TDCSG.Supercritical.AnnulusTurn, `TDCSG.Walls.SpinKLAnnulus].contains m
```
