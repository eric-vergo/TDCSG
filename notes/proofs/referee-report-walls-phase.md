# Referee report on prescribed rotations and the radius plates

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Dense access to the left centre and density of its strict orbit give
dense endpoints at every prescribed rotation factor. If the moving
site's full orbit is dense, this separates its stabilizer from those
of all other sites in the closed union. The hypotheses hold strictly
above the admissible equal-order threshold and at the fivefold and
sevenfold endpoints. For each fixed point alphabet with at least two
symbols there is a finite word ball that detects a Knill–Laflamme
failure. The three radius plates reproduced byte for byte.
[Article, Section 30](../walls.md#30-prescribed-rotations-and-point-stabilizers) ·
[Phase proof guide](walls-phase-separation.md) ·
[Radius plates](../figures/radii/README.md)

## Prescribing a rotation

1. For $n\ne0$, a power of the left turn realizes any $n$th root of
   unity as a linear factor at the left centre. These turns are
   active at radius zero under the closed-disk convention. Their
   affine frame fixes the centre while recording its factor.
2. A target in the strict orbit of the centre has a path at a radius
   $s<r$. Replace $s$ by $\max(s,0)$ to allow the centre correction.
   A full orbit path from $p$ reaches $z$ arbitrarily close to the
   centre, with some factor $u$. Prepending a suitable power to the
   centre-to-target path makes its total factor $\alpha/u$ for the
   prescribed $\alpha$. All factors are unit roots. The centre
   correction leaves that target unchanged.
3. Choose $z$ within both the radius margin and the approximation
   tolerance. The corrected path transports to $z$ at radius $r$.
   The product of its factor with $u$ is $\alpha$, and its endpoint
   has error exactly equal to the distance from $z$ to the centre.
   Closure then gives the whole closed union for each factor,
   including $\alpha=1$. The proof uses full orbit access from $p$
   and strict orbit access from the centre.
   [Frame density](../../TDCSG/Walls/PhaseSeparation.lean)

## One-way inclusion and its finite witness

1. The inclusion means that any permutation fixing $q$ fixes $p$.
   Conjugation transports the inclusion along any common path. If
   an active turn at the first site starts off its centre, it moves
   that site since $n>1$. The other site must move, so it is inside
   the same closed disk. Both sites then rotate isometrically. If
   the first site is the centre and the other is outside, both are
   fixed and their separation is still preserved.
2. To bound the separation, a dense orbit can approach the left
   centre arbitrarily closely at noncentral points inside its disk.
   The proof takes a target at distance $\varepsilon$ and an orbit
   point at distance less than $\varepsilon$ from it. The matching
   second site is inside the left disk, so the distance between the
   two sites is less than $r+2\varepsilon$. This gives the bound
   $r$. When the first site is at a turn centre, this bound now
   permits the same active turn at the second site. Induction
   replays the entire affine frame.
3. The orbit of $q$ stays in the closed union. For every endpoint
   $y$ of an active translation from $p$, its replay gives
   $y+(q-p)$ there. Since the union is closed, the containment
   extends to the closure of those endpoints, which contains the
   union. Maximize $\operatorname{Re}(z\overline{q-p})$ over the
   compact union. Translating a maximizer increases this functional
   by $|q-p|^2$, forcing equality of the two sites. Either direction
   of the witness follows when the corresponding moving site has
   dense full orbit.
   [Stabilizer separation](../../TDCSG/Walls/PhaseSeparation.lean)
4. Strictly above the universal infinitude threshold, an open seed
   and open target both fit into a common smaller union whose radius
   is still above threshold. Full density there gives strict density
   at the original radius. At contact for orders five and seven the
   left centre belongs to the open union and lies outside the
   exceptional orbit. Its distances zero and two to the two centres
   differ from the polygon circumradius, which lies between them.
   At $r=2$ the strict orbit of the left centre is a singleton.
   Separation at that endpoint remains open here.
5. For an alphabet of at least two symbols, suppose the equations
   held for every two-error family $\{1,g\}$. The diagonal tests
   would make the fixing predicates of any two symbols coincide for
   every $g$. Separation equates their sites, and the identity
   off-diagonal test then contradicts distinctness of the symbols.
   The witnessing group element has a finite-length word, so some
   finite word ball containing it and the identity detects failure.
   The budget may depend on the alphabet. The finite-error
   construction gives alphabets of arbitrarily large finite size
   for any previously specified word ball even at these radii.
   [Threshold and point-code statements](../../TDCSG/Walls/PhaseSeparationThreshold.lean) ·
   [Fixed-budget construction](../../TDCSG/Walls/FiniteErrors.lean)

## Radius plate checks

The pinned Lean toolchain ran the Std-only
[generator](../../scripts/plates/RadiusPlates.lean) in a scratch directory.
All three regenerated SVGs matched the checked-in bytes. I rendered
them with `rsvg-convert` and inspected the three 1200 by 680 figures.
An independent calculation of rotations and SVG coordinates checked
the numerical and drawing claims.

1. **Order-seven contact.** The two polygons have twelve distinct
   vertices, with two shared tips and four vertices on the opposite
   rim. The computed $N_7$ is approximately $2.060096041113$.
   With the counterclockwise conventions in the plate, the first
   image of $q$ is approximately $-0.753020396+1.082088346i$, at
   distance $N_7$ from the right centre. The next image is
   approximately $-0.939001075-0.695895487i$ and lies outside
   the two polygons. Both step directions, the drawn vertex
   coordinates and the four gold rim rings match the calculation.
   The strict and closed orbit claims agree with the independent
   endpoint review.
   [Order-seven verification](referee-report-supercritical-seven.md)
2. **Four paths.** The four source pieces have the stated boundary
   subdivisions and twelve vertex-word assignments. I checked all
   sixty preturn distances and the four polygons' images. The
   second test from vertex $04$ is the unique $N_7$ test. The
   second test from $40$ equals two because its first turn fixes
   the right centre. The other five tests from $04$ are strictly
   below two. The largest final norm among all twelve endpoints is
   approximately $0.428641735787$, below $43/100$. The four image
   panels share a scale, and the word table agrees with the exact
   certificate. Convex combinations yield the disk tests and the
   conclusion for every source point of each piece.
   [Certificate](supercritical-seven-cover.md)
3. **Mixed-order active core.** The SVG has 441 rotated lens
   references for the $(220,221)$ example, with the two orders
   applied about their stated centres. Its 44 gold dots are every
   fifth point of the 220-site clockwise cycle at distance $1/4$
   from the left centre. The minimum distance of the cycle to the
   right centre is $7/4$, so the right turn stays inactive on it
   at radius $3/2$. The linear sufficient core bound holds with
   equality at this radius. The separate lower right panel uses
   schematic spacing for the equal-order inequalities
   $1<F<U<2=T$ and $U-F>3/n^2$ for $n\ge111$.
   [Active core](supercritical-active-core.md) ·
   [Equal-order gap](supercritical-equal-gap.md)

The checked-in files have these SHA-256 hashes on the review machine.

| Plate | SHA-256 |
| --- | --- |
| `01-necklace.svg` | `0d1e2797cbb0ab13905b6dc33875855da25e4286c19807fa71db79a0a7857e82` |
| `02-cover.svg` | `a24c68f00a3651a407986b3cc0f5c5bab6ffa2882493703045c0483bf74b9828` |
| `03-active-core.svg` | `290715211937bc11eac44f0e026ac8c80b8827f7e302c7d6f7703a5d052aef79` |

## Public verification

Lean 4.36.0 completed all 9,522 jobs in
`GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`.
The phase source cutoff was `070ba9a`, with the reviewed local
classical scope changes. Both modules are lint-clean with local classical
scope on the finite-family statements. The build replayed eight
existing unused-tactic warnings in `CriticalRadius/Eight` and
twelve in `CriticalRadius/Twelve`. The full engine and animation
suite last ran for the [order-seven review](referee-report-supercritical-seven.md#public-verification)
at `47eb8e8`.

Twenty-one fresh examples with only `import TDCSG` tested
prescribed factors at odd and even orders, translations from the
opposite centre, strict access above the threshold and at both
endpoints, the singleton strict centre orbit at radius two, both
directions of separation at order seven, the three inclusion
corollaries, repeated labels, finite witnesses and fixed budgets,
the twelve necklace vertices, the triangle cover, and the
mixed-order core closure.

`PhaseSeparation` defines four public theorems and
`PhaseSeparationThreshold` defines twelve. All sixteen roots
matched `#print axioms` entries and their declaration kinds in
leanexport 3.1.0. The dependency closure contained 30,371 distinct
theorem names, 8,911 definitions, 862 inductive types, 962
constructors and 864 recursors. Both axiom inventories contained
only `propext`, `Classical.choice` and `Quot.sound`. The empty
default kernel accepted the stream through `leanchecker --from-export`.

## Reproducing the replay

Use the [scale report's replay recipe](referee-report-supercritical-scale.md#reproducing-the-replay)
with this module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.PhaseSeparation, `TDCSG.Walls.PhaseSeparationThreshold].contains m
```
