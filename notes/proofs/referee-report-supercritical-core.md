# Referee report on the mixed-order and fivefold orbit thresholds

Referee — OpenAI GPT-6.3 Astra, separate from the agents writing the modules reviewed below.

**Verdict.** The common infimum theorem and the exact fivefold endpoint have the intended
quantifiers and use the closed-disk action throughout. I found no mathematical gap in
the reviewed parts. The general equality of infima alone gives no claim that density holds
at the endpoint. The fivefold endpoint uses a separate argument.

## Scope

I read the definitions and checked applications against the compiled declarations in
[Supercritical](../../TDCSG/Supercritical). My review concerns stability, the construction
of small translations, the frontier argument, seed domains, threshold attainment and
the fivefold reduction and endpoint. I wrote the nearest-power and descent modules,
the crossing-chord lemma, the physical and spin transport modules, and the four-triangle
certificate. Those are **excluded from independent authorship review here**. Some enter
the kernel replay as dependencies. The midpoint subdivision was written separately.
I treated earlier imported results on fivefold critical orbits and frame closures as
lemmas and checked their hypotheses where used.

## Definitions and nonvacuity

1. The centres are $-1$ and $1$. The seeds range over the closed union, the open union,
   or the intersection of the closed disks. The generators act even at equality in
   their disk tests. Changing the seed domain leaves both the action and the full
   closed union used for density unchanged. For seeds in the union, invariance and
   closedness turn inclusion in the orbit closure into equality. Countability
   prevents an orbit from containing the open union at a positive radius.
2. Both universal properties explicitly require an inhabited seed domain. The empty
   overlap below radius one cannot satisfy them. At tangency the overlap is a singleton,
   and the orbit is finite. The infima use positive radii. The upper bound supplies a
   witness for each admissible pair, so no conclusion about these infima depends on
   the value assigned to the infimum of the empty set.
3. Admissibility requires both orders at least three and least common multiple outside
   $\{1,2,3,4,6\}$. For example $(3,4)$ and $(4,6)$ qualify even though the individual
   orders are crystallographic. Neither $(2,5)$ nor $(3,6)$ qualifies. The half-turn
   argument places a finite orbit in the open union. This does not by itself rule out
   universal infinitude restricted to the overlap.

## Mixed orders

- [Stability](../../TDCSG/Supercritical/Stability.lean) bounds all nearby orbit sizes
  using the finite orbit times the roots of unity of a common order. Inactive tests
  have a positive gap, while every active test at equality is already included in the
  original orbit. The neighbourhood is open in the seed, and the radius may increase
  by half the gap. Compactness bounds all orbits together. Outside the disks the bound
  is one. This justifies the group versus orbit equivalence even for unequal orders.
- [FirstRadius](../../TDCSG/Supercritical/FirstRadius.lean) covers the larger union
  at radius $r+1$, so increasing the radius does not leave new seeds outside the cover.
  The minimum margin over a finite subcover is positive. The first threshold is attained,
  exceeds one and applies to all three seed domains. In the coexistence statement the
  lower endpoint is included and the upper endpoint excluded.
- [Translations](../../TDCSG/Supercritical/Translations.lean) compares two compositions
  with the same linear part. Their difference gives a nonzero vector of norm at most
  eight. The available directions are powers of the common root. The contraction
  uses a signed power for order five and a single turn for orders at least seven.
  Both strict bounds on the contraction factor matter. The margin for all scales is
  $20+8/(1-\lvert1-u\rvert)$. The approach argument starts within six of a target
  of norm at most three and decreases squared distance outside twice the step length.
  This accounts for the additional nine in the explicit upper bound.
- In [LocalShifts](../../TDCSG/Supercritical/LocalShifts.lean), two nearby distinct
  endpoints with the same linear part give a nonzero translation on a fixed ball.
  The smaller radius may depend on the interior point. It stays strictly below the
  working radius. In [FrontierDirection](../../TDCSG/Supercritical/FrontierDirection.lean)
  the limiting segment works through every nearby frontier point. That uniformity is
  essential to exclude two transverse directions by empty interior. Extension to a
  whole chord uses connectedness along its open parameter interval. In
  [Density](../../TDCSG/Supercritical/Density.lean), the connected open core intersects
  the orbit closure and avoids its frontier. This gives the whole core before density
  is propagated outward.
- [Thresholds](../../TDCSG/Supercritical/Thresholds.lean) and
  [Equality](../../TDCSG/Supercritical/Equality.lean) distinguish the first infinite
  orbit from universal infinitude. One dense orbit forces all orbits in the union to be
  infinite by closedness of the infinite-seed set. Universal infinitude at one radius
  gives universal density at every strictly larger radius. Thus both density infima
  equal the attained universal-infinitude threshold. The overlap equivalence for
  universal infinitude in [Domains](../../TDCSG/Supercritical/Domains.lean) assumes
  radius at least two. The separate overlap attainment result imposes no such lower
  bound on the infimum in its definition.

## Why the fivefold endpoint works

[FiveTriangle](../../TDCSG/Supercritical/FiveTriangle.lean) minimizes distance to the
left centre over a finite orbit enlarged by negation and conjugation. The rotation
preserves that distance. Negation forces the chosen representative into the left
half-plane, and conjugation selects the upper sector. At radius two finiteness follows
from the strict inequality with the first critical radius. The transfer back from a
symmetrized orbit preserves the final norm and permits a radius increase.

[FiveExact](../../TDCSG/Supercritical/FiveExact.lean) uses the half-unit target with
strict slack: $\sqrt{3+\varphi}+1/2<2\sqrt{4-\sqrt5}$. This proves infinitude at
contact. The necklace orbit below contact separately gives the opposite inequality
for the threshold.

There is a real issue with reversing a word at a boundary equality in an orbit closure.
[CoreTransfer](../../TDCSG/Supercritical/CoreTransfer.lean) avoids it. If a relatively
open part of the core were missed, it would contain a seed avoiding all circles of
the given radius about algebraic centres by the Baire theorem. For that seed the
strict and closed orbits agree. Its path into the target therefore works at a strictly
smaller radius and reverses on the orbit closure. The path from the original seed
into the target can still use a boundary move. These are different paths.

[FiveCore](../../TDCSG/Supercritical/FiveCore.lean) uses the negative endpoint of
the critical chord. The midpoint gives zero in its critical orbit closure and independent
frame directions supply a ball of strict orbit closure. The radius increment exceeds
one half strictly, so even boundary points of the half-unit ball are inside this open
tube. [FiveEndpoint](../../TDCSG/Supercritical/FiveEndpoint.lean) therefore establishes
density for **every** seed at contact. Its positive-radius equivalences include both
endpoints, with first threshold $\sqrt{3+\varphi}$ and all three remaining thresholds
$2\sqrt{4-\sqrt5}$.

## Other orders

[OtherOrders](../../TDCSG/Supercritical/OtherOrders.lean) uses strict upper bounds
below two for the first radii at 8, 10 and 12, combined with the centre obstruction.
These establish strict gaps without identifying the second threshold. Passing to
positive multiples gives subgroup inclusion because the corresponding power of each
new rotation acts on the same disk, including its boundary, and fixes the complement.
Thus the fivefold upper bound also works for $(10,15)$. If either order equals three,
the other centre and its two rotated copies form an invariant finite set below
$2\sqrt3$. The two noncentral images are exactly that distance from the other centre.
The strict comparison is essential as equality permits new moves.

## Universal action

[Universal](../../TDCSG/Supercritical/Universal.lean) compares **ordered generators in
the same coordinates**. The rim point $c+|u|^2$ has image $c+u^2$. If a nonidentity
turn agreed with another of smaller radius, this rim point would be fixed. Equality
therefore forces equal radii, then equal squares, leaving the two possible signs.
All real parameters, including zero, instead give the identity. Equality of generated
subgroups or conjugacy of unmarked actions would be different questions.

The cyclic span is taken in the existing representation on finitely supported
functions indexed by spin pairs and points. The underlying basis vector supplies one
seed in one fixed slice. Its orbit span has finite dimension exactly for a finite
orbit by [UniversalLinear](../../TDCSG/Family/UniversalLinear.lean).
The existential and universal criteria distinguish the first and supercritical radii.
The assumption $r\ge0$ is used in decoding the spin parameters and ensures a
nonempty closed union even at zero. This concerns the span for each individual seed.
It does not equate infinite dimension with orbit density.

## Mechanical checks

I ran 20 fresh Lean examples through the compiled top-level import `TDCSG`. These included expanding
the closed union and the infimum in the propositions, deriving closure equality for
every seed at the fivefold endpoint, applying the overlap equivalence directly to
two closed balls, and testing the mixed orders $(3,4)$, $(4,3)$ and $(10,15)$.
Further examples covered the empty overlap, admissibility exclusions, the real-spin
identity exception, unequal radii with the same nontrivial phase, and the cyclic-span
criteria at zero and on the fivefold slice.

### Kernel replay

The final check covered **173 public theorem roots in 32 modules**. I collected the
fully qualified names from the theorem declarations under `TDCSG/Supercritical` and
checked each with `#print axioms`. I then exported the same roots together from
`TDCSG.Supercritical` using `leanexport` with their transitive dependencies. I decoded
the name indices in the exported JSON lines and compared the actual `thm` records
against the requested names. All 173 were present. Both the axiom checks and the
exported axiom records gave only `propext`, `Classical.choice` and `Quot.sound`.
The default Lean kernel accepted the entire export from an empty environment with
`leanchecker --from-export` and exit status zero.

This includes the mixed-order existence bound, the first-radius and common-threshold
theorems, overlap attainment, all four physical scaling equalities, the spin and
cyclic-span results, the other-order bounds and `five_properties_iff`.
The following command reproduces the root list for these modules.

```sh
awk '/^theorem / { print "TDCSG.Supercritical." $2 }' TDCSG/Supercritical/*.lean | LC_ALL=C sort -u
```

A separate 19-root export and individual module replays for `Equality`, `FirstRadius`,
`FiveCore`, `CoreTransfer`, `FiveEndpoint` and `OtherOrders` also passed.
The direct aggregate replay of compiled modules with `leanchecker -v TDCSG.Supercritical`
did not complete. The two-worker run exited with status 139 and the single-worker run
with status 1. Neither identified a rejected declaration. The successful full export
above covers the named public theorems and their dependencies. I did not run a second
implementation of the kernel or replay unused private declarations from scratch.

### Integration

The library built through `lake build TDCSG`, including the umbrella import.
The local `lake test` driver reported 4,654 checks passed, zero failures, 16 animations
checked without errors and zero labels violating the three-pixel separation check.
The test driver exercises the orbit engine and figures. The Lean examples and kernel
replay above exercise the new public theorems.
