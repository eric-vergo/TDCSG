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

## Mechanical checks

I ran 16 fresh Lean examples importing the compiled modules. These included expanding
the closed union and the infimum in the propositions, deriving closure equality for
every seed at the fivefold endpoint, applying the overlap equivalence directly to
two closed balls, and testing the mixed orders $(3,4)$, $(4,3)$ and $(10,15)$.
The examples also covered the empty overlap and admissibility exclusions. The 31
selected declarations checked by `#print axioms` depended only on `propext`,
`Classical.choice` and `Quot.sound`.

The default Lean kernel accepted a `leanexport` stream with 19 selected theorem roots
and their transitive dependencies, replayed using `leanchecker --from-export`.
These roots were in `TDCSG.Supercritical`.

```text
exists_pos_encard_orbit_le_of_finite
infinite_GG_iff_exists_infinite_orbit
isClosed_setOf_infinite_orbit
isClosed_allInfinite_closedUnion
HasDense.allInfinite
all_properties_of_upperBound_le
common_threshold
firstRadius_eq_criticalRadius
allInfinite_closedUnion_iff
allDense_of_allInfinite_of_lt
allInfinite_overlap_sInf
halfTurn_obstructions
five_thresholds
superRadius_five
denseRadius_five
minimalRadius_five
allInfinite_necklaceRadius_five
five_reach_half
five_core_strict_density
```

Individual module replays with `LEAN_NUM_THREADS=1 leanchecker -v` also passed for
`Equality`, `FirstRadius`, `FiveCore`, `CoreTransfer`, `FiveEndpoint` and `OtherOrders`.
Those checks replay the module against its imports. The additional axiom checks
included `five_properties_iff`, `allDense_necklaceRadius_five`, `hasInfinite_domains_iff`,
`GG_le_of_dvd` and `two_mul_sqrt_three_le_superRadius`.

**Limits.** A single namespace-wide replay did not complete. The two-worker invocation
exited with status 139, and the one-worker invocation stopped after printing two
module names with status 1. Neither printed a rejected declaration. The targeted
checks above passed. They use Lean's default kernel. I did not run an independently
implemented verifier or establish an explicit threshold for arbitrary mixed orders.
