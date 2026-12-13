# First exterior wall results

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The public entry point is `import TDCSG`, which now includes `TDCSG.Walls`.
The review covers the branch, growth, record and detour modules.

## Statements and scope

- The mask criterion tests the closure of each feasible cell assembled from
  its kept prefixes. It includes simultaneous contacts and uses the completed
  action at the point. On a connected portion of a positive-radius circle away
  from other circles, the inner and outer masks give the two incident
  formulas. The equality test compares those formulas at the point. Local
  preservation of distances from a continuity point holds at every radius.
  A single affine formula on a neighbourhood follows outside a finite
  candidate set of radii for the fixed order and word.
- The block theorem proves a jump of the completed word. Its hypotheses give
  a strictly active prefix and a suffix that is strictly active at the
  unrestricted block output. The proof transports the distinct outputs
  through the physical suffix using its injectivity. A block whose length
  is a multiple of the rotation order has identity action.
- The growth certificate integrates speed over injective open arc
  parametrizations. Each arc consists of jumps of the action through its
  corresponding test. The bands ensure the arcs are disjoint and their
  centres are distinct. The bound concerns the sum of these prefix arc
  lengths. It can grow without bound for unbounded programmed walks.
- The record obstruction preserves the action of any given prefix while
  adding arbitrarily many exposed prefix circles of any prescribed minimum
  distance from the origin. The word has a common all-active source, which
  can depend on the presentation. The periodic straight ray also has one
  source for all of its finite prefixes and infinitely many visible prefix
  cuts. At order five its left tests give a constant fivefold edge direction.
  The finite edge-walk theorem embeds a specified walk in an identity
  presentation using the fivefold edge directions.
- The detour theorem assumes a source supporting every forward repeat of one
  translation word and a nonparallel unrestricted translation. It realizes
  all sufficiently large natural multiples of the latter displacement by
  words active at the original source. The resulting unrestricted motion is
  a translation, and the completed action realizes it at that source.

The distinction between prefix cuts and the completed action is also visible
for `[.a, .aInv]`. At order five and positive radius, its first letter jumps
along its circle, and the completed two-letter action is the identity.
The record and growth theorems refer to literal presentations. They leave
open the behavior of invariants defined using a canonical choice of word.

## Verification

The integrated `lake build TDCSG` exposed a missing implicit natural-number
binder in the private `forward_complement` proof. The explicit binder fixed
the build under the project's `autoImplicit = false` setting. The build then
passed without warnings from the wall modules. Existing unused-tactic warnings
remain in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

A fresh file importing only `TDCSG` compiled examples of a single completed
jump, inverse cancellation, the continuity metric criterion, the regular arc
criterion, the fivefold block reduction, a two-circle record excursion, the
straight ray with a common source, the growth certificate and the detour's
completed-action endpoint. The audit queried `#print axioms`
for all 73 public theorem declarations in the reviewed modules. Each depends
only on a subset of `propext`, `Classical.choice` and `Quot.sound`. The reviewed
source has no proof placeholders, native decision calls or axiom declarations.

The local `lake test` run passed all 4,654 orbit engine checks. PILean reported
zero errors across 16 animations and zero violations of the three-pixel minimum
label gap. Independent cumulative kernel replay is pending.
