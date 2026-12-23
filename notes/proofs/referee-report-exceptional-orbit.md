# Referee report on exceptional fivefold orbits

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The classification holds for the closed fivefold action at a fixed radius
$r>R$. `finite_exceptionalOrbits` applies to the infinite physical orbits
with at least one nonrepetitive chart. `exists_orbitMarker_menu` detects
failure in an individual chart by an occupied pattern. The marker fixes
one physical base and `OrbitMarker.decode` identifies the entire chart
relative to the hit and its physical orbit. At four the orbit of $5$ is
the sole exception, and the test applies to all five chart indices.
[Proof guide](walls-star-exceptional-orbit.md)

## Independent controls

- `tip_marker` checks first placement at four and uniqueness in the entire
  physical plane. `internal_offset` verifies the literal internal
  displacement $5$. `higher_radius_false_positive` produces a repetitive
  chart at radius five with the same pair. `tip_pair_above_four` proves
  that its occurrences have bounded gaps in every eligible chart above four.
- `contactOffsets_four_eq` constructs both signs of every permitted
  direction using genuine field chords, checking attainment of the arithmetic
  upper bound. In `field_condition_needed`, the chord with half-difference
  $1$ obeys both bounds and has a radius-four contact outside the rotation
  field. The field filter is essential.
- `interior_candidate_has_contact` exhibits the actual threshold-four site
  $-1+4\zeta^2$ in chart zero of the repetitive seed $3$. This checks that
  the common strict shift at the interior candidate addresses real contacts.

[Lean controls](../../scripts/reviews/ExceptionalOrbitReview.lean)

## Scope

The general construction chooses a finite dictionary and a bound on
pattern size at each radius. The proof uses classical choice and gives
neither a general enumeration procedure nor a bound on the internal
region needed to find a hit. The test at four reads exact occupied
coordinates in the calibrated internal plane. It identifies the orbit
and the chart relative to the hit, with the seed still unspecified.
The positive pair test uses the known radius. Criticality, observation
error, uniform bounds across radii, and a bounded search region remain
outside these results. A next test is to enumerate the contact candidates
at radius five and determine which rows actually fail the common-shift
criterion.

## Verification

I inspected the four new sources, rebuilt them in dependency order with
fresh `lean -o` outputs in a private `.lake` directory, and rebuilt
`TDCSG.Walls` and `TDCSG` against those outputs. The independent controls
passed through `import TDCSG` before I consulted the proof guide, overview
and routing materials. The author's `StarExceptionalOrbit.lean` also
passed, including `golden_fraction_between`. All 48 axiom checks across
the two scripts used only `propext`, `Classical.choice` and `Quot.sound`.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean scripts/reviews/ExceptionalOrbitReview.lean
caffeinate -i lake env lean scripts/walls/StarExceptionalOrbit.lean
```
