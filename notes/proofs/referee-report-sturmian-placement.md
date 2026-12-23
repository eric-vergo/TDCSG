# Independent review of placement and strict mechanical returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Both results pass.** I checked the definitions and proofs, rebuilt the public
module, re-elaborated all five files and tested fresh examples through
`import TDCSG` before reading the articles. Both scripts and the new checks
reported only `propext`, `Classical.choice` and `Quot.sound`.

## Placement and scope

In [optimal placement](critical-sturmian-placement.md), `placement_offsets`
gives $h=v_0-v_1$ and the seam offset $-v_1$. The two seam tests therefore
shift the pulled-back centres by $+v_1$. The [four endpoint costs](transport-synthesis.md#which-slopes-occur)
give one finite enclosing disk. For irrational $0<a<1$ and the prescribed
nonzero translations, `minimum_tracks` and `minimum_mixedTracks` give a
minimizing base and squared radius in the rotation field at the least
common multiple. The optimum works for every phase.

I checked the order conventions using half-turns. Chronological
`[.a, .b]` adds four, while rightmost-first `[(false, 1), (true, -1)]`
subtracts four. At orders $(4,5)$ the expansion of a zero right power
fixes every point but requires radius at least two at $-1$.
`mixedTracks_iff` excludes the golden slope at $(3,8)$.

The empty pair fails infinite endpoint range. I included it alongside
a feasible pair in `minimum_menu` at order five. I also used
`unbounded_placement` to force failure at any specified radius while
preserving both global maps and feasibility at a larger radius.
This gives no lower bound on the best unrestricted spelling.
Attainment and algebraicity of that infimum remain open.

## Strictness at the minimum

At phase $1-a$ the golden bits begin with one then zero.
[Strict rephasing](critical-sturmian-strict.md) counts at most two
consecutive word indices with rim tests, allowing several contacts
within a word. After rephasing to $a$, I checked `Tracks.tail_isLUB`
at the fivefold menu minimum alongside strict costs at every index and
an infinite `strictOrbit`. At $(4,5)$ I combined `MixedTracks.rephase_strict`
and `MixedTracks.no_clearance`. The infinite `openOrbit` uses the original
orders. Every finite prefix works at smaller radii, yet no single
smaller radius replays even a tail. This concerns the given words and
sites. It proves neither first visits nor optimality over all orbits.

For the proposed loop at the wrap, test whether a farthest contact
must come from the last copy of the translation by $-h$. The other
copies' tests lie on segments between the extreme translates. A contact
at the far extreme would be tested on both consecutive visits.

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build +TDCSG.CriticalRadius.SturmianPlacementMenu +TDCSG.CriticalRadius.SturmianStrictMixed +TDCSG:olean
lake env sh -ec 'for f in TDCSG/CriticalRadius/SturmianPlacement*.lean TDCSG/CriticalRadius/SturmianStrict*.lean; do lean "$f"; done'
lake env lean scripts/critical-radius/SturmianPlacement.lean
lake env lean scripts/critical-radius/SturmianStrict.lean
```
