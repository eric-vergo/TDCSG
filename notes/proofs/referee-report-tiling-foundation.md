# Independent review of the tiling foundation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The six tiling modules pass independent compilation and checks through
`import TDCSG`. The pinned Mathlib API records a placed tile as a
prototile index and a coset of motions at that index. The carrier map can
identify distinct placements. The finite patch decoder instead receives
chosen symbols at registered addresses. [Tiling imports](../../TDCSG/Tiling.lean) ·
[Mathematical account](tiling-foundation.md)

## Geometry and motion

`Rhombs.corners` and `Rhombs.faces` take a `RhombTiling S` witness.
Both Penrose sides supply one. Each tile has nonempty interior, and
any intersection of distinct closed tiles is empty, a vertex, or a
whole unit edge. The patch consists of whole placements meeting a
closed ball. `penrose_crop_crosses_boundary` finds such a tile extending
beyond even the radius-zero crop on each Penrose side.
`crop_without_margin` exhibits two sets agreeing inside that ball
with different placement patches. The four-unit margin in
`patch_eq_of_inter_eq` suffices for arbitrary site sets.
[Rhomb placements](../../TDCSG/Tiling/Rhombs.lean) ·
[Independent checks](../../scripts/reviews/TilingReview.lean)

`Motion.isClosed_image_diskRotation_iff` accounts for the limit of
the fixed exterior part at the rim. The left unit disk touches the
test rhomb only at zero, and `Motion.image_tangent_ne` rules out a
closed placement after the left turn. `cancelling_word_at_rim`
verifies that a left turn followed by its inverse preserves the same
rhomb while failing `UniformTests` at the first letter. Uniform tests
suffice for a single isometry and fivefold palette transport. Passing
the four-corner test in the transported site set is a local claim.
Whole-plane tiling and matching rules require additional hypotheses.
[Disk motion](../../TDCSG/Tiling/Motion.lean)

## Markings and readout

`Marking.equiv` keeps the index fixed and permits a nonnormal symmetry
subgroup. `distinct_fibre_sizes` takes two prototiles with the same
two-point carrier. The bottom symmetry subgroup at one index gives
two placements over that carrier. The full stabilizer at the other
gives one. The plate's separate three-point example has three
placements per index and six above one support. Its illustrative
rhomb fan depicts the translation palette.
[Markings](../../TDCSG/Tiling/Marking.lean) ·
[Three-point example](../../TDCSG/Tiling/MarkingExample.lean) ·
[Plate](../figures/tiling/tiling-foundation.svg)

The addressed criterion requires injective retained row patterns and
equal lost-pattern sample counts. `reindexed_coherence` swaps two
addresses together with the erasure and recovers a nonzero off-diagonal
entry. `parity_erasure_not_correctable` erases the parity address of
the original rows. Different logical rows with the same sample then
have identical retained observations. Replacing the symbols by
supports in the encoder merges amplitudes. In the fixed marked encoder
with an extra support register, tracing out all marks instead yields
the normalized constant support state for each basis input. The latter
test verifies loss for the fixed encoder itself.
[Addressed readout](../../TDCSG/Tiling/Readout.lean) ·
[Fixed encoder](../../TDCSG/Tiling/ReadoutMarks.lean)

## Verification and handoff

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DautoImplicit=false -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true scripts/reviews/TilingReview.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/TilingPlate.lean --check
```

The six modules also compiled to fresh isolated artifacts before the
public check. The public script audited 33 declarations and found only
`propext`, `Classical.choice` and `Quot.sound`. The plate replay
matched the SVG byte for byte, and the rendered plate labels and
geometry agree with the article. The full build replayed existing
unused-tactic warnings in `CriticalRadius.Eight` and
`CriticalRadius.Twelve`. No mathematical issue surfaced in the
tiling foundation or its accompanying article.

Direction 1 can use the closed placement patches and test when its
motions satisfy uniform disk tests. Direction 4 can take a registered
observation table as decoder input and test cross terms. Direction 11
still needs a fixed encoder derived from actual tiling data. Compare
connected and scattered erasures of the same size on that one encoder
to test whether geometry changes recoverability.
