# Independent review of rational taps and rim deletion

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The public build and all three downstream scripts passed. The review found
no correction to the recognition criteria, deletion bounds or their stated
scope. The proofs and fresh controls were checked before the author scripts,
proof notes and research summaries were compared.

## Rational taps

At slope $3/7$, `grid_tie` checks taps zero and one on the neighboring
boundaries $3/7$ and $4/7$. The readings are $01$ and $10$, including the
simultaneous entry and exit at $4/7$. The six-row table
$010,000,001,101,111,110$ has increasing phase witnesses at taps $0,2,5$.
Swapping the second and third rows preserves the readings with independent
phases. The first edge then forces two directed switches at the same index,
which rules out increasing phases. See `hexagon_order` and
`scrambled_order`. [Independent checks](../../scripts/reviews/ArcDeletionReview.lean)

The largest gap for residues $0,2,5$ is three. Cutting after it gives
residues $2,4,0$ in column order and span four. A finite check of normalized
residue lists rules out span three. In `unreduced_mass`, four unit masses
pass the square test at $2/4$, while the tap test rejects every residue
list. Coprimality is essential to the recognition converse. The general
span criterion still applies with a nonreduced denominator, and it also
applies to partial tables. Its phase translation leaves the prescribed
seam problem open. [Span and mass checks](../../scripts/reviews/ArcDeletionReview.lean)
· [Recognition and square family](arc-grid.md)

## Rim deletion

`independent_deletions` gives two actual layer orbits with three readings
at every intermediate calibration tolerance. Deleting the first reading
from one and the last from the other makes both survivor pairs close.
For every deletion position shared by the two orbits, at least one
aligned survivor pair is strictly separated. The result uses the same
word on both seeds and tests comparisons across different full-word
times. [Physical control](../../scripts/reviews/ArcDeletionReview.lean)

For three readings at $h=1/20000$ and order two, the fresh controls
give $17\le M\le144$ at each closed intermediate endpoint and
$27\le M\le524$ at the fine tolerance $h/10$. At zero survivors every
physical code has at most one member. The author script also verifies
the exact maxima for two readings, eight at intermediate precision
and fourteen at fine precision. The general sandwich establishes the
order of growth with window length. Sharp constants for longer
windows remain open. [Independent bounds](../../scripts/reviews/ArcDeletionReview.lean)
· [Exact two-reading bounds](../../scripts/smoothing/RimDeletion.lean)

On a three-symbol alphabet, `checksum_projections` isolates the need
for each of the two residues. The length-two examples $01,10$ and
$01,02$ share possible outputs and agree in one residue each.
`checksum_wrong_length` shows a collision when the modulus for length
one is applied to $01$ and $10$. At the correct length-three modulus,
$000$ and $012$ agree in both residues and share a survivor after two
losses. This last example concerns unrestricted words. The physical
packing bound uses the constrained intact language and the one-loss
criterion on aligned survivors. [Checksum checks](../../scripts/reviews/ArcDeletionReview.lean)
· [Physical bounds and checksum](rim-deletion.md)

For a next finite check, preserve the original time indices on two
survivor lists and enumerate allowed constrained insertions.
The independent-deletion control identifies where enforcing one shared
index would drop real collisions. The two-loss checksum example leaves
open whether the constrained rim language admits that kind of collision.

## Replay

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in ArcDeletionReview ArcGrid RimDeletion; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean" || exit
done
```

The build completed with existing compiler warning traffic. The scripts
passed with warnings treated as errors. All 67 axiom reports across
the three scripts list only `propext`, `Classical.choice` and
`Quot.sound`. The review checked the proof notes and scoped research
summaries against the Lean interfaces. It did not independently verify
the external bibliography.
