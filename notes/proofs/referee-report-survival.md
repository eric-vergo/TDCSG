# Review of safe components, thin walls and one-anchor capacity

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The three results pass independent review on the public Lean interface. For
order five above onset, every nowhere dense censor allows a component large
enough for any **prescribed** finite bank. A single closed line wall can
still bound the number of sites accessible from **each fixed** anchor of
a prescribed orbit. Closed censors with the five thin height projections
give a stronger guarantee on that same orbit. One anchor suffices for
every crop and dimension, with the sharp positive clearance range in the
guaranteed central disk.

## Kernel checks

`lake build TDCSG` succeeded. The build emitted unrelated unused-tactic
warnings in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
The three author scripts and the independent script ran with warnings as
errors, using only `TDCSG` as their import. All 35 axiom checks in the
three author scripts and all seven independent checks reported only
`propext`, `Classical.choice` and `Quot.sound`.
[ThinWall](../../scripts/walls/ThinWall.lean) · [PrefixSafe](../../scripts/walls/PrefixSafe.lean) ·
[LineSafe](../../scripts/walls/LineSafe.lean) · [SurvivalReview](../../scripts/reviews/SurvivalReview.lean)

The independent checks were written and replayed before reading the
author's scripts and writeups. All names below are in
`TDCSG.SurvivalReview`.

| Lean check | What it exercises |
|---|---|
| `proper_prefix_obstruction` | At radius two, the word consisting of an inverse turn and its reverse starts and ends at zero and hits a forbidden nonzero site midway. |
| `wall_preserves_step` | A closed nowhere dense wall retains both ends of that actual nontrivial step and still gives finite pooled endpoints at every anchor reachable from zero, with the access radius free. |
| `singleton_has_uncut_orbit` | Deleting the origin leaves an entire infinite orbit intact for some surviving seed within distance one of the origin. |
| `fixed_words_for_menu` | The width-two menu words and a margin below the operating radius are fixed before the censor and infinite orbit. The common anchor works for all tested words through every prefix against the closure of the censor. |
| `finite_censor_one_anchor` | With `{0, 1}` deleted from the zero-orbit problem at radius `R + 1`, one surviving anchor within distance `1/8` has the common closure and unlimited capacity in every positive crop. The same anchor fits four logical qubits below the bound in the radius-`1/4` crop, while every width fails at the sharp two-qubit endpoint in the radius-`1/2` crop. |
| `closed_nowhere_dense_obstruction` | With zero protected at radius `R + 1`, a single closed nowhere dense wall supports banks of every positive width in the radius-`1/2` crop as the anchor varies, while every fixed anchor fails `AllCrops`. |
| `countable_censor_obstruction` | Deleting the countable infinite zero orbit leaves every potential anchor with an empty component. The author check `remove_orbit` also proves that this deletion is nonclosed and satisfies `ThinHeights`. |

Replay from the repository root.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in SurvivalReview ThinWall PrefixSafe LineSafe; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean" || exit 1
done
```

## Thin wall

`Safe` checks the initial point, each intermediate prefix and the final
point under the actual signed disk permutations. The inverse letters
reverse edges, so a surviving anchor gives its connected component of the
orbit graph after vertex deletion. A forbidden anchor gives the empty set.
The construction allows the original route from a seed to its anchor to
pass through forbidden sites. The two integral readings in the rotating
frame determine an endpoint once the frame is fixed. Each signed
coefficient changes by at most four. The residue construction provides
arbitrarily high bands of five consecutive forbidden levels for each of
countably many specified shifts. Applying the four scalings by
$\pm 1$ and $\pm(\varphi-1)$ bounds both integral coordinates in both
directions. Compactness on the circle and the countable fibers of its
real lift give a closed countable set of heights. The pullback across the
five projections is a closed nowhere dense countable union of lines.
The finite protected sites enter before the residue construction and are
missed in every projection. The resulting finite set of possible endpoints
can depend on the anchor, and covers the union over all real walk radii.
These checks agree with `exists_common_wall` and `exists_protected_wall`.
[Definitions](../../TDCSG/Walls/ThinWallBasic.lean) ·
[Lift](../../TDCSG/Walls/ThinWallLift.lean) ·
[Residue construction](../../TDCSG/Walls/ThinWallBarrier.lean) ·
[Theorem and note](thin-wall.md)

For the countable thinning, each prefix reached using the walk radius
$r$ from an anchor reached at access radius $s$ lies in the corresponding
seed orbit at $\max(r,s)$. Intersecting with the all-radius saturation
therefore preserves every tested prefix on these orbits. The thinner
set is nowhere dense, may fail to be closed, and has zero Hausdorff
length by countability. Conversely `residual_uncut` fixes a meagre
censor first and gives a residual set of seeds that miss it under every
positive common order and all real radii. Dropping idle letters is what
allows the exceptional seeds to be tested using countably many global
isometries. These quantifiers permit the finite protected return and the
simultaneous bank-width obstruction. Arbitrarily long walks with repeats
are compatible with finite components. [Dual theorem](../../TDCSG/Walls/ThinWallDual.lean) ·
[Thinning and bank separation](../../TDCSG/Walls/ThinWall.lean)

## Prefix protection and finite deletion

`protect` takes a finite tuple from the zero orbit at an intermediate
radius and a tuple property holding on a neighborhood. It fixes the
words, a positive central ball and a strict common activation margin
before the censor. For each nowhere dense censor, it discards the
preimages of its closure under the finitely many prefix isometries.
The surviving open set is chosen before the orbit and meets every
infinite orbit at the operating radius by central density. In the bank
application the same tuple has the movable table for every grouping and
initial mask. Clearance uses a separate placement with a reserve between
the requested clearance and the clearance of the construction. Its
sharp range applies for $0<\rho\le r-R$ and $k\ge2$ in the affine model,
with arbitrary width allowed in the upper bound. For larger crops the
construction gives the sufficient bound using $\min(\rho,r-R)$.
[Lean declarations](../../TDCSG/Walls/PrefixSafe.lean) ·
[Prefix-safe note](prefix-safe.md)

The separate finite-deletion argument in the note is sound. If no
vertex of the orbit is deleted, the graph is connected. Otherwise every
surviving component contains an undeleted neighbor of a deleted vertex,
by looking just past the last deleted vertex on a path to that component.
The finite degree bound gives finitely many surviving components, so
one has zero as an accumulation point. For a letter strictly active at
an accumulation point, sufficiently close distinct component vertices
have distinct images under the same rotation. Finitely many forbidden
vertices can spoil only finitely many of those images. The images that
survive are adjacent to their original component vertices. This
propagates accumulation along every active spelling of a smaller-radius
zero-orbit endpoint. Central density there and taking the smaller radius
up to $r$ give the entire closed central disk. This is a written proof
in the note. The one-anchor conclusion for finite deletion is also
kernel checked through the stronger closed countable case in
`all_crops_of_countable`. [Finite-deletion argument](prefix-safe.md#when-one-anchor-suffices) ·
[LineSafe](../../TDCSG/Walls/LineSafe.lean)

## One anchor

Closedness of $D$ and compactness of the chord parameter interval make
every bad-shift set closed. Testing an appropriate transverse height for
each prefix gives that set empty interior. Avoiding the union for the
finite list of chord prefixes produces an open dense set of shifts.
The openness is what ensures an actual anchor in a prescribed countable
orbit via the central closure theorem. The translated irrational return
then puts the chord in that component's closure. A second use of the
height test, with a nonzero slope along the chord, lets Baire's theorem
choose a chord point avoiding every global word. From this limit point
each smaller-radius spelling has strict activation at the operating
radius. Continuity and closed-censor avoidance carry its endpoint into
the same component closure. For each target in the strict seed sublevel
one can choose a smaller radius giving an infinite orbit from that chord
point and covering the target in its closure. The resulting inclusion
is the claimed common accumulation set, by `common_limits`.
[Chord and propagation](../../TDCSG/Walls/LineSafeChord.lean) ·
[Common accumulation set](../../TDCSG/Walls/CutDescentLimits.lean)

Both closed countable sets and closed sets of zero one-dimensional
Hausdorff measure satisfy the height hypothesis. The existential anchor
precedes all crop sizes, logical dimensions, widths and clearances.
Every positive crop has unlimited capacity. For $0<\rho\le r-R$ its
closure is exactly the corresponding closed disk. At $k\ge2$ and
positive clearance the supremum is $\rho\sin(\pi/(4k))$, with every
smaller positive value attained at width $2k$ and the supremum excluded
at every width. The height criterion is sufficient. The counterexamples
support the need for a restriction beyond closed nowhere density, and
for closedness in the countable-censor theorem. No exact clearance
range for larger crops or uniform numerical bound on path length is
established here. [Theorems](../../TDCSG/Walls/LineSafe.lean) ·
[Line-safe note](line-safe.md)

## Scope and sources

The current proof notes, physics directions §1, research-agent summary
and quasicrystals role agree on the separation between endpoint
selection, discrete prefix safety, and the one-anchor result. The
qualified density claim in the thin-wall note distinguishes orbits dense
in the disks at suitable radii from the general central density guarantee
above onset. The first-exit and length comparisons are cross-references
to separately reviewed work, as is capacity on arbitrary surviving
components. The closed-disk model and normalization are on p. 30 of
the Bridges proceedings, whose Theorem 2 gives an infinite orbit from
zero at the fivefold contact. The canonical proceedings URL uses
`archive.bridgesmathart.org`. The `www.archive` variant did not resolve
in the source check. [Physics directions](../planning/physics-directions.md#1-which-patches-does-the-dynamics-select) ·
[Research agents](../planning/research-agents.md) ·
[Quasicrystals role](../../.codex/agents/tdcsg_quasicrystals.toml) ·
[Hearn et al., Bridges 2023](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2)

Disk words place vertices at discrete turn boundaries. Prefix safety
imposes neither avoidance throughout a continuous circular sweep nor
confinement of intermediate vertices to the endpoint crop. The one-erasure
width and clearance claims concern the labelled affine register model.
Grouping, encoding amplitudes and the recovery operation are supplied
separately. The cited Knill–Laflamme theorem supplies the exact
error-correction criterion for a specified error family. It supports the
disclosed register-erasure interpretation of the recovery result.
[Recovery theorem](../../TDCSG/Tiling/DistanceRecovery.lean) ·
[Knill and Laflamme, Theorem 3.2](https://arxiv.org/pdf/quant-ph/9604034#page=13)
