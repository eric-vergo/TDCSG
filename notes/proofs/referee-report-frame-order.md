# Finite frames and hidden-loss order review

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I reviewed the finite-frame, hidden-spin and spin-quartic definitions and
proofs on `codex/holonomy`. The independent script imports only `TDCSG`.
I built the umbrella library and ran that script before reading the author
notes and checks. I then ran the three author scripts and checked the
proof notes, directions 4 and 9, the proof index, and the quantum and
algebraicity roles. [Independent Lean checks](../../scripts/reviews/FrameReview.lean)

## Finite frames

`TDCSG.CriticalRadius.FiniteWindow.infinite_orbit_iff` holds for each
prescribed seed when the orders have nonzero least common multiple. The
proof uses orbit containment in the free-right motion for all right
radii, equality of sites and the actual orbit in the containing disk,
and a finite bound on frames for seeds outside it. The quantity counted by
`short_support` and `count_iff` is the number of distinct affine
frames. Up to $L$ frames can give the same site, where $L$ is the
common order. [Frame paths](../../TDCSG/CriticalRadius/FiniteWindowPaths.lean)
[Short supports](../../TDCSG/CriticalRadius/FiniteWindowSupports.lean)

Under `Orders m n`, `isLeast_threshold` attains the finite count,
`mem_field` puts every minimizing seed and the squared threshold in
the rotation field, and `isAlgebraic_threshold` makes the threshold
algebraic over the rationals. Compact nested seed sets yield
`exists_infinite_orbit` at the containing radius $H+2$ and
`group_iff` for existence of a right radius giving an infinite group.
The finite number of sites on the left rim makes
`strict_from_orbit` work and yields `threshold_lt_limit` at every
finite stage. The unequal-radius setting and the original algebraicity
question are described by Hearn et al. on pp. 30, 33 and 36.
[Threshold and attainment](../../TDCSG/CriticalRadius/FiniteWindowThreshold.lean)
[Strictness](../../TDCSG/CriticalRadius/FiniteWindowStrict.lean)
[Hearn et al.](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf)

The independent `mixedBoundary` and `mixedThresholdWitness` checks
use orders $(3,5)$. They verify finiteness for every right radius
below $H$, an infinite orbit at $(H,H+2)$, and an algebraic
threshold at index one with a seed in the order-15 field that reaches
at least 17 frames. The `pentagonEndpoint` check uses $(2,5)$.
It verifies simultaneous finiteness for every right radius at the
closed endpoint even though a seed reaches at least 40,051 frames
there. This tests the distinction between `finite_window`, which
includes equality, and `encard_orbit_le_of_lt_endpoint`, which bounds
the site count by $LB$ on the open window. The finite tests define
the endpoints exactly. The notes leave their numerical evaluation and
the algebraicity of the limit open.
[Finite window](../../TDCSG/CriticalRadius/FiniteWindow.lean)
[Proof note](finite-window.md)

## Hidden loss

In `TDCSG.Walls.HiddenSpin.Possible` the encoder, finite environment
and receiver are chosen before the lost site. In the cyclic convention
both columns of the rephased encoder acquire the same scalar.
`recovered_eq` removes it on arbitrary joint matrices including the
failure sector. The optimality theorems `optimal_fidelity`, `optimal_gap` and
`optimal_diamond` apply to all isometric encoders in this convention.
The tests use squared pure-state overlap and dual trace-norm bounds
with arbitrary finite references. Ouyang's Fact 1 uses full permutation
invariance for a related reduction from unlabelled deletion to erasure.
[Hidden-loss channel](../../TDCSG/Walls/HiddenSpinChannel.lean)
[Schumacher, §4.1](https://arxiv.org/pdf/quant-ph/9604023)
[Watrous, §2](https://arxiv.org/pdf/0901.4709)
[Ouyang, Fact 1](https://arxiv.org/pdf/2102.02494)

For the rephased encoder in increasing order, `increasing_bound`
gives $F_0+F_1\le1$. The common receiver in `increasing_pauli`
has zero failure on every joint matrix, and `increasing_attain`
and `increasing_obstruction` give sharp guarantees on this encoder.
The two ordering checks verify that a common cyclic receiver exceeds
one half at every loss on that encoder, every common increasing
receiver scores at most one half at some loss on it, and every cyclic
receiver falls strictly below one half at some loss on the original
encoder. The original-code Bell optimum is `original_optimal`.
Its other three sharp cyclic values have a written proof. Copying the
output letter removes coherences after tracing the environment. Both
correct-letter probabilities equal $2p$. The resulting Pauli weights
give the three bounds, and the Bell converse shows they are sharp. The optimum over all encoders in increasing order
remains open in these artifacts.
[Proof note](hidden-spin.md)
[Increasing-order decoder](../../TDCSG/Walls/HiddenSpin.lean)
[Original-code receiver](../../TDCSG/Walls/HiddenSpinFixed.lean)

## Quartic identities

`TDCSG.Walls.SpinQuartic.flatten_eq_cut` connects the rows to the
actual local decoder branches. The identities use complex bilinear
transpose in `sharp`. They hold for arbitrary amplitude tensors.
`increasing_det_relation` gives $d_0-d_1+d_2=0$, and
`increasing_quadratic_eq` and `increasing_quartic_relation` give a
common $H$ and $2\sum_t p_t=3H^2$. The survivor transposition changes
the middle determinant sign in `cyclic_det_one` and preserves the
entire spin-flip product in `cyclic_kernel_eq`. Luque and Thibon's
three determinant arrays give $L=d_0$, $M=-d_1$, $N=d_2$ in the
specified bit order. Their degree-two expression is half the trace
used here. [Quartic declarations](../../TDCSG/Walls/SpinQuartic.lean)
[Proof note](spin-quartic.md)
[Luque and Thibon, equations 5–10](https://arxiv.org/pdf/quant-ph/0212069)

The independent `sparseQuarticProbe` constructs a complex tensor
whose middle increasing matrix is diagonal with entries
$1,1,1,-1$. It gives middle determinants $-1$ and $1$ in
increasing and cyclic order, respectively, and quadratic trace zero.
It verifies `no_common_ratio` on a tensor satisfying the zero-trace
and nonsingularity hypotheses. The theorem also requires a nonzero
proportionality factor. Direction 4 and the quantum role state these conditions. The proof
index links the identities and leaves their application to decoder
equality open. Direction 9 and the algebraicity role
preserve the distinction between finite-stage algebraicity and the
open limit. [Research directions](../planning/physics-directions.md)
[Proof index](../planning/research-agents.md#proof-index)
[Quantum role](../../.codex/agents/tdcsg_quantum.toml)
[Algebraicity role](../../.codex/agents/tdcsg_algebraicity.toml)

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in FrameReview FiniteWindow HiddenSpin SpinQuartic; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean" || exit
done
```

The umbrella build passed with existing unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
All four downstream scripts passed with warnings treated as errors.
All 71 printed axiom lists contained only `propext`,
`Classical.choice` and `Quot.sound`. The checks used the integrated
worktree and its public imports.
