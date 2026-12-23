# Independent checks of golden Bell recovery and joint fivefold probes

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The public Lean results and both author scripts passed. I checked the
definitions and proofs, rebuilt the public umbrella, and ran the independent
script before reading the reports and author scripts.

## Golden singleton recovery

The receiver keeps the whole surviving register and knows the missing site.
For the fixed triangular encoder, the four survivor branches have the Gram
matrix of orthogonal logical and syndrome coordinates. The isometry uses
the nonzero branch amplitudes, preserves the orthogonal residual in the
failure summand, and gives that summand zero weight on every encoded input.
Projection contraction and the triangle inequality give the converse
for every finite-environment survivor decoder. The bound is attained.
The identity on matrix units also holds entrywise with an untouched
reference. For $m\ge6$, $n\ge24m-12$, the worst optimal loss lies in
$[1/(4m^4),1/m^4]$. With $m\ge1$, the optimal loss vanishes exactly
for sites $k\ge2m$. [Formal results](../../TDCSG/Tiling/GoldenBell.lean),
[decoder](../../TDCSG/Tiling/GoldenBellDecoder.lean).

At $m=1,n=12$, `first_bell_loss` obtains the loss $1/2$ directly
from the first-site bit difference and the one occupied cut. At the
threshold $m=6,n=132$, `last_leaking_site` checks both bounds at index
11, and `first_perfect_site` proves the full `Recovers` predicate at
index 12. [Independent checks](../../scripts/reviews/LossReview.lean).

The written trace-distance argument uses the phase-flip mixture on the
attained decoder and the Bell projector, extended by zero on the failure
summand, for the converse. The written constant follows by moving the
adjacent rounding difference onto the triangular weights. The resulting
positive and negative coefficients each have total absolute mass $1/m$,
and the rounding errors lie in $[-1,0]$. This gives the uniform
$1/m$ bound on the bit-probability discrepancy from the slope. The
rationalized loss then gives the limit $(2+\sqrt5)/16$ on the affected
sites. These two arguments were checked on paper. Identifying the
finite maximizing site remains open in the report.
[Author report](golden-bell.md).

## Fivefold probe depth

At closed radius $5/2$, matching prefixes preserve the distance between
the two arrivals. Undoing the first route reduces the separation test to
the seed. Two independent directions on a pulled-back rim give the
linear depth bound. For a known finite candidate set of $m$ sites,
the menu adds at most $\max(m-1,0)$ tests. Each test starts at the
original site in the concatenated experiment because its inverse restores
every input. Recovering a supplied relation requires decoding both sites
against the known candidate set. [Formal results](../../TDCSG/Walls/JointProbe.lean).

The independent `short_collision_long_schedule` test puts zero and a
distinct site in one quadratic arrival budget. All words of depth at
most $N$ agree on the pair. The joint schedule separates it and must
have length greater than $N$. In `placed_halts_iff`, the scaled side
and its transport are chosen before $N$. Both translated endpoints
miss the scaled vertex set. The same transport and displacement
persist, and halting with either output is equivalent from any
fixed history for rules whose probe depth is bounded by $N$. A probe
counts the prefix and the queried letter.
[Independent checks](../../scripts/reviews/LossReview.lean).

The intermediate collision in the placed-side proof agrees through
$\max(N,|w|)$, as stated in the author report. The exported
`placed_control` retains agreement through $N$ and states transport by
$w$ separately. For arrival budget $L$, the worst necessary pair depth is bounded
below at order $\sqrt L$ and above at order $L$. A matching lower
bound on menu size and intrinsic selection of Penrose incidences remain open.
[Author report](joint-probe.md).

## Reproduction

From the worktree root, run the build and the scripts through the public
imports. All 51 printed axiom reports list only `propext`,
`Classical.choice` and `Quot.sound`. The script command disables the
Mathlib linter for diagnostic hash commands so the axiom reports remain
visible.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in GoldenBell JointProbe LossReview; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -Dlinter.mathlibStandardSet=true \
    -Dlinter.style.longLine=true -Dlinter.hashCommand=false scripts/*/"$script.lean" || exit
done
```
