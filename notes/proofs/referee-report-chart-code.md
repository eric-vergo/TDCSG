# Independent review of two-disk records and the one-chart code

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [record bound](two-disk-patterns.md) and [one-chart construction](one-chart-code.md)
hold with the stated choices of sites, radius and decoder. The
[public-import checks](../../scripts/reviews/ChartCodeReview.lean) give two
stronger conclusions. Registration still permits unwanted words.
Allowing exceptions of area zero still leaves a decoding obstruction.

## What registration keeps

Write $F_5$ for the first fivefold infinite-orbit threshold and
$N_5=2\sqrt{4-\sqrt5}$ for the necklace radius. For $r>F_5$, `registered_iff`
characterizes a registered label $b$ by weight zero and $2P(b)$ in the
closed seed sublevel. The physical seed is $-2P(b)$. The
[chart identity](../../TDCSG/Walls/OrbitRow.lean) holds on the whole
internal plane. The origin always reads occupied (`fixed_origin`).
Both [physical](../../TDCSG/Physics/Lattice.lean) and
[internal](../../TDCSG/Walls/StarModel.lean) projections distinguish
labels of equal weight. Dropping the order of the addresses can still
merge readings, as in the [six-site swap](../../scripts/tiling/OneChart.lean).

Suppose a registered shift hits $I(a)$ with $a$ of weight zero. The shifts
hitting it with registration are stable under $b\mapsto a-b$ by `registered_sub`. If a distinct
weight-zero address $I(c)$ always agreed with it, the same set would be
stable under $b\mapsto c-b$. Composing gives a nonzero translation preserving
a nonempty bounded set of physical projections, an impossibility
(`distinguish`). The hypothesis of one hit matters.

Apply this to two copies of one bit in the all-ones reading. For
$r\ge N_5$ and $n\ge 2$, `registered_extra` gives an additional registered
word of zero amplitude in both columns on the very list realizing
all eight rows with bounded gaps. This proof gives no frequency for
the extra word. The [geometric avoidance theorem](../../TDCSG/Tiling/OneChart.lean)
fixes the list before the unavailable region with arbitrarily large
holes, then chooses the eight shifts. It imposes no such avoidance on
the extra word.

## Two different limits on observation

- **Fixed tests.** The [count](../../TDCSG/Tiling/CirclePatterns.lean)
  enlarges the radius before perturbing centers. This keeps every
  selected closed witness. At tangency eight coincident pairs permit
  every weak assignment. Even the singleton in `separate_offsets`
  needs separate offsets for its bits. For fixed addresses outside
  the weight-zero module the mask forces zero. A shattered set can
  contain none of those addresses. For one fixed $r\ge N_5$ and one
  eligible chart per word the [support bound](../../TDCSG/Tiling/Shatter.lean)
  gives distance at most seven for a nontrivial binary isometry on
  these sites alone. The failing loss may be scattered.
- **Area sectors.** Fix any sector $i$ with $r_i\ge N_5$ and any $m$
  tests. If the alphabet exceeds $1+m+2m(2m-1)$, every deterministic
  decoder fails for some letter on a set of positive area where that
  letter has nonzero amplitude (`sector_error`). Otherwise positive mass for every letter
  would force a separate record for each. The [392-letter example](../../scripts/tiling/CirclePatterns.lean)
  supplies actual codes. The error probability and the effect of adaptive
  tests remain unquantified.

## Exact recovery

The [encoder](../../TDCSG/Tiling/TripleCodeBasic.lean) is fixed before
the known loss. A transversal supports the logical basis projectors,
and a whole class supports logical $X$ in the parity basis.
The [two tests](../../TDCSG/Tiling/TripleCode.lean) detect different
leaks. On nine sites, losing one class and one copy of another leaves identical lost
basis states, a nonzero cross term and no decoder on either side
(`neither_side`). The [full isometry criterion](../../TDCSG/Tiling/DistanceRecovery.lean)
covers all matrix units. At nine sites [127 of 512](../../scripts/tiling/TripleCode.lean)
loss sets work. The distance three attains the support bound on the
selected rows. After the logical Hadamard, `shor_all` checks the signed
repetition product at every word, including zeros. The chart supplies
no preparation gates. A useful next test is whether a periodic control
with the same selected rows also forces an extra registered word.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for f in Distance DistanceRecovery Shatter CirclePlacement CircleMinima \
    CirclePatterns TripleCodeBasic TripleCode OneChart
do
  caffeinate -i lake env lean -DautoImplicit=false "TDCSG/Tiling/$f.lean"
done
for f in CirclePatterns OneChart TripleCode ChartCodeReview
do
  caffeinate -i lake env lean scripts/*/"$f.lean"
done
```

The build and direct checks passed. I also replayed the scripts with
only `import TDCSG`. An axiom audit of all 70 public theorems in the
nine source files and 37 named script theorems found only `propext`,
`Classical.choice` and `Quot.sound`.
