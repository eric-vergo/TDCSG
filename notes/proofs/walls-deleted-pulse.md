# One lost reading of a rotating disk flag

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At radius two, with unknown order from three through eight, **21 nominal
ticks** distinguish the order after one unlocated loss. The observer sees
20 bits. With one, two or three substitutions on the surviving record,
the respective nominal thresholds are **28, 35 and 38**. For every
larger budget the [sharp duration](walls-deleted-threshold.md) is
$8t+13$.

## The two clocks

Use the [indexed pulse](../../TDCSG/Walls/IndexedPulse.lean) of order
$n$, width $\lfloor n/3\rfloor\le u\le\lceil n/2\rceil$ and phase $a$.
Bit $i$ tests $(i+a)\bmod n<u$. Each candidate can lose any one reading
$d$ among $0,\ldots,L-1$, including either endpoint. For $0\le i<L-1$
the surviving bit at $i$ comes from tick $i+[d\le i]$. The clockwise
turn still occurs. [DeletedPulse.placement](../../TDCSG/Walls/DeletedPulse.lean)
gives this correspondence for every calibrated strict circle. The
identification theorems use the entire stated width range. The Lean
placement theorem takes a calibrated orbit as input.

At $L=20$ take $(n,u,a,d)=(7,2,1,0)$ and $(8,2,3,7)$. One loses a one,
the other a zero. Both records have ones exactly at $5,6,12,13$.
[Disk collision and masked separation](../../TDCSG/Walls/DeletedPulseBounds.lean)
construct the two physical orbits and prove the distinction from a
registered mask. At the original indices the words disagree at $0,5,7$.
Masking $0$ and $7$ leaves the disagreement at $5$. A model with directed
bit changes or independent costs at fixed sites needs a separate choice
of clock alignment before applying those costs.

## Exact test and thresholds in Lean

For fixed losses, a common record within $t$ substitutions of each
candidate exists exactly when the aligned distance is at most $2t$.
[scan_iff and test_iff](../../TDCSG/Walls/DeletedPulseTest.lean) check
all positions in linear work per phase pair. Reading backwards, keep
four suffix costs according to which clocks have already skipped a tick.
For each clock still awaiting a skip, compare the cost of skipping now
with that of deferring. At the right endpoint deferral costs zero.
The finite test ranges over all widths and canonical phases of distinct
orders. Identification persists with length since a loss beyond a
truncated record can be placed at its final nominal tick.

[clean_iff and eight_iff](../../TDCSG/Walls/DeletedPulseSharp.lean)
give both directions. Each row below exhibits ambiguity one tick short.
The tuples list order, width, phase and lost tick.

| Cutoff | Substitutions | Nominal threshold | First candidate | Second candidate |
|---:|---:|---:|---|---|
| 4 | 0 | 11 | (3,1,1,8) | (4,1,2,3) |
| 5 | 0 | 14 | (4,1,1,11) | (5,1,2,4) |
| 6 | 0 | 15 | (5,2,1,0) | (6,2,3,5) |
| 7 | 0 | 18 | (6,2,1,0) | (7,2,3,6) |
| 8 | 0 | 21 | (7,2,1,0) | (8,2,3,7) |
| 8 | 1 | 28 | (7,2,1,0) | (8,2,3,7) |
| 8 | 2 | 35 | (7,2,1,0) | (8,2,4,14) |
| 8 | 3 | 38 | (7,2,1,34) | (8,2,3,15) |

## Bounds in Lean and further tests

For $K\ge6$, put $n=K-1$ and $w=\lfloor K/3\rfloor$.
The pair $(n,w,w-1,0)$ and $(n+1,w,w+1,n)$ agrees for $3n-w$
surviving bits. Thus `adjacent_necessary` gives the nominal lower bound
$3K-\lfloor K/3\rfloor-1$ even without substitutions.
For any cutoff and budget, `sufficient` gives three times the
[indexed duration](../../TDCSG/Walls/IndexedPulseDuration.lean).
The relative lag is zero, then $1$ or $-1$, then zero. One of the three
runs must cover the indexed duration.

At cutoff eight the minimum nominal length lies between $8t+13$ and
$8t+44$ for every $t$. For the lower bound, $(4,1,0,4)$ and $(8,2,1,7)$
agree for eleven surviving ticks and incur two discrepancies per next
eight (`four_eight`, `necessary`). For the upper bound each fixed-phase
run of distance $r$ has length at most $4r+12+3(r\bmod2)$ by the
[registered threshold](../../TDCSG/Walls/IndexedPulseEight.lean).
Summing with total distance at most $2t$ gives at most $8t+42$
survivors (`eight_sufficient`).

[Replay](../../scripts/walls/DeletedPulse.lean) with
`lake env lean --run scripts/walls/DeletedPulse.lean`. Experiments checked
both sides of the adjacent lower bound at zero substitutions for
$9\le K\le16$, and of $8t+13$ at cutoff eight for $4\le t\le20$.
The [directed-edge proof](walls-three-edges.md) gives sharpness of the
adjacent lower bound for zero substitutions at every $K\ge6$.
At cutoff eight, [coupling the four suffix costs](walls-deleted-threshold.md)
preserves the shared phases and proves the lower bound is attained for
every $t\ge4$.
