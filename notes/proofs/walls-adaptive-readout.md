# Adaptive parity readout in one fivefold orbit

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For six translates of one infinite fivefold chart, parity costs **two
adaptive occupation queries or three fixed queries**. All three sites
used by the adaptive protocol lie within internal radius nine. The
lower bound for a fixed pair allows arbitrary sites in the entire
internal plane and an arbitrary decoder.
[Lean statements](../../TDCSG/Walls/AdaptiveReadout.lean)

## The six observations

Use the closed disks of order five at radius $r=\sqrt{17/2}$ and chart
zero of the orbit of seed zero. Write $P(a)$ and $I(a)$ for the physical
and internal projections of a weight-zero integer label $a$. For
$d=(-16,13,-5,-5,13)$ and $k=(-2,0,2,4,5,6)$, translate the chart by
$I(k_i d)$ on input $i$. The corresponding physical offset is
$x_i=2P(k_i d)=k_i(18\sqrt5-40)$. These offsets increase strictly and
span less than two. The six full translated sets are distinct.

Query the internal site $I(a)$ for one of these labels.

| Probe | Label $a$ | Answers on inputs 0 through 5 |
| --- | --- | --- |
| A | $(1,-1,2,-2,0)$ | 011100 |
| B | $(-2,4,-3,1,0)$ | 001000 |
| C | $(-1,1,1,-3,2)$ | 000001 |

Ask A. After a hit return B's answer. After a miss return the negation
of C's answer. The result is true exactly for inputs 0, 2 and 4.
Reading all three sites in advance permits the same decoder.
The table is checked by exact sign tests on the squared distances
in $\mathbb Z[\sqrt5]$. The radius-nine crop can be enumerated in
$[-5,5]^5$ with coordinate sum zero, using the same occupation test
and an exact internal norm test.
[Data and certificates](../../TDCSG/Walls/AdaptiveReadoutData.lean)

## Why fixed probes lose changes

At or above the fivefold necklace radius, the physical window is the
union of the two closed disks. For a fixed probe with a weight-zero
label, occupation at offset $x_i$ tests $2P(a)-x_i$ against that union.
A horizontal line meeting the disks cuts two equal closed intervals.
The left endpoints are separated by two, as are the right endpoints.
An ordered family of offsets spanning less than two therefore gives
at most two adjacent changes in each probe's answer. Sites outside
the weight-zero module are always empty.

Each adjacent change of a decoded target bit needs at least one
probe whose own answer changes there. With $m$ fixed probes the
target can thus change at most $2m$ times. More precisely, if it
changes more often, there is an adjacent pair across a target
change with identical complete probe records. In the experiment
parity has five adjacent changes.
[General lower bound](../../TDCSG/Walls/AdaptiveReadoutBasic.lean)

Interval group testing uses queries on consecutive indices to
identify a hidden subset. Here each occupation question is generated
by the disk geometry, and the task is to read one bit of a single
hidden index. The next test is to classify the target bits attainable
at each adaptive depth for larger translated families.
[Cicalese, Damaschke and Vaccaro](https://pubmed.ncbi.nlm.nih.gov/18048142/)

Replay the [downstream controls](../../scripts/walls/AdaptiveReadout.lean)
with `lake env lean scripts/walls/AdaptiveReadout.lean`.
