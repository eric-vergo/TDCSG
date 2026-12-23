# Three directed edges after one lost tick

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At radius two, with unknown order from three through $K\ge6$, the exact
nominal duration with one unlocated deletion and no substitutions is
$3K-\lfloor K/3\rfloor-1$. The observer receives one fewer bit. Each
candidate can lose a different original tick, including an endpoint.
[DeletedPulse.clean_all_iff](../../TDCSG/Walls/ThreeEdges.lean)

## Three directed edges

A directed edge is a change to a specified bit, indexed by its earlier
tick. Each direction occurs once per period. A survivor edge at index
$i$ lifts to a raw edge at $i$ or $i+1$. The lifted edges retain their
order, so three of one direction in an order-$m$ survivor span at least
$2m-1$ ticks. Three within $2n$ ticks therefore rule out every larger
order $m>n$.
[ThreeEdges.no_triple](../../TDCSG/Walls/ThreeEdgesBasic.lean)

For $n\ge6$ both runs have length at least two. After a positive-index
loss, an edge survives and moves back by one tick exactly when the loss
is at or before the earlier tick. An initial loss shifts the phase and
can be represented as a final loss on that phased record. The first raw
edge has earlier index at most $n-\lfloor n/3\rfloor-1$, since neither
run exceeds $n-\lfloor n/3\rfloor$. This includes the widest odd-order
pulses. Repeating that edge at offsets $n$ and $2n$ gives the required
triple, unless the last edge lands at the right endpoint and the final
raw tick is lost.
[ThreeEdges.triple_or_two_runs](../../TDCSG/Walls/ThreeEdges.lean)

At that endpoint the shorter width is $u=\lfloor n/3\rfloor$, the
canonical phase is $u$, and the survivor has exactly two full runs of
ones of width $u$, each bracketed by zeros. Equality in the cutoff bound
forces $n=K-1$ with $3\mid K$. The larger width is at least $u+1$. A
single loss can shorten at most one of the two bracketed runs, so the
larger clock cannot produce this record either. For $n\le5$ and $m\ge9$,
one intact block of eleven bits contains two edges of the same
direction exactly $n$ ticks apart. Edges on the larger clock require at
least $m-1$ ticks. Pairs through order eight use the finite theorem.
[ThreeEdges.two_runs_ne and small_order_ne](../../TDCSG/Walls/ThreeEdges.lean)

For sharpness let $n=K-1$ and $w=\lfloor K/3\rfloor$. The two tuples
$(n,w,w-1,0)$ and $(n+1,w,w+1,n)$ give order, width, phase and original
lost tick. Their survivors agree one tick short of the stated nominal
length.
[DeletedPulse.adjacent_necessary](../../TDCSG/Walls/DeletedPulseBounds.lean)

Berstel and Boasson keep a fixed index set with an undefined position
in a partial word. A lost tick here closes a gap in each candidate,
which can realign the following bits between the two candidates.
[Partial words and a theorem of Fine and Wilf](https://www.sciencedirect.com/science/article/pii/S0304397598002552)

## Positive substitution budgets at cutoffs nine and ten

Each explanation may substitute at most $t$ surviving bits. The four/eight
pair uses original loss indices four and seven, and its nominal duration
is $8t+13$. At the smaller positive budgets below, the two largest orders
set the cutoff duration. Each pair of tuples exhibits ambiguity one tick
short of the listed cutoff duration.
[DeletedPulse.nine_small_iff and ten_small_iff](../../TDCSG/Walls/ThreeEdgesTable.lean)

| Cutoff | $t$ | Cutoff and adjacent-pair duration | Four/eight duration | First candidate | Second candidate |
|---:|---:|---:|---:|---|---|
| 9 | 1 | 32 | 21 | (8,2,1,0) | (9,3,4,14) |
| 9 | 2 | 39 | 29 | (8,3,2,0) | (9,3,5,16) |
| 9 | 3 | 42 | 37 | (8,2,0,40) | (9,3,2,16) |
| 9 | 4 | 48 | 45 | (8,2,1,0) | (9,3,5,22) |
| 10 | 1 | 35 | 21 | (9,3,2,0) | (10,3,4,9) |
| 10 | 2 | 44 | 29 | (9,3,2,0) | (10,3,5,18) |
| 10 | 3 | 47 | 37 | (9,3,0,45) | (10,3,2,21) |
| 10 | 4 | 53 | 45 | (9,3,2,0) | (10,3,5,18) |
| 10 | 5 | 56 | 53 | (9,3,0,54) | (10,3,2,21) |
| 10 | 6 | 62 | 61 | (9,3,2,0) | (10,3,6,27) |

The first budget with the linear duration is five at cutoff nine and seven
at cutoff ten. The table gives the adjacent-pair duration and its witnesses
one tick short, alongside the full cutoff duration. The full cutoff
collision one tick short in both rows uses $(4,1,0,4)$ and $(8,2,1,7)$.
[Replay of the pair checks](../../scripts/walls/ThreeEdges.lean)

| Cutoff | $t$ | Adjacent-pair duration | Cutoff and four/eight duration | First adjacent candidate | Second adjacent candidate |
|---:|---:|---:|---:|---|---|
| 9 | 5 | 51 | 53 | (8,2,1,47) | (9,3,4,23) |
| 10 | 7 | 65 | 69 | (9,3,3,60) | (10,3,6,27) |

The linear law persists for every greater budget. For the new orders
use base survivor lengths $51$ and $67$. For each phase pair form the
componentwise minimum of the four suffix costs at lengths
$\text{base}+8j$, subtracting $2j$ in each component for $0\le j\le6$.
Lean checks that the cost with both losses pending is at least $11$ or
$15$, respectively, and that prepending eight survivors to the shifted
minimum gains at least two. Monotonicity then gives separation at
$8t+11$ survivors for every pair involving the corresponding new maximum
order. Four/eight still has a collision at that length and separates at
$8t+12$ survivors. Pairs through eight use the cutoff-eight theorem. At cutoff ten, pairs
whose maximum is nine are already covered by the order-nine certificate.
[ThreeEdgesTailCheck](../../TDCSG/Walls/ThreeEdgesTailCheck.lean) and
[nine_tail_iff and ten_tail_iff](../../TDCSG/Walls/ThreeEdgesTail.lean)

Replay the examples and axiom checks through the public import with
`lake env lean scripts/walls/ThreeEdges.lean`.
