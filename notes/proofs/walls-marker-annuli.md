# Marker transfer on fresh fivefold orbit annuli

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The two extra ports reduced conflicts in all nine bands at the least
retention budget of 25. All compatible opposite-label sources cost at
most 22, so the prediction of sources near the budget failed. The
7,130 first arrivals included 1,420 sites in the target's coarse
cyclotomic class and zero vertices in the prescribed Penrose windows.

## Frozen orbit and prediction

Hearn's Penrose observation motivates an order-five interior test
on one orbit just above the critical radius. The test fixes seed zero,
centres $\pm1$ and squared radius $3+\varphi+1/100$. A forward letter
turns its closed disk clockwise by $2\pi/5$. Search globally in both
signed directions and count distinct endpoints from the first visit.
Only the observable crop is restricted. All coordinates use
$q=\varphi^6 x/(1-\zeta)$, with $\zeta=\exp(2\pi i/5)$.
The original photographed seed and overlay remain unidentified.
[Bridges paper, p. 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=8) ·
[Hearn's talk](https://youtu.be/uHyO7eVun08)

Freeze the depth-67 radius-eight training centres, including all 191
labels (8 true). The target is the four-window vertex test for
$q=-1+2y$ at internal shift one. The base bank has the same 69
radius-one ports. The extension adds $\pm(0,-2,-2,-2)$ in the power
basis. Both use the stage-17 exterior mark at observer 9 with
$2F_{19}$ switches. The 1,391 fixed radius-five ports are read from
the same snapshots with a full five-unit collar. The search, disk
tests, keys and costs use exact arithmetic. The earlier strictness
theorem excludes equality in the walk's disk tests.
[Frozen training](walls-marker-holdout.md) ·
[`walk_strict`](../../TDCSG/Walls/MarkerHoldout.lean)

Before scoring, cross the depth bands $(151,181],(181,211],(211,241]$
with chart annuli $(13,16],(16,19],(19,22]$. A test row belongs to
the observation at the upper depth and is absent at the lower one.
The predictions for each diagonal band were a compatible base-bank
opposite-label source at a charge within two of retention, fewer
conflicts, and more unmatched rows with the extended bank. Retention
uses the maximum same-centre charge over all frozen training centres
at the upper depth. Each band tests its own first arrivals, using
all sites in that snapshot for each local reading.

## Exact replay

The coverage denominator is every prescribed vertex in the geometric
annulus. Of these, 198 were already present by depth 151. The remaining
114 stayed absent through depth 241. A coverage-only extension through
depths 301 and 361 reproduced these counts.

| Chart radius | Prescribed | Already at 151 | First reached in (151,241] | Missing at 241 and 361 |
|---|---:|---:|---:|---:|
| (13,16] | 87 | 40 | 0 | 47 |
| (16,19] | 102 | 66 | 0 | 36 |
| (19,22] | 123 | 92 | 0 | 31 |

Both least retention budgets were 25 in every band. The following
denominator is the number of new observed rows. An unmatched row
receives neither label and a conflict receives both. All rows in
these bands have negative labels, so the replay measures negative
outcomes and leaves sensitivity to positives open.

| Depth | Radius | Rows | Target class | Unmatched | Conflict | False positive | Correct negative |
|---|---|---:|---:|---:|---:|---:|---:|
| (151,181] | (13,16] | 328 | 76 | 137 → 236 | 6 → 1 | 16 → 0 | 169 → 91 |
| (151,181] | (16,19] | 656 | 126 | 354 → 452 | 20 → 1 | 16 → 0 | 266 → 203 |
| (151,181] | (19,22] | 820 | 162 | 437 → 590 | 13 → 0 | 28 → 0 | 342 → 230 |
| (181,211] | (13,16] | 500 | 90 | 324 → 377 | 11 → 0 | 5 → 0 | 160 → 123 |
| (181,211] | (16,19] | 924 | 192 | 563 → 662 | 21 → 0 | 20 → 0 | 320 → 262 |
| (181,211] | (19,22] | 1,214 | 238 | 723 → 896 | 32 → 0 | 18 → 0 | 441 → 318 |
| (211,241] | (13,16] | 468 | 96 | 368 → 427 | 2 → 0 | 13 → 0 | 85 → 41 |
| (211,241] | (16,19] | 984 | 194 | 832 → 907 | 4 → 0 | 19 → 0 | 129 → 77 |
| (211,241] | (19,22] | 1,236 | 246 | 1,013 → 1,122 | 4 → 0 | 22 → 0 | 197 → 114 |

For opposite labels the denominator is eight training sources per new
row, or 57,040 possible source–row pairs. Compatibility requires
inclusion with identical colours. The 69-port bank had 294 compatible
opposite-label pairs across 270 rows, and the 71-port bank had four
pairs across two rows. All were below the five tested charges
$23,24,25,26,27$, whose pair and row counts were zero in every band.
The replay gives per-band counts including every compatible source.
The conflict and abstention predictions held. Conflicts fell by 111,
correct negatives fell by 650, and all 157 false positives cleared.

## What the full registers distinguish

Each entry below counts distinct words within its own band. The
complete pair of bare survivor outputs distinguishes exactly as
many rows as the full bare word in each band. Either survivor alone
also reaches that count. The two route images are disjoint. The
last column counts full-size marked words, which here have the same
distinctness as announcing both survivor marker strings in addition
to the full bare word. Appending either short key to the bare word
gives the same number of distinct records in each band. For example,
the first band goes from 306 to 308 with either short key and to
314 with the full painted word.

| Depth | Radius | Full bare | Marked 69 → 71 | Bare + either short key | Full painted |
|---|---|---:|---:|---:|---:|
| (151,181] | (13,16] | 306 | 213 → 221 | 308 | 314 |
| (151,181] | (16,19] | 604 | 284 → 322 | 607 | 623 |
| (151,181] | (19,22] | 754 | 324 → 376 | 757 | 776 |
| (181,211] | (13,16] | 496 | 257 → 329 | 497 | 498 |
| (181,211] | (16,19] | 852 | 368 → 457 | 852 | 863 |
| (181,211] | (19,22] | 1,174 | 433 → 574 | 1,179 | 1,187 |
| (211,241] | (13,16] | 436 | 331 → 343 | 437 | 441 |
| (211,241] | (16,19] | 840 | 451 → 518 | 844 | 856 |
| (211,241] | (19,22] | 1,176 | 505 → 586 | 1,177 | 1,182 |

At depth 181 in $(13,16]$, $(-7,-13,-9,-8)$ and $(-7,-3,7,2)$
agree on the bare word, both loss registers and both survivor
registers. Their full painted words agree as well. In $(16,19]$,
$(-12,-4,2,4)$ and $(-2,-4,-14,-12)$ agree on the bare word and both
surviving occupations, while each short marked key and the full
painted word distinguish them. Each pair has two negative labels.
The exports use relative port addresses and include the full bare
word, both lost and kept words, and both surviving marker strings.

## Lean transfer criteria

`retains_iff` identifies the least budget as the maximum same-centre
charge when training keys persist. By `cost_add_of_subset`, an
already compatible source pays for every new occupied port at the
test centre. The budget can rise by at most the largest increase
among the training centres (`retention_le_add`). If the test key
grows at least that much, a previously absent label enters exactly
when some newly compatible source qualifies at the latest budget
(`new_label_of_growth_iff`). A test centre absent from the previous
snapshot has no compatible source at any budget when every training
centre and the centre port are included (`not_matches_of_absent`).

For a sparse control, `wrong_of_slow_growth` keeps a negative
test key stationary and gives its already compatible positive
source a constant charge of one. The least retention budget rises
from zero to one, and a false positive appears. The four sites used
by the control have explicit strict interior paths from seed zero.
The adjacent bank comparison uses the distinct one-unit criterion
`new_label_succ_iff`: if the budget rises by one on adding ports,
a newly admitted label needs an old-bank charge of exactly one over
budget and equality on the extra ports.
[Temporal criteria](../../TDCSG/Walls/MarkerAnnuli.lean) ·
[Strict paths](../../TDCSG/Walls/EvenMarkersOrbit.lean) ·
[Bank extension](../../TDCSG/Walls/MarkerHoldout.lean)

## Earlier crop with original and reversed packing

On the earlier depth-93 radius-13 crop, the 1,069 distinct bare words
give the iterative support counts $1069\to223\to47\to27\to27$
for a dimension-ten code. In each round remove rows with fewer
than ten active rows in either lost fibre. The remaining cells have
sizes $9,8,8,2$, with each loss label either all-zero or
`0000111101001011110000`. The replay verifies a deletion order of
the full graph with maximum forward degree ten. The Lean deletion
bound gives the converse for the original packing. The displayed
eight equal off-diagonal pairs and two equal diagonal pairs have
disjoint supports, and all compressed Kraus Gram entries satisfy
the scalar conditions for exact recovery. Thus the bare original
packing has dimension ten under exact recovery with positive route
weights. This combines a Lean bound with a finite executable
certificate and the Knill–Laflamme criterion.
[Previous reduction](referee-report-transport-synthesis.md#what-survives-a-change-of-crop) ·
[Deletion bound](physics-loss-circulation.md#lean-certificates) ·
[Exact recovery criterion](https://arxiv.org/abs/quant-ph/9604034)

Reversing the minus survivor string gives the plus survivor at the
negated chart address. On the 27-row support, this reflection
transposes the four cells and swaps the two rows in the last cell,
$\pm(4,6,2,-2)$. The ten-vector code fails 36 compressed Gram-entry
checks after reversing one route. The eight normalized symmetric
off-diagonal pairs together with one uniform vector on two
reflected diagonal pairs pass every check and give dimension nine.
On those twenty selected rows the two loss labels have equal mass
in each column. Reflection preserves each column and a single
packing separates all twenty outputs. These are the hypotheses of
[the decoder construction](../../TDCSG/Physics/PairedLossRecovery.lean)
`exact_of_balanced_rows`, which extends the encoder to the full input
register and permits additional unused loss labels.

The [general upper bound](../../TDCSG/Physics/PairedLoss.lean)
is in Lean as `card_le_of_core_reflection`. The
[finite replay](../../scripts/PairedLoss.lean) checks its inputs on
this orbit. For a logical
dimension of at least ten, each tagged lost-label effect must
compress to a scalar. In a fibre with fewer than ten active rows,
rank forces that scalar to be zero, so every encoder branch
vanishes on those rows. Iterate to the 27-row support. Let $F,G$
be the two Kraus maps for the nonzero lost string, divided by the
positive route amplitudes. On this support they have a common
ten-dimensional receiver span. On the two sites of the last
cell, $G$ swaps the two receiver basis vectors written by $F$.
The other eight basis vectors occur on the two off-diagonal
cells. The ranks of both $F+G$ and $F-G$ are at most nine, since
each has only one remaining direction from the last cell. Each of
their Gram compressions is scalar by the exact recovery conditions.
At dimension at least ten both therefore vanish on the code.
Their sum and difference force $F$ and $G$ to vanish as well,
leaving only the nine-row all-zero cell. The reversed dimension
is nine.

## Reproduction and next test

```sh
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake build TDCSG.Walls.MarkerAnnuli TDCSG.Physics.LossCirculationData
lake env lean --run scripts/MarkerAnnuli.lean
lake env lean --run scripts/MarkerAnnuli.lean --rows 151 181 13 16
lake env lean --run scripts/MarkerAnnuli.lean --ports
lake env lean --run scripts/MarkerAnnuli.lean --training
lake env lean --run scripts/MarkerAnnuli.lean --targets
lake env lean --run scripts/MarkerAnnuli.lean --prune
```

The row export accepts any of the nine band specifications. Keep
columns as strings to preserve leading zeros. Lines beginning
`absent-target` have no observed row. The port export records the
three register orders and the fixed loss masks. An independent
integer calculation checked the depth-181 inner band, including
first-arrival membership, the 47 missing targets, both charges and
all exported words. The Lean declarations were exercised through a
fresh downstream import and use only `propext`, `Classical.choice`
and `Quot.sound`.

The nine tests sample one orbit, with all observed labels negative.
A next test should stratify the 114 absent targets by physical disk
membership and cyclotomic window position, and check reachability
with explicit signed paths at the same radius. That would distinguish
slower target arrivals from persistent gaps in the fixed placement.
