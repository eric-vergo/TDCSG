# Exact memory for the reflected transfer losses

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

On the seven original-order crops, the two classical loss routes have
the same exact logical capacity with either a hidden or a supplied route
flag. The upper bound allows mixed encoders and trace-preserving recovery
on the occupied receiver space. Encoding on one common erased cell attains
each of these seven capacities.

![The training crop and exact dimensions of the seven transfer crops](../figures/physics/21-loss-circulation.svg)

## When the two routes share outputs

Hold fixed nine distinct input strings in one common erased cell.
Reorder the surviving positions of one route. With positive probability
on both routes, the maximum exactly recoverable logical dimensions are

| Packing | Distinct outputs across routes | Hidden route | Supplied route |
| --- | ---: | ---: | ---: |
| Disjoint | 18 | 9 | 9 |
| One directed crossing | 17 | 8 | 9 |
| One fixed input | 17 | 8 | 9 |
| Identical | 9 | 9 | 9 |
| Reversal | 9 | 5 | 9 |

Identical and reversed packings have the same output count. Identical
packings agree on every state. Reversal agrees on the symmetric subspace,
with one dimension per pair and one for the fixed input. This gives five
dimensions, and the [involution bound](../../TDCSG/Physics/RouteOverlapInvolution.lean)
excludes six. Supplying the route allows the decoder to invert either packing.

The [replay](../../scripts/physics/RouteOverlap.lean) checks the actual strings
and cross-route coincidences by computation. Lean checks the abstract
matching bounds and [trace-preserving decoders](../../TDCSG/Physics/RouteOverlapRecovery.lean).
These dimensions concern the chosen cell only. The cross terms are the
mixed products in the [Knill–Laflamme criterion](https://arxiv.org/abs/quant-ph/9604034).


## Physical registers and capacities

Use the [frozen transfer apparatus](walls-golden-transfer.md), with 1,391
ordered offsets, seed zero and the exact finite stage-17 marker. Each
deletion removes 22 offsets in the closed disk of radius
$\tau=\varphi-1$ about $\pm\varphi^2\zeta^2$. A route of fixed
positive probability packs the remaining addresses in their original
order. The bare alphabet has one basis ket per distinct whole occupation
string. For a marker announcement, the alphabet consists of the
distinct pairs of a whole occupation string and the selected marker
label. Both the receiver and the environment receive this label, for
either choice of loss. The $+$ and $-$ columns each announce one fixed
string, the one from the indicated mask.

| Signed depth | Crop radius | Photographed centres | Bare inputs | Bare | $+$ marker | $-$ marker | Both markers |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 67 | 8 | 191 | 191 | 9 | 1 | 1 | 1 |
| 67 | 12 | 433 | 433 | 9 | 1 | 1 | 1 |
| 84 | 12 | 773 | 773 | 13 | 1 | 1 | 1 |
| 100 | 16 | 1,685 | 1,685 | 65 | 5 | 5 | 5 |
| 134 | 8 | 845 | 845 | 33 | 6 | 6 | 6 |
| 134 | 20 | 5,593 | 5,209 | 203 | 43 | 43 | 43 |
| 168 | 24 | 11,401 | 9,883 | 509 | 172 | 172 | 172 |

The two late bare graphs have 5,207 and 9,863 distinct packed outputs
per route. Within each route the pair of lost and packed words still
specifies the whole input, because the masks are fixed. The two route
images are disjoint in all 28 cases. Each selected largest cell also
has distinct outputs within each route, so its packed image has twice
the cell size.

Counting photographic addresses would give bare largest cells of
205 and 635 in the late crops. The distinct bare-register counts
reduce these to 203 and 509. With both marker strings, the largest
address cell at depth 168 has size 206 and the largest physical cell
has size 172. The marker fails to factor through the bare register in
both late crops. At $(134,20)$ either or both fixed announcements gives
5,534 distinct inputs. At $(168,24)$ either fixed one gives 11,111,
while both give 11,112. At depth 134 the centres $(-5,-13,-13,-9)$
and $(-5,-3,3,1)$ give the same whole bare word and unequal strings
for each marker. At depth 168 the centres $(-9,-13,-11,-8)$ and
$(-9,-3,5,2)$ do the same. The first five crops have distinct bare
words, so each registered marker is a function of the bare word
on those finite sets.

## Lean certificates

- `card_le_of_deletion_order` bounds the logical dimension by the
  largest forward row count in a vertex deletion order. Use tagged lost
  labels as vertices and physical rows as edges. The proof uses a
  nonzero encoder branch and the earliest endpoint incident to its
  nonzero rows. `forwardRows_eq_charge` identifies the degree counts and
  `card_le_of_tally` applies the bound to the executable tally used in the replay. [Rank bound](../../TDCSG/Physics/LossCirculation.lean) ·
  [Tally](../../TDCSG/Physics/LossCirculationCertificate.lean)
- `scaled_lossBranch_gram` checks the diagonal lost effect under
  injectivity of the split register. `card_le_of_exact_circuit` derives
  the scalar compressions from exact recovery on matrix units and
  trace preservation of the decoder. `flagged_recover_flag` reattaches
  the route using the flag lookup from `exists_routeOf_of_disjoint`,
  even with collisions within a route. `HiddenLocation.decoded_eq_of_common` gives the maximum-cell
  witness from its injective pooled outputs. [Channel results](../../TDCSG/Physics/LossCirculationChannel.lean) ·
  [Common-cell recovery](../../TDCSG/Physics/HiddenLocation.lean)
- `cellGram_rank_le`, `sum_cellGram_left`, `sum_cellGram_right` and
  `sum_centered_eq_zero_iff` give the incidence equations for the
  trace-centered edge matrices. The bare graph has cycle rank four at
  training and 83 at depth 84. The deletion certificate applies even
  when cycles overlap. [Cell matrices](../../TDCSG/Physics/LossCirculationMatrix.lean)

The numerical conclusions combine these kernel-checked theorems
with executable exact enumeration of the frozen photographs,
physical rows, deletion orders and maximum-cell witnesses. The
runtime replay checks all four announcement choices and validates each
order independently of the minimum-degree queue that proposes it.
[Finite apparatus](../../TDCSG/Physics/LossCirculationData.lean) ·
[Generalized graph cores](https://arxiv.org/abs/cs/0202039) ·
[Exact quantum recovery](https://arxiv.org/abs/quant-ph/9604034)

## Scope and replay

The channel is classical in the route and in any announced marker.
A coherent location or a marker copied exclusively to the receiver
defines a different operation. A next test is to extend the overlapping
packings above to several erased cells. On one cell,
`match_lt_of_lt` and `periodic_match_eq` show that an order-preserving
cross-route matching can have only fixed-point cycles. The spectral
capacity of its paths, the general matrix circulation feasibility
criterion and optimality with overlapping routes across several
cells remain outside the Lean results here.
[Ordered matching](../../TDCSG/Physics/LossCirculationOrder.lean) ·
[Higher-rank numerical ranges](https://arxiv.org/abs/0706.1536) ·
[Quantum deletion errors](https://www.jstage.jst.go.jp/article/transfun/advpub/0/advpub_2024TAI0001/_article/-char/ja)

~~~sh
lake build TDCSG.Physics.RouteOverlapData TDCSG.Physics.RouteOverlapRecovery
lake env lean --run scripts/physics/RouteOverlap.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.LossCirculationData TDCSG.Physics.LossCirculationChannel TDCSG.Physics.LossCirculationMatrix TDCSG.Physics.LossCirculationOrder
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/LossCirculation.lean
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/LossCirculation.lean --certificate 84 12
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/LossCirculationPlate.lean --check
~~~

The certificate export lists tagged edges in input order, deletion
ranks, and the row indices and centres of the selected common cell.
The replay checks exported theorem axioms and two small controls.
Omit `--check` to regenerate the plate. The plate projects the exact
training sites and relative erased offsets to approximate coordinates
for display.
