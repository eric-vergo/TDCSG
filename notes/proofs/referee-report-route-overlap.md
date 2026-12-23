# Independent review of shared route outputs

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

The [five capacities](physics-loss-circulation.md#when-the-two-routes-share-outputs)
pass for the specified nine-row cell and two positive route probabilities.
The number of distinct packed outputs alone cannot predict recovery.
Both identical packing and reversal use nine outputs, but they preserve
nine and five logical dimensions respectively when the route is hidden.

## What the replay checks

The [cell](../../TDCSG/Physics/RouteOverlapData.lean) comes from the
first frozen crop after deduplicating bare inputs. The replay checks
a constant erased word per route and nine distinct inputs. Each packing
uses a single permutation of the 1,369 survivors for every negative-route
row. Both routes stay injective.

For zero-based indices $(i,j)$ in positive then negative order, I reproduced
no matches, the crossing $(0,2)$, the loop $(4,4)$, the diagonal, and
$j=8-i$, respectively. A separate comparison of reversed bytes across
all 81 pairs confirmed exactly the nine reversal matches. This step is
computational. The script proves bounds and constructs decoders on finite
models of the matchings. Relabelling the occupied packed words identifies
the models with the replay. A decoder can send unused basis outputs
to one fixed logical state.

## What Lean proves

[compression_of_exact](../../TDCSG/Physics/RouteOverlap.lean) uses the
identity on every logical matrix unit and a trace-preserving decoder.
Each nonzero encoder branch compresses the mixed Gram matrix to a scalar.
The upper bounds allow finite families of encoder branches. A crossing
or a lone loop precludes dimension nine. Removing one row gives eight.
The [involution bound](../../TDCSG/Physics/RouteOverlapInvolution.lean)
gives five for reversal, attained by four normalized pair sums and the
fixed row. The [recovery constructions](../../TDCSG/Physics/RouteOverlapRecovery.lean)
complete the decoder on the orthogonal complement. Supplying the classical
route always restores nine on this cell.

I built and rechecked all four modules and ran the script below. Fresh
imports also proved that a two-row swap admits exactly one hidden logical
dimension and both dimensions with the route supplied. Axiom checks used
only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build TDCSG.Physics.RouteOverlapData TDCSG.Physics.RouteOverlapRecovery
lake env lean --run scripts/physics/RouteOverlap.lean
```

The script does not certify the byte-to-matrix identification in the
kernel. The capacity across multiple erased cells after repacking remains
open. A useful next test is a shared output between two different cells.
