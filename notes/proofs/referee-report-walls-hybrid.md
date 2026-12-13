# Referee report on joint residual and logical recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Conclusion.** A synchronized pair fold gives a single Borel readout of
the residual and orientation under independent disk words on the two
sites. For any known erased position of the even-length nonconstant
complement code, the same physical alphabet gives a joint decoder for
the residual and all logical matrix units. The collective permutation on
the survivors may vary with the erased bit. The full code has dimension
$2^{N-2}-1$ for even $N\ge4$, and the four-register example recovers all
nine qutrit matrix units. With bounded Penrose-edge transport required,
combining the decoder with the pair-fold theorem gives the exact range
$r\ge R=\sqrt{3+\varphi}$. The necessity comes from transport.
[Paper, Section 28](../walls.md#28-joint-recovery-of-the-residual-and-logical-state) ·
[Decoder guide](walls-hybrid.md)

## Borel readout under independent words

1. Each interior disk letter is the corresponding unrestricted rotation
   on the closed disk and the identity on its complement. This includes
   inverse letters and the boundary. A finite word is a composition of
   these Borel maps in application order.
2. For each test, apply the two candidate inverse words to the observed
   coordinates, then apply the candidate order. The inverse permutation
   to each independent error has a word representative. This gives a
   successful test for the actual order. The measurable embedding makes
   the fold range Borel. The countable union of success sets and the
   subset first accepted at each step are Borel. Extending the residual
   map from the fold image, and the first-success readout from that
   union, gives a total Borel function.
3. Each successful test moves the observed coordinates within their
   respective disk orbits. The original errors also stay within these
   orbits. Two opposed orders would realize both forbidden swapped
   orbit comparisons. For two matching orders, the pair-fold residual
   law forces the same residual. The result holds for every successful
   test, even when many words or preimages pass.
4. Distinct Penrose vertices have residual zero and different addresses.
   The common-word direction of the orbit law makes the two encoded site
   pairs exactly coincide after a word on one and the identity on the
   other. For a fixed logical index and erasure branch the resulting
   survivor tuples also coincide. This ambiguity rules out any address
   readout on these observations.
   [Pair decoder](../../TDCSG/Walls/HybridPairDecoder.lean)

## Logical matrix entries and the classical event

1. In each branch, normalization by the erased bit leaves an even number
   of entries of the opposite symbol. The surviving length is odd and
   both symbols occur. Thus the two distinct syndrome sites have odd and
   even multiplicities in order, and the normalized tuple determines
   the logical tail. The existing equality characterization gives
   injectivity of the map from a logical index and a distinct ordered
   syndrome to a survivor tuple. Injectivity uses the nonconstant tails
   and the injectivity of their index map. Measurability follows from
   the finite index and the two coordinate projections. The domain is
   standard Borel, so the basis map is a measurable embedding.
2. Extending the pair readout along this embedding yields one Borel
   function on all survivor tuples. Its Boolean output is the erased
   bit on each valid branch. The matrix recovery uses the residual
   component of the readout to select an event and retains an outer
   product exactly when the ordered syndrome is equal in the two
   slots. For equal syndrome the event test gives the same result in
   either slot. With the library's conjugation convention, input indices
   $j,l$ denote $|l\rangle\langle j|$.
3. At a fixed plane input and for a fixed branch, both logical slots
   have the same syndrome under that branch's collective word. Each
   branch contributes $(1/2)|l\rangle\langle j|$ on an event containing
   the input residual. Summing the two branches gives the entire matrix
   unit. Taking finite linear combinations proves the stated classical
   mixture law, including off-diagonal logical entries.
4. Across two different residuals, the readout forces the syndromes to
   differ, so the trace kills their cross entries. Equal residual alone
   is insufficient. For distinct Penrose vertices the identity errors
   in the same orientation give different ordered syndromes by
   injectivity of the fold, and their cross entry vanishes. The ordered
   syndrome also distinguishes opposite orientations. The formal
   decoder specifies finite matrix-entry recovery, with exact complex
   labels and a Borel event readout. Its scope is collective errors on
   survivors and finite classical mixtures. The separate pair readout
   covers independent words on the two syndrome sites.
   [Hybrid erasure decoder](../../TDCSG/Walls/HybridErasure.lean)

## Public verification

The [umbrella module](../../TDCSG/Walls.lean) exposes both Hybrid modules
through `import TDCSG`. Lean 4.36.0 completed all 9,456 jobs in
`lake build TDCSG`. The two modules are lint-clean after localizing the
classical scope needed by their event formulas. The build replayed eight
existing unused-tactic warnings in `CriticalRadius/Eight` and twelve in
`CriticalRadius/Twelve`. The most recent project test-driver run was the
[paired review](referee-report-walls-paired.md#public-verification) at
`e661864`.

Seventeen fresh examples with only `import TDCSG` passed. They covered
Borel words, both orders with independent error words, agreement of
orientation, address ambiguity on pairs and on qutrit survivors, the
combined pair-fold threshold for the full complement code and for the
qutrit, the six-register dimension of fifteen at $R$, all qutrit matrix
units on a singleton event, an off-diagonal entry, event exclusion,
logical index selection, distinct-residual and distinct-syndrome
exclusion, opposite orientations, and an off-diagonal entry in a finite
mixture.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| HybridPairDecoder | 5 | 2 | 0 | 0 | 0 |
| HybridErasure | 12 | 9 | 1 | 1 | 1 |
| Total | 17 | 11 | 1 | 1 | 1 |

All 31 public roots, including generated declarations, matched
`#print axioms` entries and their declaration kinds in the leanexport
3.1.0 stream. The dependency closure contained 23,653 distinct theorem
names, 7,419 definitions, 817 inductive types, 909 constructors and 819
recursors. The only axioms in both inventories were `propext`,
`Classical.choice` and `Quot.sound`. The empty default kernel accepted
the stream via `leanchecker --from-export`.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind decoder](referee-report-walls-star.md#reproducing-the-replay).
Remove the theorem-only filter and use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.HybridPairDecoder, `TDCSG.Walls.HybridErasure].contains m
```
