# Exact capacity of reflected packed loss

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The depth-93, radius-13 bare crop has exact logical dimension nine when
the minus survivor word is reversed and both route probabilities are
positive. Lean proves the upper and lower certificates for
`CrossCell.Exact`. A separate executable replay checks their finite
hypotheses on the crop generated from the depth-67 training register.
The upper bound applies to finite families of encoder and decoder
branches, with a trace-preserving decoder. The lower bound uses an
isometric encoder and any normalized pair of route amplitudes.
[Channel definition](../../TDCSG/Physics/CrossCell.lean) ·
[Crop and packing](walls-marker-annuli.md#earlier-crop-with-original-and-reversed-packing)

## Upper certificate

`supported_core` removes rows whenever one of their current erased
fibres has at most nine rows and the logical dimension is at least ten.
Split injectivity means an erased label and its packed survivor identify
the row on the specified route. It lets a vanishing branch force each
encoder entry in that fibre to vanish. `exact_restrict` transports
the exactness equations to the surviving rows at the same receiver.

On the crop, repeated peeling gives $1069\to223\to47\to27\to27$ rows. The
last four lost cells have sizes $(9,8,8,2)$, in order
$00,01,10,11$. Reflection transposes the cells, identifies the reversed
minus survivor with the reflected plus survivor, and swaps the two
$11$ rows. For the unweighted indicated-loss branches $F,G$,
each signed sum has one generating column for each of the eight
one-sided reflected pairs and one for the exchanged pair in $11$.
Its rank is at most nine.

Every composite decoder, signed error, and encoder branch is scalar
by linearity of the scalar branch criterion for exact recovery.
`pair_mul_eq_zero_of_rank_lt` then uses decoder completeness to
annihilate both signed sums, hence both original branches. Split
injectivity leaves only the nine $00$ rows.
`card_le_of_core_reflection` combines these steps using only the
pruning data, the finite symmetry and cardinality checks, and the
exact channel equations.
[Rank and support certificates](../../TDCSG/Physics/PairedLoss.lean)

Ordinary packing uses the same erased labels and peels to an empty support
at bound ten, with counts $1069\to187\to9\to0$. With the verified split
injections, decoder completeness and any nonzero route amplitudes,
`supported_core` and `card_le_of_supported` give logical dimension at most ten.

## Lower certificate

Eight logical columns use one reflected off-diagonal pair each. The
ninth uses one reflected pair from each diagonal cell. Each column is
symmetric under reflection and puts half its squared norm on each
erased label. The chosen plus survivor labels are distinct across the
twenty used rows. The two erased labels therefore yield orthogonal
isometric receiver images after normalization. The decoder applies the
adjoint of each isometry and completes its action on the orthogonal
complement.

`exact_of_balanced_rows` constructs this decoder for the full
ambient channel. It injectively renames the binary erased alphabet via
`exact_of_rename_loss` and extends the twenty-row encoder by zero via
`exact_extend_iff`. The replay checks the disjoint supports,
reflection invariance, label counts and receiver labels for the
observed rows.
[Recovery and extension](../../TDCSG/Physics/PairedLossRecovery.lean) ·
[Finite crop replay](../../scripts/physics/PairedLoss.lean)

## Checks and next test

The kernel checks a 27-row model with the same four cell counts and
reversed reflection. It has an exact nine-dimensional code and the
dimension-nine upper bound. A separate control with the same four cells
fixes both diagonal cells and exchanges only the off-diagonal cells.
It has an exact ten-dimensional code. A three-edge example also
checks that a second pruning round can remove a row surviving the
first. The orbit generation and raw-word comparison for the geometric
crop are executable finite checks. A closed kernel theorem for the
generated crop remains open.
[Exact examples](../../TDCSG/Physics/PairedLossExamples.lean) ·
[Independent checks of the ranks and both codes](referee-report-annuli-paired.md)

```sh
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG.Physics.PairedLossExamples TDCSG.Walls.MarkerAnnuli TDCSG.Physics.LossCirculationData
lake env lean --run scripts/physics/PairedLoss.lean
lake env lean --run scripts/walls/MarkerAnnuli.lean --prune
```

Next, keep the observed $00$ reflection and fix just the final $11$
pair in a controlled finite channel. Test ten columns by adjoining two
columns to the eight off-diagonal ones. Each added column uses its own
symmetric $00$ pair with amplitudes $1/2$ and one fixed $11$ row
with amplitude $1/\sqrt{2}$. This calls for row-dependent amplitudes
in the balanced-support certificate.
