# Independent review of adaptive queries, affine clearance and phase stability

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The adaptive strip threshold, strict clearance bound, dense-disk converse
and base-512 stability classification passed independent review. I read
the Lean proofs, rebuilt `TDCSG` and proved and ran eight downstream
checks before opening the author notes and scripts.
[Independent Lean checks](../../scripts/reviews/PrecisionReview.lean)

## Adaptive queries

`three_reads_fail` uses a finite collision table on the six-bit strip
with its first and last pairs exchanged. For every first query it
selects an explicit hidden word. Every other boundary distinguishes
that word from a corresponding competitor whose ranks agree at all
remaining boundaries. The proof applies to every three-read policy on
the actual admissible cuts. Four reads suffice, and two different words
can have identical full profiles. The library theorem covers
deterministic policies on a fixed placement with at least two cyclic
prefix boundaries. [Adaptive threshold](../../TDCSG/Tensor/AdaptiveProfile.lean)

For the separate qutrit example I checked the row order, schedule lookup,
rank-to-distance conversion and finite injectivity test. Swapping
switches 6 and 7 changes only row 7, with indices starting at zero.
All 52 listed histories occur, and replay gives 64 distinct five-read
transcripts. The Lean script proves the five-read upper bound and the
six-read fixed optimum on one placement. An independent finite
minimax check also returned five for the reversed menu and six for
the ordinary menu. It split each surviving word set by distance for
each row and minimized the maximum child depth plus one, discarding
queries that gave a single child. The reversed lower bound remains a
finite computation outside Lean. The revised adaptive note and physics
§3.9 correctly restrict the orbit construction to seeds in the closed
disk union at the necklace radius.
[Author script](../../scripts/tensor/AdaptiveProfile.lean) ·
[Adaptive note](adaptive-profile.md) · [Physics](../physics.md)

## Affine clearance

The strict upper bound uses one encoder, all known singleton losses,
injective site placement and disk confinement. Only the occupied words
need witnesses. `packing_equality_with_repeats` exhibits two different
words at equality when the endpoint labels can repeat the same
diameters. The disk checks exhibit clearance $\sin(\pi/8)$ for a
four-bit qubit inside the open radius-two disk and rule out twice that
clearance at every width in the closed disk. The translated-disk author
checks also exclude width three below the limit. The converse uses
finitely many strict inequalities to perturb an injective endpoint
tuple into the available set. This gives qualitative existence and
leaves orbit word cost and minimum endpoint separation open. Physics
§3.10 and the clearance proof index agree with these hypotheses and
conclusions. [Upper bound](../../TDCSG/Tensor/Clearance.lean) ·
[Dense-disk converse](../../TDCSG/Tensor/ClearanceLower.lean) ·
[Public checks](../../scripts/tensor/Clearance.lean) ·
[Dense-disk checks](../../scripts/tensor/ClearanceLower.lean)

## Phase stability

The four-phase classification uses at least ten known readings from
the specified 24 positions of the zero-constant degree-at-most-eight
model. The fixed-mask coefficient bound is uniform over this class.
The eight-reading check proves complex injectivity on a complete row,
an external pair and two singleton rows. The eleven-reading mixed
three-phase check proves that one exact decoder has arbitrarily large
eighth-coefficient error in every positive data tolerance around each
input. The proofs concern attainable readings, with hidden sample
replacements, coefficient height bounds and the general classification
below ten readings requiring separate analysis. The revised proof index
states the window restriction. The continuation role points to the
formal classification and the tensor and tiling roles distinguish the
adaptive upper bound and the dense-site converse. [Stability theorems](../../TDCSG/Continuation/PhaseStability.lean) ·
[Author script](../../scripts/continuation/PhaseStability.lean) ·
[Proof index](../planning/research-agents.md#proof-index)

## Sources and verification

The site geometry uses the standard Knill–Laflamme recovery criterion.
The restricted rank queries give binary Hamming-distance feedback,
as in black-peg Mastermind. The phase argument uses Vandermonde
conditioning and certified minors of specific logarithmic frequencies.
Related frame and Fourier results provide context for the minor method.
The review establishes the stated formal claims and leaves literature
priority open. [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) ·
[Mastermind query model](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/mastermind-with-a-linear-number-of-queries/3BCAC12ED935616D36871C12E10A2288) ·
[Full Spark Frames](https://arxiv.org/abs/1110.3548) ·
[Tao’s prime-order Fourier result](https://arxiv.org/abs/math/0308286)

The library build succeeded with pre-existing unused-tactic warnings
in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
After the independent check I ran all four author scripts under the
same strict flags. All 53 printed axiom checks listed only standard
Lean axioms. Run from the checkout root.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for script in PrecisionReview AdaptiveProfile Clearance ClearanceLower PhaseStability; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$script.lean" || exit $?
done
```
