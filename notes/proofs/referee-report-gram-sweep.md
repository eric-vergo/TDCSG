# Independent review of exponential Gram bounds and sigmoid steering

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The Gram bound, real six-exponentials irrationality step and forward steering theorems passed independent Lean replay. The main proof notes, smoothing summary and README describe the conclusions with their stated hypotheses. `SigmoidAccess` supplies the `IrrationalAccess` hypothesis of the joint sweep theorem for the specified small continuous injective left profile and signed squared-radius logistic right profile of order at least two and nonzero width. [Sweep guide](smoothing-sigmoid-sweep.md) · [Access proof](smoothing-sigmoid-access.md)

## Proof and controls

- `ExponentialGram.hasSum_form` expands the symmetric form into squared moments. Distinct rows allow the Vandermonde test. The denominator and the bound on `exp T` both enter `card_le`, which assumes `T > 0` and gives at most `56p` rows at height `2^p`. `columns_separate` uses distinct column locations numbering strictly more than twice the rows. It applies the exponential zero bound with the empty nonnegative sum before testing at the original rows. `six_exponentials` uses separately rationally independent real lists of lengths three and two, and concludes irrationality. The four-power corollary retains rational independence of `1,u,u²`. [Gram proof](physics-exponential-gram.md)
- The smoothing phase is `exp(2πit)` for a signed turn `t`. The nonempty open region is witnessed at `z = r/ξ³` with `r ∈ [2,3]` and irrational left turn. The third left image is `r`, the fourth is `ξr`, and the opposite radius increases strictly there. A rational left turn at an entry point gives a finite-order phase. Excluding orders through twelve suffices for cyclotomic degree greater than four. The local reading lemma requires the middle opposite-radius increment to be nonzero. Consecutive ratios cancel the radius parameter, and the sign of the middle increment is handled by reciprocals. The local multiplier may be any nonzero rational. The global theorem uses `|s| = 1`, which supplies both rationality and the small-turn bound. There are at most seven additional left letters in the rational branch, following qualitative entry with no stated length bound. [Access proof](smoothing-sigmoid-access.md)
- The joint theorem uses the existing sweep with the newly proved one-point access, then releases coordinates inside a closed forward-invariant set. Distinct sources may have coincident targets in the limit. The open-neighborhood argument tests one finite prescription at a time, yielding closure in the product topology. For sequences, planar area bounds the measure of inputs eventually sent into any fixed target ball. This applies to a nonconstant contraction as well as to the constant-map example in the shipped checks. [Pointwise and sequential statements](smoothing-sigmoid-access.md)

The [independent controls](../../scripts/reviews/GramSweepReview.lean) are in `TDCSG.GramSweepReview`. `interval_cancellation_zero_mass` checks one nonzero vector with coefficients of magnitude below eight and uniform error below `1/1024` on the whole interval for 1867 labels. The zero column makes its mass exactly zero. `disjoint_rectangular_columns` checks separation by five columns strictly between two row locations. `seven_opposite_readings` checks the positive `1/7` turn with multiplier `−3/7` and width `−2/5`. `common_word_clusters_and_separates` includes both centers and two equal target coordinates, while the actual outputs stay distinct. `contraction_closure_not_seqClosure` uses the same signed logistic pair to put `z ↦ z/2` in pointwise closure and outside sequential closure, since the radius-two ball would eventually land pointwise in the radius-`3/2` ball.

The order-seven control distinguishes the sufficient phase exclusions for entry from the actual local degree requirement. `phaseSeven_trace_cubic` checks `u³ = 1 + 2u − u²` for that phase. `five_exps_of_cubic_trace` finds an irrational exponential among five successive increments when the middle one is nonzero and the trace both satisfies this cubic and has independent first three powers. The cubic supplies the reading at exponent `a₂u³` from already observed terms. This controls the specified local recurrence. A shorter global access test still needs a region and an argument covering all rational phases encountered there.

Waldschmidt's 1997 article states both the complex transcendence theorem and the real irrationality specialization. His 2021 elementary proof uses an interpolation determinant. The Lean proof uses a short vector obtained by coding moments and then separates its signed columns. Ramachandra's auxiliary form in §4 is a precedent for using small integer coefficients with algebraic inputs. Extending the finite Gram estimate to algebraic entries would require a lower bound on a nonzero algebraic column sum that accounts for the separate coefficient budget. [Waldschmidt 1997](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/EID.pdf#page=4) · [Waldschmidt 2021](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/SixExponentialsIrrationality.pdf) · [Ramachandra 1968](https://matwbn.icm.edu.pl/ksiazki/aa/aa14/aa1416.pdf#page=4)

The related transitivity theorem of Michor and Vizman gives exact placement of distinct targets using full groups of diffeomorphisms. The forward-word result here controls approximation by the two given twists. Glasner's discussion of sequences in enveloping semigroups supplies topological context for compact systems. [Michor and Vizman](https://www.mat.univie.ac.at/~michor/n-trans.pdf) · [Glasner](https://arxiv.org/abs/math/0406549)

## Replay

The independent build used `lake env lean -R . -o` for the following modules in order. The private overlay came first in `LEAN_PATH` and mirrored untouched compiled dependencies from `.lake/build/lib/lean`. The later compiled artifacts for these modules were ordinary files in the overlay.

```text
TDCSG.Continuation.FiniteClockZeros
TDCSG.Physics.ExponentialGramBasic
TDCSG.Physics.ExponentialGram
TDCSG.Physics.ExponentialGramSix
TDCSG.Smoothing.SigmoidSweepAnalytic
TDCSG.Smoothing.SigmoidSweep
TDCSG.Smoothing.SigmoidSweepFibre
TDCSG.Smoothing.SigmoidSweepDensity
TDCSG.Smoothing.SigmoidAccessArithmetic
TDCSG.Smoothing.SigmoidAccess
TDCSG.Physics
TDCSG.Smoothing
TDCSG
```

Run the ordinary replay from the repository root.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake env lean -R . scripts/physics/ExponentialGram.lean
caffeinate -i lake env lean -R . scripts/smoothing/SigmoidSweep.lean
caffeinate -i lake env lean -R . scripts/smoothing/SigmoidAccess.lean
caffeinate -i lake env lean -R . scripts/reviews/GramSweepReview.lean
```

All four scripts passed against the rebuilt public import. The printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
