# Exact distance of Fibonacci return records

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Every nontrivial code on contiguous factors has distance one.**
Selecting a fixed subset of return times before encoding raises the
maximum to **two**. Four qubits at times $0,2,5,7$ attain it.

We use the [finite register](../../TDCSG/Tiling/Distance.lean)
and [known-erasure decoder](../../TDCSG/Tiling/DistanceRecovery.lean).
The logical columns are orthonormal, of dimension at least two.
Each physical site carries one qubit. Arbitrary complex amplitudes
are allowed on the permitted binary strings, with repeated strings
combined and no phase register. The decoder may depend on the erased
sites. Distance is the first failing size among arbitrary known losses.

## Why one site leaks on a contiguous factor

Fix $0\le a\le1$. Use the successive differences of
$P_k(x)=\lfloor x+ka\rfloor$ for $0\le k\le n$, with $0\le x<1$.
A contiguous factor can begin anywhere by absorbing its starting time
into the intercept. Each supported word may have a different intercept.
Rational slopes obey the same bound.

[FactorLeak.weights_zero](../../TDCSG/Tiling/FactorLeak.lean)
shows that a complex weighting of these words is determined by its
total and the sums on individual bits equal to one. For a weighting
with all these data zero, every weighted prefix count also vanishes.
Choose one intercept for each word of nonzero weight. There must be
at least two if there are any. The two highest intercepts differ at
some prefix count because successive differences determine the word.
At this prefix all other words have the same count, exactly one below
the highest. Indeed the count is monotone and varies by at most one.
Subtracting this lower count times the total isolates the highest
word's weight, a contradiction.

Apply this argument separately to each off-diagonal entry and each
diagonal difference of the matrices
$M_w(i,j)=\overline{V_i(w)}V_j(w)$. Isometry gives zero totals.
If every single-site bit projector compressed to a scalar matrix,
the one-site sums would vanish as well. Then every $M_w$ would be
scalar, impossible for a nonzero rank-one matrix in logical dimension
at least two. Thus even a **diagonal** one-site test fails
(`exists_leak`, `distance_eq`, `exists_bad_erasure`). The leaking
entry may be a coherence.

At order five the slope is $\alpha=(\sqrt5-1)/2$.
[The return paths](../../TDCSG/Physics/Fibonacci.lean) are valid
at the critical radius for every finite prefix. A bit records whether
the return word has length six instead of five. The theorem
`record_distance` allows arbitrary starts on these paths.
`hull_distance` allows signed starts in the
[two-sided closure](../../TDCSG/Physics/FibonacciErasure.lean),
including both seam conventions. A finite window in that closure
agrees with some lower record on the whole window.

## Why sampling permits exactly one correctable loss

Fix an arbitrary list of times common to all rows. For three sites
there are six floor expressions, two per bit. On $[0,1)$ each floor
changes at most once. Rounding the phase down to the last threshold
or zero preserves all three bits even at ties. At most seven triples
occur, so no three sites realize all eight patterns.
[FactorLeakSamples](../../TDCSG/Tiling/FactorLeakSamples.lean)
proves `samples_vcDim_le_two` and applies the
[shattering bound](../../TDCSG/Tiling/Shatter.lean) in
`sample_distance_le_two` and `record_sample_distance_le_two`.

[FactorLeakPuncture](../../TDCSG/Tiling/FactorLeakPuncture.lean)
uses the same four times in a span of eight returns. Its `record_eq`
and `phase_mem` give the following witnesses.

| Logical bit | Phase | Bits at 0, 2, 5, 7 |
|---|---|---|
| 0 | 0 | 0000 |
| 0 | 1/2 | 1111 |
| 1 | 1/5 | 0101 |
| 1 | 4/5 | 1010 |

One legal path suffices to supply all four rows. Start on the
fivefold chord at phase zero and take eleven returns at the first
critical radius. Starting at offsets 0, 1, 2 and 3 in that path, read
the same four times relative to each start. The resulting rows appear
in table order. The [independent checks](../../scripts/reviews/SampleReview.lean)
prove `zero_orbit_valid`, `zero_orbit_row` and `zero_orbit_support`.
These starts give another choice of phases for the sampled bits.

Each column assigns amplitude $1/\sqrt2$ to both listed rows.
The four-qubit register has dimension 16. A single loss leaves all
four rows distinct and the lost bit is uniform for each column.
`Puncture.isCode` and `Puncture.recoverable` verify exact recovery
including coherences. Losing the first two selected sites reveals the
logical parity. Outcome 00 has probability $1/2$ versus zero
(`pair_entry`, `not_recoverable_pair`, `distance_eq`).
The selection and coherent preparation are supplied. The four qubits
are prepared directly. Tracing out four qubits after encoding an
eight-site word would define a different channel.

## Controls and scope

The [downstream tests](../../scripts/tiling/FactorLeak.lean) check an
isometry using the two six-return seeds and show that sites 0 and 2
already realize every pair in the contiguous language. Thus the
shattering bound alone misses the distance-one obstruction.
`mixed` verifies that varying the slope by row admits distance two
even on contiguous words, using the [six-site parity code](../../TDCSG/Tiling/Parity.lean).

Aperiodicity is unnecessary for the four-site construction.
`Puncture.stable` proves that at the same four intercepts every slope
in $[615/1000,619/1000]$ gives the same four full eight-bit factors.
The script verifies agreement at $8/13$ and proves that 13 is a period
of that mechanical word. This comparison is symbolic. A disk
realization of that periodic source is not assumed or proved.

Li and Boyle use an infinite translation sum in
[Section IV, equation 9](https://arxiv.org/pdf/2311.13040#page=5).
Their [finite construction, Appendix E, equation E1](https://arxiv.org/pdf/2311.13040#page=12)
selects cyclic seeds with common symbol counts and an adjacent-swap
restriction, inflates them, then superposes all cyclic translations.
Local legality of shorter substrings does not require every complete
translated register to be a contiguous factor at one slope.
Likewise the [finite burst encoder](physics-code.md) supplies cyclic
shifts and repetition. Already `Fibonacci.shift_five_illegal` excludes
one such shift from the six-return language. The bounds here concern
finite exact correction on the specified support. They give no
uniform lower bound on approximate recovery error.

A next test is to characterize which common lists of times attain
distance two and how small a return span suffices for four sites.

## Reproduction

From the repository root, run

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean scripts/tiling/FactorLeak.lean
```

The script checks the public import and prints the axiom dependencies.
