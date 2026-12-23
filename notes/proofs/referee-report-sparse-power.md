# Independent review of sharp stability powers for sparse taps

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The fixed-pattern and fixed-weight classifications agree with the public Lean types and proofs. For a prescribed nonempty integer set `S`, `SparsePower.bound` and `uniform_isLeast` give least natural power `S.card` with one positive constant for all complex weights, designated taps and nonzero affine copies. The measured quantity is the selected weight norm times the signal value to that power. `isLeast` gives the same minimum on any one copy at any one designated tap. `witnesses` chooses one set of weights, nonzero at every tap, before the designated tap, smaller power and positive constant are chosen. Its finite signals have absolute mass at most one. The empty-pattern assertion is vacuous and has minimum zero. The signed-integer extension is verified in the downstream script by shifting the index set by its minimum. [Upper bound](../../TDCSG/Walls/SparsePower.lean) · [Witnesses](../../TDCSG/Walls/SparsePowerLowerWitness.lean) · [Sharp statements](../../TDCSG/Walls/SparsePowerLowerSharp.lean) · [Signed indices](../../scripts/walls/SparsePower.lean)

For a fixed nonzero polynomial, `fixed_isLeast` gives one plus the largest root multiplicity on the unit circle, with multiplicity zero for a nonroot. The constant can depend on the polynomial and works for every nonzero step. `fixed_iff` also excludes power zero and excludes every power for the zero mask. The proof of `neighborhood` retains the same target power on each factor removal, preserves summability and costs at most twice the input mass. The two possible removals in the determinant case both inherit the divisibility hypothesis. `compact_upper` then gives a common constant on the closed set of normalized factor tuples whose products have coefficients zero outside the prescribed slots. Scalar restoration cancels against the designated coefficient in the weighted bound. In the other direction, `unit_counterexample` converts a unit root to a root at one by a phase change that preserves absolute mass, finite support and the value norm at zero, including for nonreal steps. [Local induction](../../TDCSG/Walls/SparsePowerLocal.lean) · [Unit-root obstruction](../../TDCSG/Walls/SparsePowerLower.lean)

The two proof notes match these quantifiers and the examples. I checked the cited sparsity and interpolation inputs against the papers. Mattarei's Lemma 1 gives the strict multiplicity bound at nonzero roots in characteristic zero. Sadiq and Viswanath's equation (1.5) gives the Lagrange weights by taking the leading coefficient. Falling factorials and Taylor coefficients in Lean turn that functional into the difference factor. [Mattarei, Lemma 1](https://arxiv.org/pdf/math/0512239#page=1) · [Sadiq and Viswanath, equation (1.5)](https://arxiv.org/pdf/1102.3203#page=3) · [Upper note](sparse-power.md) · [Lower note](sparse-power-lower.md)

## Verification

I read the nine library modules and rebuilt `TDCSG` before opening the writeups or author scripts. Independent checks through `import TDCSG` established a common quartic bound for the gapped set `{1, 5, 12, 21}`, its least power at the interior tap with offset `2 + I` and step `I`, and a finite cubic obstruction for each positive constant using one fully nonzero set of weights. For `(X - I)^2 (X - 2)^4` they establish least power three and a finite failure at power two with step `I`. They also check the empty pattern and failure at power zero for a constant polynomial. [Independent downstream checks](../../scripts/reviews/SparsePowerReview.lean)

Both author scripts passed the same strict flags. Their checks cover signed indices, two different unit roots, repeated off-circle roots, the singleton and zero-mask cases, an explicit skipped four-term polynomial, and an obstruction with root and step both `I`. Every printed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The project build completed with pre-existing unused-tactic warnings in `CriticalRadius.Eight` and `CriticalRadius.Twelve`. [Upper checks](../../scripts/walls/SparsePower.lean) · [Lower checks](../../scripts/walls/SparsePowerLower.lean)

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for file in scripts/reviews/SparsePowerReview.lean scripts/walls/SparsePower.lean scripts/walls/SparsePowerLower.lean
do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true "$file" || exit
done
```

## Remaining question

The proof gives existential constants for prescribed patterns. A pattern-independent quartic constant for integer patterns is equivalent to a quartic constant for arbitrary sets of four distinct complex taps. For a finitely supported signal, the taps, support and target generate a finitely generated free abelian subgroup of the plane. An integer linear form on a basis of that subgroup can separate any given finite list by avoiding finitely many hyperplanes. Use it on the taps, support, target and convolution support together. The convolution values and norms survive, and a translation puts the integer tap indices in the naturals. Truncation passes the estimate to summable signals since the residual changes by at most the sum of the absolute weights times the supremum of the discarded tail. The reverse implication restricts the complex taps to the integers. This compression argument is written.

A first test is a constant uniform in the gap for the family `{0, 1, N, N + 1}` with arbitrary weights. Frequency-independent small-value bounds for the Fourier symbol supply a possible input. The estimate to establish still has to use the supremum norm of the convolution in the signal domain and retain power four. [Lawton, small-value estimates](https://arxiv.org/abs/1904.09373)
