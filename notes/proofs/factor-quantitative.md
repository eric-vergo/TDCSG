# What one lost return costs

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix two different logical letters in an isometric code on $n$ consecutive
binary returns. Suppose every supported word is a mechanical factor at
one slope $0\le a\le1$. Each word may have its own starting phase.
Amplitudes are complex, with no extra register identifying the phase.

**Some site and some orthonormal pair in the span of the two letters
witness both bounds below.** Choose the site and pair before the decoder.

| Experiment | Lower bound |
|---|---|
| Difference in probability of reading one at the site, in absolute value | $2/[n(n+1)]$ |
| Failure probability of the Bell test after erasing that site | $1/[n(n+1)]^2$ |

[FactorLeak.obstruction](../../TDCSG/Tiling/FactorQuantitativeRecovery.lean)
uses the [known-erasure decoder](../../TDCSG/Tiling/DistanceRecovery.lean).
It allows any isometry on all surviving qubits, with a failure output
and a logical output with arbitrary finite discarded environment.
The decoder knows the site. The second bound applies to every such
decoder, including ones designed for this pair alone.
`record_obstruction` applies to genuine fivefold return records and
`hull_obstruction` to the two-sided Fibonacci hull. The bit records a
six-letter return versus a five-letter one.

## Isolating a word

Write $P_k(x)=\lfloor x+ka\rfloor$ for $0\le k\le n$.
For a fixed word represented by $x$, choose $i,j$ minimizing and
maximizing the fractional part of $x+ka$. For any other intercept $y$,

$$
P_k(y)-P_k(x)=\lfloor y-x+\{x+ka\}\rfloor .
$$

These differences lie between their values at $i$ and $j$, at most one
apart. Equality of the extremes forces equality of the words by taking
successive differences. Thus $P_i-P_j$ is a constant plus the indicator
of the chosen word on the dictionary, with one intercept per word.
Also, words sharing a minimizing index agree, by interchanging $x,y$.
There are at most $n+1$ words.

For real weights of total zero, if every one-site sum has absolute
value at most $\delta$, every individual weight is at most $n\delta$
in absolute value. Indeed the weighted prefix counts move by at most
$\delta$ per step. Subtract the two extreme-index counts.
See [card_le and weight_bound](../../TDCSG/Tiling/FactorQuantitative.lean).

For columns $p,q$, some word $w$ has
$m=|p(w)|^2+|q(w)|^2\ge2/(n+1)$ since these masses sum to two.
Choose the logical vectors proportional to
$(\overline{p(w)},\overline{q(w)})$ and $(-q(w),p(w))$.
Their probabilities at $w$ are $m$ and zero. Apply the weight bound to
the difference of their word distributions. This proves `leakage`.

## From a bit to a Bell test

Prepare $(|0\rangle u+|1\rangle v)/\sqrt2$ using a reference qubit
and the chosen logical pair. Encode, erase, decode and project the
reference and logical output onto the original state. Decoder failure
also fails the test. The [downstream checks](../../scripts/tiling/FactorQuantitative.lean)
prove normalization in `bell_unit` and expand the projection in
`bell_test`, summing squared amplitudes over the lost bit and the
discarded decoder label.

Let $r,s$ be the two vectors of square roots of the bit probabilities.
For each erased value, the norm of the projected decoder amplitude
for either input is bounded by the corresponding branch norm.
The triangle inequality therefore bounds success by
$\|r+s\|^2/4$. Writing $g=|r_1^2-s_1^2|$, Cauchy–Schwarz gives
$2g\le\|r-s\|\|r+s\|\le2\|r-s\|$.
Thus failure is at least $\|r-s\|^2/4\ge g^2/4$
(`gap_le_infidelity`). This is a fixed-input probability.
[Bény and Oreshkov, equations 2–3](https://arxiv.org/pdf/0907.5391#page=2)
optimize worst-case root fidelity via complementary channels.
Here success uses squared overlap, and the proof needs no channel
optimization theorem.

The orthonormal pair can matter for the observed bit. The Bell failure
probability is independent of the chosen basis in the logical plane.
For the same site and every decoder, the lower bound holds even for
the original pair of columns. See the independent
[`basis_independent` and `fixed_test` proofs](../../scripts/reviews/GeometryCostReview.lean).

## Checks and scope

- `six_bounds` gives $1/21$ and $1/1764$ on the two six-return seeds.
- `signs_blind` and `signs_bounds` use a single genuine return.
  Opposite relative signs give identical basis probabilities, yet a
  rotated pair has gap at least one.
- `punctured_blind` proves that **all** normalized superpositions of
  the [four-tap code](factor-leak.md) have the same single-site
  probabilities. Selecting times $0,2,5,7$ before encoding defeats the
  bound. The four sites admit exact single-loss recovery.
- [Li and Boyle, Appendix E](https://arxiv.org/pdf/2311.13040#page=12)
  use cyclic translations of inflated seeds. Local legality of shorter
  strings does not impose the full-register support assumed here.

Both bounds decay with length. Sharp asymptotic rates at fixed
Fibonacci slope remain open here. The next test is to minimize the
largest bit gap over codes and compare their actual Bell test errors.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Tiling
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true scripts/tiling/FactorQuantitative.lean
```

The script imports the public module and prints the axiom dependencies.
